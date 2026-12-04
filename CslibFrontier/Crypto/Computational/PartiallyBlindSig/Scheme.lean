/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PartiallyBlindSig
public import CslibFrontier.Crypto.Computational.SchnorrSignature
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Computational Abe–Okamoto partially blind Schnorr-OR signatures over prime-order groups

This module realizes the Abe–Okamoto partially blind Schnorr-OR signature scheme over a
`PrimeOrderGroupFamily` `F`:

1. **Wire structures and `enc_structure` encodings**: `PbsSignerCoinsWord`,
   `PbsBlindingCoinsWord`, `PbsCommitPairWord`, `PbsSignerRespWord`, and `PbsSignatureWord`,
   together with canonical conversions to/from `Cslib.Crypto.Protocols.PartiallyBlindSig` and
   total decoding (`decoderPbsSignatureWord`).
2. **Polynomial-time word algorithms and algebraic bridges**: `pbsSignerCommitWord`,
   `pbsBlindCommitWord`, `pbsBlindChallengeWord`, `pbsSignerRespondWord`, `pbsViewValidWord`,
   `pbsUnblindWord`, `pbsReconCommitWord`, `pbsVerifyWord`, and `pbsMatchBlindingWord`, each
   certified in `ComputableInPolyTime`, paired with exact equivalence lemmas to the typed
   algebraic operations in `Cslib.Crypto.Protocols.PartiallyBlindSig` and four-move completeness
   (`pbsViewValidWord_honest`, `pbsVerifyWord_unblind_honest`).
3. **Fair-coin `sampleExp` samplers and interactive ROM execution**: `pbsSampleSignerCoins`,
   `pbsSampleBlindingCoins`, `pbsStaticInfoKeyGen`, `pbsSignSessionHonest`, and `pbsROMVerify`,
   certified strict PPT / oracle-PPT with explicit statistical-distance bounds to uniform
   (`3 / 2 ^ n`, `4 / 2 ^ n`, `2 / 2 ^ n`) and probability-1 interactive completeness
   (`pbsSignSessionHonest_complete`).
4. **Static-info Word-ROM and Native-ROM scheme interface**: `pbsWordSigma`, `pbsWordSimulate`,
   `pbsWordExtract`, `pbsHashPoint`, `pbsWordROMScheme`, `pbsStaticInfoEncodedROMScheme`,
   `pbsStaticInfoNativeROMScheme`, and `pbsDecodedForger`, bridging `wordEufCmaGame` on the
   native scheme to `FiatShamir.fiatShamir` (`eufCmaGame_pbsStaticInfoEncodedROMScheme_eq`).

**Scope.** Key generation and tag sampling use `F.sampleExp n d` within statistical distance
`2 ^ (-n)` per draw; `pbsStaticInfoNativeROMScheme` models static-tag unblinded signing on a
shared public tag `z`. Interactive two-session partial blindness and computational ROM EUF-CMA
security under `F.DiscreteLog` live in
`CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security`.

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 19.6.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
  Protocols.SigmaProtocol Protocols.ROMSignature OracleComp
open scoped ENNReal NNReal

/-! ### Wire structures and encodings -/

/-- Word-level signer coins `(u, s, d)` for one Abe–Okamoto signing session. -/
@[ext] structure PbsSignerCoinsWord where
  /-- Binary word for nonce `u`. -/
  u : List Bool
  /-- Binary word for simulated witness response `s`. -/
  s : List Bool
  /-- Binary word for simulated OR challenge `d`. -/
  d : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsSignerCoinsWord` as `(u, s, d)`. -/
enc_structure encPbsSignerCoinsWord : PbsSignerCoinsWord where
  u : encBits, s : encBits, d : encBits

/-- Word-level user blinding coins `(t₁, t₂, t₃, t₄)` for one session. -/
@[ext] structure PbsBlindingCoinsWord where
  /-- Binary word for `t₁`. -/
  t₁ : List Bool
  /-- Binary word for `t₂`. -/
  t₂ : List Bool
  /-- Binary word for `t₃`. -/
  t₃ : List Bool
  /-- Binary word for `t₄`. -/
  t₄ : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsBlindingCoinsWord` as `(t₁, t₂, t₃, t₄)`. -/
enc_structure encPbsBlindingCoinsWord : PbsBlindingCoinsWord where
  t₁ : encBits, t₂ : encBits, t₃ : encBits, t₄ : encBits

/-- Word-level commitment pair `(a, b)` of encoded group elements. -/
@[ext] structure PbsCommitPairWord where
  /-- Encoded `pk`-branch commitment `a`. -/
  a : List Bool
  /-- Encoded `z`-branch commitment `b`. -/
  b : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsCommitPairWord` as `(a, b)`. -/
enc_structure encPbsCommitPairWord : PbsCommitPairWord where
  a : encBits, b : encBits

/-- Word-level signer third-move response `(r, c, s, d)`. -/
@[ext] structure PbsSignerRespWord where
  /-- Binary word for `r`. -/
  r : List Bool
  /-- Binary word for `c`. -/
  c : List Bool
  /-- Binary word for `s`. -/
  s : List Bool
  /-- Binary word for `d`. -/
  d : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsSignerRespWord` as `(r, c, s, d)`. -/
enc_structure encPbsSignerRespWord : PbsSignerRespWord where
  r : encBits, c : encBits, s : encBits, d : encBits

/-- Word-level unblinded Abe–Okamoto partially blind signature `(rho, omega, sigma, delta)`. -/
@[ext] structure PbsSignatureWord where
  /-- Binary word for `ρ`. -/
  rho : List Bool
  /-- Binary word for `ω`. -/
  omega : List Bool
  /-- Binary word for `σ`. -/
  sigma : List Bool
  /-- Binary word for `δ`. -/
  delta : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsSignatureWord` as `(rho, omega, sigma, delta)`. -/
enc_structure encPbsSignatureWord : PbsSignatureWord where
  rho : encBits, omega : encBits, sigma : encBits, delta : encBits

/-- Encoding of a pair `(pk, z)` or `(sk, z)` as framed bit strings. -/
abbrev encPbsKeyPairWord : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

/-- Encoding of a partially blind signature random-oracle point `(cm', z, msg)`. -/
abbrev encPbsHashInput : (PbsCommitPairWord × List Bool × List Bool) ↪ List Bool :=
  encProd encPbsCommitPairWord (encProd encBits encBits)

/-- Total polynomial-time decoder for `encPbsSignatureWord`. -/
@[expose] def decoderPbsSignatureWord : Decoder encPbsSignatureWord :=
  (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).map
    (fun (r, o, s, d) => ⟨r, o, s, d⟩)
    (fun sig => (sig.rho, sig.omega, sig.sigma, sig.delta))
    (fun _ => rfl)
    (fun ⟨_, _, _, _⟩ => (encPbsSignatureWord_apply _).symm)

/-- Total decoding of `encPbsSignatureWord` recovers any `PbsSignatureWord`. -/
theorem decoderPbsSignatureWord_encode (sig : PbsSignatureWord) :
    decoderPbsSignatureWord.decode (encPbsSignatureWord sig) = sig :=
  decoderPbsSignatureWord.decode_enc sig

/-- Equivalence between `List Bool × List Bool × List Bool × List Bool` and `PbsSignatureWord`
preserves polynomial-time computability. -/
private theorem computableInPolyTime_subMod {α : Type} {encIn : α ↪ List Bool}
    {q a b : α → ℕ} (hq : ComputableInPolyTime q encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun p => (a p + (q p - b p % q p)) % q p) encIn encNat :=
  .binary_mod' (.binary_add' ha (.binary_sub' hq (.binary_mod' hb hq))) hq

private theorem computableInPolyTime_addMod {α : Type} {encIn : α ↪ List Bool}
    {q a b : α → ℕ} (hq : ComputableInPolyTime q encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun p => (a p + b p) % q p) encIn encNat :=
  .binary_mod' (.binary_add' ha hb) hq

variable (F : PrimeOrderGroupFamily)

/-! ### Typed-to-word conversions -/

/-- Canonical word encoding of typed `SignerCoins (F.order d)`. -/
@[expose] def toPbsSignerCoinsWord (d : F.Desc) (sc : SignerCoins (F.order d)) :
    PbsSignerCoinsWord :=
  ⟨F.encScalar d sc.u, F.encScalar d sc.s, F.encScalar d sc.d⟩

/-- Total scalar decoding of `PbsSignerCoinsWord` modulo `F.order d`. -/
@[expose] def decodePbsSignerCoins (d : F.Desc) (sc : PbsSignerCoinsWord) :
    SignerCoins (F.order d) :=
  ⟨ofBits sc.u, ofBits sc.s, ofBits sc.d⟩

@[simp] theorem decodePbsSignerCoins_toWord (d : F.Desc) (sc : SignerCoins (F.order d)) :
    F.decodePbsSignerCoins d (F.toPbsSignerCoinsWord d sc) = sc := by
  cases sc
  simp [decodePbsSignerCoins, toPbsSignerCoinsWord, encScalar, encNat_apply, ofBits_bits]

/-- Canonical word encoding of typed `BlindingCoins (F.order d)`. -/
@[expose] def toPbsBlindingCoinsWord (d : F.Desc) (bc : BlindingCoins (F.order d)) :
    PbsBlindingCoinsWord :=
  ⟨F.encScalar d bc.t₁, F.encScalar d bc.t₂, F.encScalar d bc.t₃, F.encScalar d bc.t₄⟩

/-- Total scalar decoding of `PbsBlindingCoinsWord` modulo `F.order d`. -/
@[expose] def decodePbsBlindingCoins (d : F.Desc) (bc : PbsBlindingCoinsWord) :
    BlindingCoins (F.order d) :=
  ⟨ofBits bc.t₁, ofBits bc.t₂, ofBits bc.t₃, ofBits bc.t₄⟩

@[simp] theorem decodePbsBlindingCoins_toWord (d : F.Desc) (bc : BlindingCoins (F.order d)) :
    F.decodePbsBlindingCoins d (F.toPbsBlindingCoinsWord d bc) = bc := by
  ext <;> simp [decodePbsBlindingCoins, toPbsBlindingCoinsWord, encScalar, encNat_apply,
    ofBits_bits]

/-- Canonical word encoding of `CommitPair (F.Carrier d)`. -/
@[expose] def toPbsCommitPairWord (d : F.Desc) (cm : CommitPair (F.Carrier d)) :
    PbsCommitPairWord :=
  ⟨F.encode d cm.a, F.encode d cm.b⟩

/-- `toPbsCommitPairWord d` is injective. -/
theorem toPbsCommitPairWord_injective (d : F.Desc) :
    Function.Injective (F.toPbsCommitPairWord d) := by
  intro x y h
  ext
  · exact F.encode_injective d (congrArg PbsCommitPairWord.a h)
  · exact F.encode_injective d (congrArg PbsCommitPairWord.b h)

/-- Canonical word encoding of typed `SignerResp (F.order d)`. -/
@[expose] def toPbsSignerRespWord (d : F.Desc) (resp : SignerResp (F.order d)) :
    PbsSignerRespWord :=
  ⟨F.encScalar d resp.r, F.encScalar d resp.c, F.encScalar d resp.s, F.encScalar d resp.d⟩

/-- Total scalar decoding of `PbsSignerRespWord` modulo `F.order d`. -/
@[expose] def decodePbsSignerResp (d : F.Desc) (resp : PbsSignerRespWord) :
    SignerResp (F.order d) :=
  ⟨ofBits resp.r, ofBits resp.c, ofBits resp.s, ofBits resp.d⟩

@[simp] theorem decodePbsSignerResp_toWord (d : F.Desc) (resp : SignerResp (F.order d)) :
    F.decodePbsSignerResp d (F.toPbsSignerRespWord d resp) = resp := by
  ext <;> simp [decodePbsSignerResp, toPbsSignerRespWord, encScalar, encNat_apply, ofBits_bits]

/-- Canonical word encoding of typed `PartiallyBlindSig.Signature (F.order d)`. -/
@[expose] def toPbsSignatureWord (d : F.Desc)
    (sig : Protocols.PartiallyBlindSig.Signature (F.order d)) : PbsSignatureWord :=
  ⟨F.encScalar d sig.rho, F.encScalar d sig.omega, F.encScalar d sig.sigma, F.encScalar d sig.delta⟩

/-- Total scalar decoding of `PbsSignatureWord` modulo `F.order d`. -/
@[expose] def decodePbsSignature (d : F.Desc) (sig : PbsSignatureWord) :
    Protocols.PartiallyBlindSig.Signature (F.order d) :=
  ⟨ofBits sig.rho, ofBits sig.omega, ofBits sig.sigma, ofBits sig.delta⟩

@[simp] theorem decodePbsSignature_toWord (d : F.Desc)
    (sig : Protocols.PartiallyBlindSig.Signature (F.order d)) :
    F.decodePbsSignature d (F.toPbsSignatureWord d sig) = sig := by
  ext <;> simp [decodePbsSignature, toPbsSignatureWord, encScalar, encNat_apply, ofBits_bits]

/-! ### Word-level protocol operations and polynomial-time certificates -/

/-- Word-level signer first-move commitment `(u • g, s • g + d • z)`. -/
@[expose] def pbsSignerCommitWord (d : F.Desc) (z : List Bool) (sc : PbsSignerCoinsWord) :
    PbsCommitPairWord :=
  let g := F.encode d (F.generator d)
  ⟨F.smul (d, ofBits sc.u, g),
   F.add (d, F.smul (d, ofBits sc.s, g), F.smul (d, ofBits sc.d, z))⟩

/-- `pbsSignerCommitWord` matches `PartiallyBlindSig.signerCommit` on canonical `z`. -/
@[simp] theorem pbsSignerCommitWord_encode (d : F.Desc) (zv : F.Carrier d)
    (sc : PbsSignerCoinsWord) :
    F.pbsSignerCommitWord d (F.encode d zv) sc =
      F.toPbsCommitPairWord d (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc)) := by
  simp [pbsSignerCommitWord, toPbsCommitPairWord, signerCommit, decodePbsSignerCoins,
    F.smul_encode, F.add_encode]

/-- Composition polynomial-time certificate for `pbsSignerCommitWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsSignerCommitWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {z : α → List Bool} {sc : α → PbsSignerCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hz : ComputableInPolyTime z encIn encBits)
    (hsc : ComputableInPolyTime sc encIn encPbsSignerCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsSignerCommitWord (d p) (z p) (sc p))
      encIn encPbsCommitPairWord := by
  unfold pbsSignerCommitWord
  have hu : ComputableInPolyTime (fun p => ofBits (sc p).u) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hs : ComputableInPolyTime (fun p => ofBits (sc p).s) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hdv : ComputableInPolyTime (fun p => ofBits (sc p).d) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  fun_prop

/-- Word-level user blinded commitment `(a + t₁•g + t₂•pk, b + t₃•g + t₄•z)`. -/
@[expose] def pbsBlindCommitWord (d : F.Desc) (pk z : List Bool) (cm : PbsCommitPairWord)
    (bc : PbsBlindingCoinsWord) : PbsCommitPairWord :=
  let g := F.encode d (F.generator d)
  ⟨F.add (d, cm.a, F.add (d, F.smul (d, ofBits bc.t₁, g), F.smul (d, ofBits bc.t₂, pk))),
   F.add (d, cm.b, F.add (d, F.smul (d, ofBits bc.t₃, g), F.smul (d, ofBits bc.t₄, z)))⟩

/-- `pbsBlindCommitWord` matches `PartiallyBlindSig.blindCommit` on canonical elements. -/
@[simp] theorem pbsBlindCommitWord_encode (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bc : PbsBlindingCoinsWord) :
    F.pbsBlindCommitWord d (F.encode d u) (F.encode d zv) (F.toPbsCommitPairWord d cm) bc =
      F.toPbsCommitPairWord d
        (blindCommit (F.generator d) u zv cm (F.decodePbsBlindingCoins d bc)) := by
  simp [pbsBlindCommitWord, toPbsCommitPairWord, blindCommit, decodePbsBlindingCoins,
    F.smul_encode, F.add_encode, add_assoc]

/-- Composition polynomial-time certificate for `pbsBlindCommitWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsBlindCommitWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z : α → List Bool} {cm : α → PbsCommitPairWord}
    {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hcm : ComputableInPolyTime cm encIn encPbsCommitPairWord)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsBlindCommitWord (d p) (pk p) (z p) (cm p) (bc p))
      encIn encPbsCommitPairWord := by
  unfold pbsBlindCommitWord
  have h1 : ComputableInPolyTime (fun p => ofBits (bc p).t₁) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have h2 : ComputableInPolyTime (fun p => ofBits (bc p).t₂) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have h3 : ComputableInPolyTime (fun p => ofBits (bc p).t₃) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have h4 : ComputableInPolyTime (fun p => ofBits (bc p).t₄) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  fun_prop

/-- Word-level blinded challenge `((eps - t₂ - t₄) mod q).bits`. -/
@[expose] def pbsBlindChallengeWord (d : F.Desc) (eps : List Bool)
    (bc : PbsBlindingCoinsWord) : List Bool :=
  let q := F.order d
  ((ofBits eps + (q - ofBits bc.t₂ % q) + (q - ofBits bc.t₄ % q)) % q).bits

/-- Scalar cast of `pbsBlindChallengeWord`. -/
@[simp] theorem pbsBlindChallengeWord_cast (d : F.Desc) (eps : List Bool)
    (bc : PbsBlindingCoinsWord) :
    (ofBits (F.pbsBlindChallengeWord d eps bc) : ZMod (F.order d)) =
      (ofBits eps : ZMod (F.order d)) - ofBits bc.t₂ - ofBits bc.t₄ := by
  simp only [pbsBlindChallengeWord, ofBits_bits, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg]

/-- Composition polynomial-time certificate for `pbsBlindChallengeWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsBlindChallengeWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {eps : α → List Bool} {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (heps : ComputableInPolyTime eps encIn encBits)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsBlindChallengeWord (d p) (eps p) (bc p)) encIn encBits := by
  unfold pbsBlindChallengeWord
  have hq : ComputableInPolyTime (fun p => F.order (d p)) encIn encNat := by fun_prop
  have he : ComputableInPolyTime (fun p => ofBits (eps p)) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp heps
  have h2 : ComputableInPolyTime (fun p => ofBits (bc p).t₂) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have h4 : ComputableInPolyTime (fun p => ofBits (bc p).t₄) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hsub : ComputableInPolyTime
      (fun p => (ofBits (eps p) + (F.order (d p) - ofBits (bc p).t₂ % F.order (d p)) +
        (F.order (d p) - ofBits (bc p).t₄ % F.order (d p))) % F.order (d p)) encIn encNat :=
    .binary_mod' (.binary_add' (.binary_add' he (.binary_sub' hq (.binary_mod' h2 hq)))
      (.binary_sub' hq (.binary_mod' h4 hq))) hq
  exact ComputableInPolyTime.natBits.comp hsub

/-- Word-level signer third-move response `(u - (e - d)*sk, e - d, s, d) mod q`. -/
@[expose] def pbsSignerRespondWord (d : F.Desc) (sk e : List Bool) (sc : PbsSignerCoinsWord) :
    PbsSignerRespWord :=
  let q := F.order d
  let c := (ofBits e + (q - ofBits sc.d % q)) % q
  let r := (ofBits sc.u + (q - (c * ofBits sk) % q)) % q
  ⟨r.bits, c.bits, (ofBits sc.s % q).bits, (ofBits sc.d % q).bits⟩

/-- `pbsSignerRespondWord` matches `PartiallyBlindSig.signerRespond` after decoding. -/
@[simp] theorem decodePbsSignerResp_pbsSignerRespondWord (d : F.Desc) (sk e : List Bool)
    (sc : PbsSignerCoinsWord) :
    F.decodePbsSignerResp d (F.pbsSignerRespondWord d sk e sc) =
      signerRespond (ofBits sk : ZMod (F.order d)) (F.decodePbsSignerCoins d sc) (ofBits e) := by
  ext <;> simp [decodePbsSignerResp, pbsSignerRespondWord, signerRespond, decodePbsSignerCoins,
    ofBits_bits, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg,
    ← sub_eq_add_neg]

/-- Composition polynomial-time certificate for `pbsSignerRespondWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsSignerRespondWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {sk e : α → List Bool} {sc : α → PbsSignerCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hsk : ComputableInPolyTime sk encIn encBits)
    (he : ComputableInPolyTime e encIn encBits)
    (hsc : ComputableInPolyTime sc encIn encPbsSignerCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsSignerRespondWord (d p) (sk p) (e p) (sc p))
      encIn encPbsSignerRespWord := by
  unfold pbsSignerRespondWord
  have hq : ComputableInPolyTime (fun p => F.order (d p)) encIn encNat := by fun_prop
  have hs_d : ComputableInPolyTime (fun p => ofBits (sc p).d) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hs_u : ComputableInPolyTime (fun p => ofBits (sc p).u) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hs_s : ComputableInPolyTime (fun p => ofBits (sc p).s) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have he' : ComputableInPolyTime (fun p => ofBits (e p)) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp he
  have hsk' : ComputableInPolyTime (fun p => ofBits (sk p)) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp hsk
  have hc : ComputableInPolyTime (fun p =>
      (ofBits (e p) + (F.order (d p) - ofBits (sc p).d % F.order (d p))) % F.order (d p))
      encIn encNat :=
    computableInPolyTime_subMod hq he' hs_d
  have hr : ComputableInPolyTime (fun p =>
      (ofBits (sc p).u + (F.order (d p) -
        ((ofBits (e p) + (F.order (d p) - ofBits (sc p).d % F.order (d p))) % F.order (d p) *
          ofBits (sk p)) % F.order (d p))) % F.order (d p)) encIn encNat :=
    computableInPolyTime_subMod hq hs_u (ComputableInPolyTime.binary_mul.comp (hc.prod hsk'))
  have hb1 := ComputableInPolyTime.natBits.comp hr
  have hb2 := ComputableInPolyTime.natBits.comp hc
  have hb3 := ComputableInPolyTime.natBits.comp (.binary_mod' hs_s hq)
  have hb4 := ComputableInPolyTime.natBits.comp (.binary_mod' hs_d hq)
  dsimp only
  exact encPbsSignerRespWord_mk_polyTime hb1 hb2 hb3 hb4

/-- Word-level signer transcript check (`a = r•g + c•pk`, `b = s•g + d•z`, `c + d ≡ e mod q`). -/
@[expose] def pbsViewValidWord (d : F.Desc) (pk z : List Bool) (cm : PbsCommitPairWord)
    (e : List Bool) (resp : PbsSignerRespWord) : Bool :=
  let g := F.encode d (F.generator d)
  let q := F.order d
  (cm.a == F.add (d, F.smul (d, ofBits resp.r, g), F.smul (d, ofBits resp.c, pk))) &&
  (cm.b == F.add (d, F.smul (d, ofBits resp.s, g), F.smul (d, ofBits resp.d, z))) &&
  ((ofBits resp.c + ofBits resp.d) % q == ofBits e % q)

/-- `pbsViewValidWord` agrees with `PartiallyBlindSig.ViewValid` on canonical elements. -/
theorem pbsViewValidWord_eq_true_iff (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (e : List Bool) (resp : PbsSignerRespWord) :
    F.pbsViewValidWord d (F.encode d u) (F.encode d zv) (F.toPbsCommitPairWord d cm) e resp =
        true ↔
      ViewValid (F.generator d) u zv cm (ofBits e) (F.decodePbsSignerResp d resp) := by
  simp only [pbsViewValidWord, toPbsCommitPairWord, decodePbsSignerResp, Bool.and_eq_true,
    beq_iff_eq, F.smul_encode, F.add_encode, (F.encode_injective d).eq_iff]
  have hmod : (ofBits resp.c + ofBits resp.d) % F.order d = ofBits e % F.order d ↔
      (ofBits resp.c : ZMod (F.order d)) + ofBits resp.d = ofBits e := by
    rw [← Nat.cast_add (m := ofBits resp.c) (n := ofBits resp.d),
      ← ZMod.natCast_eq_natCast_iff' (c := F.order d), Nat.cast_add]
  rw [hmod]
  exact ⟨fun ⟨⟨ha, hb⟩, hc⟩ => ⟨ha, hb, hc⟩, fun ⟨ha, hb, hc⟩ => ⟨⟨ha, hb⟩, hc⟩⟩

/-- Composition polynomial-time certificate for `pbsViewValidWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsViewValidWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z e : α → List Bool} {cm : α → PbsCommitPairWord}
    {resp : α → PbsSignerRespWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hcm : ComputableInPolyTime cm encIn encPbsCommitPairWord)
    (he : ComputableInPolyTime e encIn encBits)
    (hresp : ComputableInPolyTime resp encIn encPbsSignerRespWord) :
    ComputableInPolyTime (fun p => F.pbsViewValidWord (d p) (pk p) (z p) (cm p) (e p) (resp p))
      encIn encBool := by
  unfold pbsViewValidWord
  dsimp only
  have hq : ComputableInPolyTime (fun p => F.order (d p)) encIn encNat := by fun_prop
  have hr : ComputableInPolyTime (fun p => ofBits (resp p).r) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hc : ComputableInPolyTime (fun p => ofBits (resp p).c) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hs : ComputableInPolyTime (fun p => ofBits (resp p).s) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hd_r : ComputableInPolyTime (fun p => ofBits (resp p).d) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have he' : ComputableInPolyTime (fun p => ofBits (e p)) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp he
  have hadd := computableInPolyTime_addMod hq hc hd_r
  have heq_m := ComputableInPolyTime.binary_mod' he' hq
  have ha_eq : ComputableInPolyTime (fun p => (cm p).a ==
      F.add (d p, F.smul (d p, ofBits (resp p).r, F.encode (d p) (F.generator (d p))),
        F.smul (d p, ofBits (resp p).c, pk p))) encIn encBool := by fun_prop
  have hb_eq : ComputableInPolyTime (fun p => (cm p).b ==
      F.add (d p, F.smul (d p, ofBits (resp p).s, F.encode (d p) (F.generator (d p))),
        F.smul (d p, ofBits (resp p).d, z p))) encIn encBool := by fun_prop
  have boolAnd : ∀ {f g : α → Bool}, ComputableInPolyTime f encIn encBool →
      ComputableInPolyTime g encIn encBool →
      ComputableInPolyTime (fun p => f p && g p) encIn encBool := by
    intro f g hf hg
    have hite : (fun p => f p && g p) = fun p => if f p then g p else false :=
      funext fun p => by cases f p <;> rfl
    rw [hite]
    exact ComputableInPolyTime.ite' hf hg (ComputableInPolyTime.const false)
  exact boolAnd (boolAnd ha_eq hb_eq) (hadd.beq heq_m)

/-- Word-level unblinding `(r + t₁, c + t₂, s + t₃, d + t₄) mod q`. -/
@[expose] def pbsUnblindWord (d : F.Desc) (resp : PbsSignerRespWord)
    (bc : PbsBlindingCoinsWord) : PbsSignatureWord :=
  let q := F.order d
  ⟨((ofBits resp.r + ofBits bc.t₁) % q).bits,
   ((ofBits resp.c + ofBits bc.t₂) % q).bits,
   ((ofBits resp.s + ofBits bc.t₃) % q).bits,
   ((ofBits resp.d + ofBits bc.t₄) % q).bits⟩

/-- `pbsUnblindWord` matches `PartiallyBlindSig.unblind` canonically. -/
@[simp] theorem pbsUnblindWord_eq (d : F.Desc) (resp : PbsSignerRespWord)
    (bc : PbsBlindingCoinsWord) :
    F.pbsUnblindWord d resp bc =
      F.toPbsSignatureWord d (unblind (F.decodePbsSignerResp d resp)
        (F.decodePbsBlindingCoins d bc)) := by
  ext <;> simp [pbsUnblindWord, toPbsSignatureWord, unblind, decodePbsSignerResp,
    decodePbsBlindingCoins, encScalar, encNat_apply, ← ZMod.val_natCast, Nat.cast_add]

/-- Composition polynomial-time certificate for `pbsUnblindWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsUnblindWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {resp : α → PbsSignerRespWord} {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hresp : ComputableInPolyTime resp encIn encPbsSignerRespWord)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsUnblindWord (d p) (resp p) (bc p))
      encIn encPbsSignatureWord := by
  unfold pbsUnblindWord
  have hq : ComputableInPolyTime (fun p => F.order (d p)) encIn encNat := by fun_prop
  have hr : ComputableInPolyTime (fun p => ofBits (resp p).r) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hc : ComputableInPolyTime (fun p => ofBits (resp p).c) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hs : ComputableInPolyTime (fun p => ofBits (resp p).s) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hdv : ComputableInPolyTime (fun p => ofBits (resp p).d) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have ht1 : ComputableInPolyTime (fun p => ofBits (bc p).t₁) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have ht2 : ComputableInPolyTime (fun p => ofBits (bc p).t₂) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have ht3 : ComputableInPolyTime (fun p => ofBits (bc p).t₃) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have ht4 : ComputableInPolyTime (fun p => ofBits (bc p).t₄) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have h1 := ComputableInPolyTime.natBits.comp (computableInPolyTime_addMod hq hr ht1)
  have h2 := ComputableInPolyTime.natBits.comp (computableInPolyTime_addMod hq hc ht2)
  have h3 := ComputableInPolyTime.natBits.comp (computableInPolyTime_addMod hq hs ht3)
  have h4 := ComputableInPolyTime.natBits.comp (computableInPolyTime_addMod hq hdv ht4)
  dsimp only
  exact encPbsSignatureWord_mk_polyTime h1 h2 h3 h4

/-- Word-level verifier commitment reconstruction `(ρ•g + ω•pk, σ•g + δ•z)`. -/
@[expose] def pbsReconCommitWord (d : F.Desc) (pk z : List Bool) (sig : PbsSignatureWord) :
    PbsCommitPairWord :=
  let g := F.encode d (F.generator d)
  ⟨F.add (d, F.smul (d, ofBits sig.rho, g), F.smul (d, ofBits sig.omega, pk)),
   F.add (d, F.smul (d, ofBits sig.sigma, g), F.smul (d, ofBits sig.delta, z))⟩

/-- `pbsReconCommitWord` matches `PartiallyBlindSig.reconCommit` on canonical elements. -/
@[simp] theorem pbsReconCommitWord_encode (d : F.Desc) (u zv : F.Carrier d)
    (sig : PbsSignatureWord) :
    F.pbsReconCommitWord d (F.encode d u) (F.encode d zv) sig =
      F.toPbsCommitPairWord d (reconCommit (F.generator d) u zv (F.decodePbsSignature d sig)) := by
  simp [pbsReconCommitWord, toPbsCommitPairWord, reconCommit, decodePbsSignature,
    F.smul_encode, F.add_encode]

/-- Composition polynomial-time certificate for `pbsReconCommitWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsReconCommitWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z : α → List Bool} {sig : α → PbsSignatureWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encPbsSignatureWord) :
    ComputableInPolyTime (fun p => F.pbsReconCommitWord (d p) (pk p) (z p) (sig p))
      encIn encPbsCommitPairWord := by
  unfold pbsReconCommitWord
  have hrho : ComputableInPolyTime (fun p => ofBits (sig p).rho) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hom : ComputableInPolyTime (fun p => ofBits (sig p).omega) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hsi : ComputableInPolyTime (fun p => ofBits (sig p).sigma) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hde : ComputableInPolyTime (fun p => ofBits (sig p).delta) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  fun_prop

/-- Word-level signature scalar check `(ω + δ) ≡ eps (mod q)` for the digest `eps`. -/
@[expose] def pbsVerifyWord (d : F.Desc) (sig : PbsSignatureWord) (eps : List Bool) : Bool :=
  (ofBits sig.omega + ofBits sig.delta) % F.order d == ofBits eps % F.order d

/-- `pbsVerifyWord` agrees with `ω + δ = eps` in `ZMod (F.order d)`. -/
theorem pbsVerifyWord_eq_true_iff (d : F.Desc) (sig : PbsSignatureWord) (eps : List Bool) :
    F.pbsVerifyWord d sig eps = true ↔
      (F.decodePbsSignature d sig).omega + (F.decodePbsSignature d sig).delta =
        (ofBits eps : ZMod (F.order d)) := by
  simp only [pbsVerifyWord, decodePbsSignature, beq_iff_eq]
  rw [← Nat.cast_add (m := ofBits sig.omega) (n := ofBits sig.delta),
    ← ZMod.natCast_eq_natCast_iff' (c := F.order d), Nat.cast_add]

/-- Composition polynomial-time certificate for `pbsVerifyWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsVerifyWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {sig : α → PbsSignatureWord} {eps : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsig : ComputableInPolyTime sig encIn encPbsSignatureWord)
    (heps : ComputableInPolyTime eps encIn encBits) :
    ComputableInPolyTime (fun p => F.pbsVerifyWord (d p) (sig p) (eps p)) encIn encBool := by
  unfold pbsVerifyWord
  have hq : ComputableInPolyTime (fun p => F.order (d p)) encIn encNat := by fun_prop
  have hom : ComputableInPolyTime (fun p => ofBits (sig p).omega) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hde : ComputableInPolyTime (fun p => ofBits (sig p).delta) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hep : ComputableInPolyTime (fun p => ofBits (eps p)) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp heps
  have hlhs := computableInPolyTime_addMod hq hom hde
  have hrhs := ComputableInPolyTime.binary_mod' hep hq
  exact hlhs.beq hrhs

/-- Word-level unique blinding-coin recovery `matchBlinding resp sig`. -/
@[expose] def pbsMatchBlindingWord (d : F.Desc) (resp : PbsSignerRespWord)
    (sig : PbsSignatureWord) : PbsBlindingCoinsWord :=
  let q := F.order d
  ⟨((ofBits sig.rho + (q - ofBits resp.r % q)) % q).bits,
   ((ofBits sig.omega + (q - ofBits resp.c % q)) % q).bits,
   ((ofBits sig.sigma + (q - ofBits resp.s % q)) % q).bits,
   ((ofBits sig.delta + (q - ofBits resp.d % q)) % q).bits⟩

/-- `pbsMatchBlindingWord` agrees with `PartiallyBlindSig.matchBlinding`. -/
@[simp] theorem decodePbsBlindingCoins_pbsMatchBlindingWord (d : F.Desc)
    (resp : PbsSignerRespWord) (sig : PbsSignatureWord) :
    F.decodePbsBlindingCoins d (F.pbsMatchBlindingWord d resp sig) =
      matchBlinding (F.decodePbsSignerResp d resp) (F.decodePbsSignature d sig) := by
  ext <;> simp [decodePbsBlindingCoins, pbsMatchBlindingWord, matchBlinding, decodePbsSignerResp,
    decodePbsSignature, ofBits_bits, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg,
    ← sub_eq_add_neg]

/-- Composition polynomial-time certificate for `pbsMatchBlindingWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsMatchBlindingWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {resp : α → PbsSignerRespWord} {sig : α → PbsSignatureWord}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hresp : ComputableInPolyTime resp encIn encPbsSignerRespWord)
    (hsig : ComputableInPolyTime sig encIn encPbsSignatureWord) :
    ComputableInPolyTime (fun p => F.pbsMatchBlindingWord (d p) (resp p) (sig p))
      encIn encPbsBlindingCoinsWord := by
  unfold pbsMatchBlindingWord
  have hq : ComputableInPolyTime (fun p => F.order (d p)) encIn encNat := by fun_prop
  have hrho : ComputableInPolyTime (fun p => ofBits (sig p).rho) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hom : ComputableInPolyTime (fun p => ofBits (sig p).omega) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hsi : ComputableInPolyTime (fun p => ofBits (sig p).sigma) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hde : ComputableInPolyTime (fun p => ofBits (sig p).delta) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hr : ComputableInPolyTime (fun p => ofBits (resp p).r) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hc : ComputableInPolyTime (fun p => ofBits (resp p).c) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hs : ComputableInPolyTime (fun p => ofBits (resp p).s) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hd_r : ComputableInPolyTime (fun p => ofBits (resp p).d) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have h1 := ComputableInPolyTime.natBits.comp (computableInPolyTime_subMod hq hrho hr)
  have h2 := ComputableInPolyTime.natBits.comp (computableInPolyTime_subMod hq hom hc)
  have h3 := ComputableInPolyTime.natBits.comp (computableInPolyTime_subMod hq hsi hs)
  have h4 := ComputableInPolyTime.natBits.comp (computableInPolyTime_subMod hq hde hd_r)
  dsimp only
  exact encPbsBlindingCoinsWord_mk_polyTime h1 h2 h3 h4

/-! ### Deterministic completeness -/

private theorem reconCommit_unblind_helper {d : F.Desc} {u zv : F.Carrier d}
    {cm : CommitPair (F.Carrier d)} {e : ZMod (F.order d)} {resp : SignerResp (F.order d)}
    (hv : ViewValid (F.generator d) u zv cm e resp) (bc : BlindingCoins (F.order d)) :
    reconCommit (F.generator d) u zv (unblind resp bc) =
      blindCommit (F.generator d) u zv cm bc := by
  ext <;> simp only [reconCommit, unblind, blindCommit, add_smul, hv.commitA_eq, hv.commitB_eq] <;>
    abel

/-- Honest word-level signer commitment and response satisfy `pbsViewValidWord` for any challenge
word `e` whenever `(ofBits sk : ZMod q) • g = u`. -/
theorem pbsViewValidWord_honest (d : F.Desc) (sk : List Bool) (u zv : F.Carrier d)
    (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u) (sc : PbsSignerCoinsWord)
    (e : List Bool) :
    F.pbsViewValidWord d (F.encode d u) (F.encode d zv)
      (F.pbsSignerCommitWord d (F.encode d zv) sc) e (F.pbsSignerRespondWord d sk e sc) = true := by
  subst hsk
  rw [pbsSignerCommitWord_encode, pbsViewValidWord_eq_true_iff,
    decodePbsSignerResp_pbsSignerRespondWord]
  exact viewValid_honest (F.generator d) zv (ofBits sk : ZMod (F.order d))
    (F.decodePbsSignerCoins d sc) (ofBits e)

/-- Full 4-move word-level completeness: for valid `sk`, canonical `u, zv`, any coins `sc, bc`, and
any digest word `eps`, unblinding recovers `blindCommit` and passes `pbsVerifyWord`. -/
theorem pbsVerifyWord_unblind_honest (d : F.Desc) (sk : List Bool) (u zv : F.Carrier d)
    (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u) (sc : PbsSignerCoinsWord)
    (bc : PbsBlindingCoinsWord) (eps : List Bool) :
    let cm := F.pbsSignerCommitWord d (F.encode d zv) sc
    let cm' := F.pbsBlindCommitWord d (F.encode d u) (F.encode d zv) cm bc
    let e := F.pbsBlindChallengeWord d eps bc
    let resp := F.pbsSignerRespondWord d sk e sc
    let sig := F.pbsUnblindWord d resp bc
    F.pbsReconCommitWord d (F.encode d u) (F.encode d zv) sig = cm' ∧
      F.pbsVerifyWord d sig eps = true := by
  subst hsk
  dsimp only
  rw [pbsSignerCommitWord_encode, pbsBlindCommitWord_encode, pbsUnblindWord_eq,
    pbsReconCommitWord_encode, decodePbsSignature_toWord, pbsVerifyWord_eq_true_iff,
    decodePbsSignature_toWord, decodePbsSignerResp_pbsSignerRespondWord, pbsBlindChallengeWord_cast]
  refine ⟨?_, ?_⟩
  · congr 1
    exact F.reconCommit_unblind_helper (viewValid_honest (F.generator d) zv (ofBits sk :
      ZMod (F.order d)) (F.decodePbsSignerCoins d sc) _) _
  · have h := verify_unblind (fun _ _ _ _ => (ofBits eps : ZMod (F.order d))) (F.generator d)
      zv (ofBits sk : ZMod (F.order d)) () (F.decodePbsSignerCoins d sc)
      (F.decodePbsBlindingCoins d bc)
    simpa [PartiallyBlindSig.verify, PartiallyBlindSig.blindChallenge,
      PartiallyBlindSig.unblind, decodePbsBlindingCoins] using h

/-! ### Fair-coin samplers and native ROM execution -/

/-- Fair-coin `sampleExp` sampler of `PbsSignerCoinsWord` (`3` exponent draws). -/
@[expose] noncomputable def pbsSampleSignerCoins (n : ℕ) (d : F.Desc) :
    ProbComp PbsSignerCoinsWord := do
  let u ← F.sampleExp n d
  let s ← F.sampleExp n d
  let dv ← F.sampleExp n d
  return ⟨(u % F.order d).bits, (s % F.order d).bits, (dv % F.order d).bits⟩

/-- `pbsSampleSignerCoins` is uniform strict PPT. -/
theorem isPPTOn_pbsSampleSignerCoins :
    IsPPTOn (encProd encUnary F.encDesc) encPbsSignerCoinsWord
      (fun input => F.pbsSampleSignerCoins input.1 input.2) := by
  ppt [pbsSampleSignerCoins]

/-- `pbsSampleSignerCoins` is within `3 / 2 ^ n` of uniform `ZMod (F.order d)` triples. -/
theorem closeTo_pbsSampleSignerCoins (n : ℕ) (d : F.Desc) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        fun (u, s, dv) => F.toPbsSignerCoinsWord d ⟨u, s, dv⟩)
      (ProbComp.eval (F.pbsSampleSignerCoins n d)) (3 / 2 ^ n : ℝ≥0) := by
  have hid : ((PMF.uniformOfFintype
        (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        fun (u, s, dv) => F.toPbsSignerCoinsWord d ⟨u, s, dv⟩) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun s =>
          (PMF.uniformOfFintype (ZMod (F.order d))).map fun dv =>
            F.toPbsSignerCoinsWord d ⟨u, s, dv⟩ := by
    rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have heval : ProbComp.eval (F.pbsSampleSignerCoins n d) =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun u =>
        ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun s =>
          ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun dv =>
            F.toPbsSignerCoinsWord d ⟨u, s, dv⟩ := by
    simp only [pbsSampleSignerCoins, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
      PMF.map_comp, Function.comp_def, toPbsSignerCoinsWord, encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast]
    rfl
  rw [hid, heval]
  have h1 := F.closeTo_uniform_sampleExp n d
  have h3 := h1.bind fun u _ => h1.bind fun s _ =>
    (h1.map fun dv => F.toPbsSignerCoinsWord d ⟨u, s, dv⟩)
  convert h3 using 1
  rw [← ENNReal.coe_add, ← ENNReal.coe_add]
  congr 1
  ring

/-- Fair-coin `sampleExp` sampler of `PbsBlindingCoinsWord` (`4` exponent draws). -/
@[expose] noncomputable def pbsSampleBlindingCoins (n : ℕ) (d : F.Desc) :
    ProbComp PbsBlindingCoinsWord := do
  let t₁ ← F.sampleExp n d
  let sc ← F.pbsSampleSignerCoins n d
  return ⟨(t₁ % F.order d).bits, sc.u, sc.s, sc.d⟩

/-- `pbsSampleBlindingCoins` is uniform strict PPT. -/
theorem isPPTOn_pbsSampleBlindingCoins :
    IsPPTOn (encProd encUnary F.encDesc) encPbsBlindingCoinsWord
      (fun input => F.pbsSampleBlindingCoins input.1 input.2) := by
  let E0 := encProd encUnary F.encDesc
  let E1 := encProd E0 encNat
  let E2 := encProd E1 encPbsSignerCoinsWord
  have p0 : ComputableInPolyTime (fun p : ((ℕ × F.Desc) × ℕ) × PbsSignerCoinsWord => p.1.1)
      E2 E0 :=
    (ComputableInPolyTime.fst E0 encNat).comp (ComputableInPolyTime.fst E1 encPbsSignerCoinsWord)
  have hd : ComputableInPolyTime (fun p : ((ℕ × F.Desc) × ℕ) × PbsSignerCoinsWord => p.1.1.2)
      E2 F.encDesc :=
    (ComputableInPolyTime.snd encUnary F.encDesc).comp p0
  have ht1 : ComputableInPolyTime (fun p : ((ℕ × F.Desc) × ℕ) × PbsSignerCoinsWord => p.1.2)
      E2 encNat :=
    (ComputableInPolyTime.snd E0 encNat).comp (ComputableInPolyTime.fst E1 encPbsSignerCoinsWord)
  have hq := F.computableInPolyTime_order.comp hd
  have hscProj : ComputableInPolyTime
      (fun p : ((ℕ × F.Desc) × ℕ) × PbsSignerCoinsWord => p.2) E2 encPbsSignerCoinsWord :=
    ComputableInPolyTime.snd E1 encPbsSignerCoinsWord
  have bu : ComputableInPolyTime (fun p : ((ℕ × F.Desc) × ℕ) × PbsSignerCoinsWord => p.2.u)
      E2 encBits :=
    (by fun_prop : ComputableInPolyTime PbsSignerCoinsWord.u encPbsSignerCoinsWord encBits).comp
      hscProj
  have bs : ComputableInPolyTime (fun p : ((ℕ × F.Desc) × ℕ) × PbsSignerCoinsWord => p.2.s)
      E2 encBits :=
    (by fun_prop : ComputableInPolyTime PbsSignerCoinsWord.s encPbsSignerCoinsWord encBits).comp
      hscProj
  have bd : ComputableInPolyTime (fun p : ((ℕ × F.Desc) × ℕ) × PbsSignerCoinsWord => p.2.d)
      E2 encBits :=
    (by fun_prop : ComputableInPolyTime PbsSignerCoinsWord.d encPbsSignerCoinsWord encBits).comp
      hscProj
  have b1 := ComputableInPolyTime.natBits.comp (.binary_mod' ht1 hq)
  have hret : ComputableInPolyTime
      (fun p : ((ℕ × F.Desc) × ℕ) × PbsSignerCoinsWord =>
        (⟨(p.1.2 % F.order p.1.1.2).bits, p.2.u, p.2.s, p.2.d⟩ : PbsBlindingCoinsWord))
      E2 encPbsBlindingCoinsWord :=
    encPbsBlindingCoinsWord_mk_polyTime b1 bu bs bd
  have h1 : IsPPTOn E0 encNat (fun p => F.sampleExp p.1 p.2) :=
    F.isPPTOn_sampleExp (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have hsc : IsPPTOn E1 encPbsSignerCoinsWord (fun p => F.pbsSampleSignerCoins p.1.1 p.1.2) :=
    F.isPPTOn_pbsSampleSignerCoins.preprocess (ComputableInPolyTime.fst E0 encNat)
  exact h1.bind_with (hsc.bind_with hret.isPPTOn)

private theorem eval_pbsSampleBlindingCoins (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.pbsSampleBlindingCoins n d) =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun t₁ =>
        ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun t₂ =>
          ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun t₃ =>
            ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun t₄ =>
              F.toPbsBlindingCoinsWord d ⟨t₁, t₂, t₃, t₄⟩ := by
  simp only [pbsSampleBlindingCoins, pbsSampleSignerCoins, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    toPbsBlindingCoinsWord, encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ZMod.val_natCast]
  rfl

/-- Ideal uniform law of encoded blinding coins. -/
@[expose] noncomputable def pbsIdealBlindingCoins (d : F.Desc) : PMF PbsBlindingCoinsWord :=
  (PMF.uniformOfFintype (BlindingCoins (F.order d))).map (F.toPbsBlindingCoinsWord d)

private theorem pbsIdealBlindingCoins_eq (d : F.Desc) :
    F.pbsIdealBlindingCoins d =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun t₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun t₂ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun t₃ =>
            (PMF.uniformOfFintype (ZMod (F.order d))).map fun t₄ =>
              F.toPbsBlindingCoinsWord d ⟨t₁, t₂, t₃, t₄⟩ := by
  let e : BlindingCoins (F.order d) ≃
      ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) :=
    ⟨fun x => (x.t₁, x.t₂, x.t₃, x.t₄), fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩,
      fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩
  rw [pbsIdealBlindingCoins, ← PMF.uniformOfFintype_map_equiv e.symm, ← PMF.uniformOfFintype_prod,
    ← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
  simp only [Equiv.coe_fn_symm_mk, PMF.map_bind, PMF.map_comp, Function.comp_def, e]

/-- `pbsSampleBlindingCoins` is within `4 / 2 ^ n` of `pbsIdealBlindingCoins`. -/
theorem closeTo_pbsSampleBlindingCoins (n : ℕ) (d : F.Desc) :
    CloseTo (F.pbsIdealBlindingCoins d) (ProbComp.eval (F.pbsSampleBlindingCoins n d))
      (4 / 2 ^ n : ℝ≥0) := by
  rw [F.pbsIdealBlindingCoins_eq d, F.eval_pbsSampleBlindingCoins n d]
  have h1 := F.closeTo_uniform_sampleExp n d
  have h4 := h1.bind fun t₁ _ => h1.bind fun t₂ _ => h1.bind fun t₃ _ =>
    (h1.map fun t₄ => F.toPbsBlindingCoinsWord d ⟨t₁, t₂, t₃, t₄⟩)
  convert h4 using 1
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add]
  congr 1
  ring

/-- Static-info key generation: draw `(pk, sk) ← schnorrSigKeyGen` and an independent public tag
`(z, _) ← schnorrSigKeyGen`, returning `(encPbsKeyPairWord (pk, z), encPbsKeyPairWord (sk, z))`. -/
@[expose] noncomputable def pbsStaticInfoKeyGen (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool × List Bool) := do
  let pksk ← F.schnorrSigKeyGen n d
  let zk ← F.schnorrSigKeyGen n d
  return (encPbsKeyPairWord (pksk.1, zk.1), encPbsKeyPairWord (pksk.2, zk.1))

/-- `pbsStaticInfoKeyGen` is uniform strict PPT. -/
theorem isPPTOn_pbsStaticInfoKeyGen :
    IsPPTOn (encProd encUnary F.encDesc) encPbsKeyPairWord
      (fun input => F.pbsStaticInfoKeyGen input.1 input.2) := by
  let E0 := encProd encUnary F.encDesc
  let E1 := encProd E0 encPbsKeyPairWord
  let E2 := encProd E1 encPbsKeyPairWord
  have h1 : IsPPTOn E0 encPbsKeyPairWord (fun p => F.schnorrSigKeyGen p.1 p.2) :=
    F.isPPTOn_schnorrSigKeyGen
  have h2 : IsPPTOn E1 encPbsKeyPairWord (fun p => F.schnorrSigKeyGen p.1.1 p.1.2) :=
    F.isPPTOn_schnorrSigKeyGen.preprocess (ComputableInPolyTime.fst E0 encPbsKeyPairWord)
  have hpksk : ComputableInPolyTime
      (fun p : ((ℕ × F.Desc) × (List Bool × List Bool)) × (List Bool × List Bool) => p.1.2)
      E2 encPbsKeyPairWord :=
    (ComputableInPolyTime.snd E0 encPbsKeyPairWord).comp
      (ComputableInPolyTime.fst E1 encPbsKeyPairWord)
  have hpk := (ComputableInPolyTime.fst encBits encBits).comp hpksk
  have hsk := (ComputableInPolyTime.snd encBits encBits).comp hpksk
  have hz := (ComputableInPolyTime.fst encBits encBits).comp
    (ComputableInPolyTime.snd E1 encPbsKeyPairWord)
  have ha := ComputableInPolyTime.encoding_comp (output := encPbsKeyPairWord) (hpk.prod hz)
  have hb := ComputableInPolyTime.encoding_comp (output := encPbsKeyPairWord) (hsk.prod hz)
  exact h1.bind_with (h2.bind_with (ha.prod hb).isPPTOn)

/-- Ideal uniform static-info key generation. -/
@[expose] noncomputable def pbsStaticInfoIdealKeyGen (d : F.Desc) :
    PMF (List Bool × List Bool) :=
  (F.schnorrIdealKeyGen d).bind fun pksk =>
    (F.schnorrIdealKeyGen d).map fun zk =>
      (encPbsKeyPairWord (pksk.1, zk.1), encPbsKeyPairWord (pksk.2, zk.1))

/-- `pbsStaticInfoKeyGen` is within `2 / 2 ^ n` of `pbsStaticInfoIdealKeyGen`. -/
theorem closeTo_pbsStaticInfoKeyGen (n : ℕ) (d : F.Desc) :
    CloseTo (F.pbsStaticInfoIdealKeyGen d) (ProbComp.eval (F.pbsStaticInfoKeyGen n d))
      (2 / 2 ^ n : ℝ≥0) := by
  rw [pbsStaticInfoIdealKeyGen, pbsStaticInfoKeyGen]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  have h : CloseTo
      ((F.schnorrIdealKeyGen d).bind fun pksk =>
        (F.schnorrIdealKeyGen d).map fun zk =>
          (encPbsKeyPairWord (pksk.1, zk.1), encPbsKeyPairWord (pksk.2, zk.1)))
      ((ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun pksk =>
        (ProbComp.eval (F.schnorrSigKeyGen n d)).map fun zk =>
          (encPbsKeyPairWord (pksk.1, zk.1), encPbsKeyPairWord (pksk.2, zk.1)))
      ((1 / 2 ^ n : ℝ≥0) + (1 / 2 ^ n : ℝ≥0)) :=
    (F.closeTo_schnorrSigKeyGen n d).bind fun _ _ => (F.closeTo_schnorrSigKeyGen n d).map _
  convert h using 1
  · simp only [← PMF.bind_pure_comp, Function.comp_def]
  · rw [← ENNReal.coe_add]
    congr 1
    ring

/-- Compound input `(n, d, m, pk, sk, z, msg)` of `pbsSignSessionHonest`. -/
abbrev encPbsSessionInput (F : PrimeOrderGroupFamily) :
    (ℕ × F.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc (encProd encUnary
    (encProd encBits (encProd encBits (encProd encBits encBits)))))

/-- Compound input `(d, m, pk, z, msg, sig)` of `pbsROMVerify`. -/
abbrev encPbsVerifyInput (F : PrimeOrderGroupFamily) :
    (F.Desc × ℕ × List Bool × List Bool × List Bool × PbsSignatureWord) ↪ List Bool :=
  encProd F.encDesc (encProd encUnary
    (encProd encBits (encProd encBits (encProd encBits encPbsSignatureWord))))

/-- Native strict oracle-PPT four-move Abe–Okamoto signing session in the word ROM. Queries the
hash oracle once on `(cm', z, msg)` and returns `none` iff the signer view check fails. -/
@[expose] noncomputable def pbsSignSessionHonest (n : ℕ) (d : F.Desc) (m : ℕ)
    (pk sk z msg : List Bool) : WordOracleComp Unit (Option PbsSignatureWord) := do
  let sc ← ProbOracleComp.sample (F.pbsSampleSignerCoins n d)
  let bc ← ProbOracleComp.sample (F.pbsSampleBlindingCoins n d)
  let cm := F.pbsSignerCommitWord d z sc
  let cm' := F.pbsBlindCommitWord d pk z cm bc
  let eps ← List.take m <$> ProbOracleComp.query ((), encPbsHashInput (cm', z, msg))
  let e := F.pbsBlindChallengeWord d eps bc
  let resp := F.pbsSignerRespondWord d sk e sc
  if F.pbsViewValidWord d pk z cm e resp then
    return some (F.pbsUnblindWord d resp bc)
  else
    return none

/-- `pbsSignSessionHonest` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_pbsSignSessionHonest :
    IsOraclePPTOn (encPbsSessionInput F) (encSilentOption encPbsSignatureWord)
      (fun p => F.pbsSignSessionHonest p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  let S0 := encPbsSessionInput F
  let S1 := encProd S0 encPbsSignerCoinsWord
  let S2 := encProd S1 encPbsBlindingCoinsWord
  let S3 := encProd S2 encBits
  let E_tl1 := encProd F.encDesc (encProd encUnary
    (encProd encBits (encProd encBits (encProd encBits encBits))))
  let E_tl2 := encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))
  let E_tl3 := encProd encBits (encProd encBits (encProd encBits encBits))
  let E_tl4 := encProd encBits (encProd encBits encBits)
  let E_tl5 := encProd encBits encBits
  have pn0 := ComputableInPolyTime.fst encUnary E_tl1
  have p_tl1 := ComputableInPolyTime.snd encUnary E_tl1
  have pd0 := (ComputableInPolyTime.fst F.encDesc E_tl2).comp p_tl1
  have p_tl2 := (ComputableInPolyTime.snd F.encDesc E_tl2).comp p_tl1
  have pm0 := (ComputableInPolyTime.fst encUnary E_tl3).comp p_tl2
  have p_tl3 := (ComputableInPolyTime.snd encUnary E_tl3).comp p_tl2
  have ppk0 := (ComputableInPolyTime.fst encBits E_tl4).comp p_tl3
  have p_tl4 := (ComputableInPolyTime.snd encBits E_tl4).comp p_tl3
  have psk0 := (ComputableInPolyTime.fst encBits E_tl5).comp p_tl4
  have p_tl5 := (ComputableInPolyTime.snd encBits E_tl5).comp p_tl4
  have pz0 := (ComputableInPolyTime.fst encBits encBits).comp p_tl5
  have pmsg0 := (ComputableInPolyTime.snd encBits encBits).comp p_tl5
  have hs1 : IsOraclePPTOn S0 encPbsSignerCoinsWord
      (fun p => ProbOracleComp.sample (F.pbsSampleSignerCoins p.1 p.2.1)) :=
    (F.isPPTOn_pbsSampleSignerCoins.preprocess (pn0.prod pd0)).isOraclePPTOn (Operation := Unit)
  have hs2 : IsOraclePPTOn S1 encPbsBlindingCoinsWord
      (fun p => ProbOracleComp.sample (F.pbsSampleBlindingCoins p.1.1 p.1.2.1)) :=
    (F.isPPTOn_pbsSampleBlindingCoins.preprocess
      ((pn0.comp (ComputableInPolyTime.fst S0 _)).prod
        (pd0.comp (ComputableInPolyTime.fst S0 _)))).isOraclePPTOn (Operation := Unit)
  have p0_2 := (ComputableInPolyTime.fst S0 encPbsSignerCoinsWord).comp
    (ComputableInPolyTime.fst S1 encPbsBlindingCoinsWord)
  have psc2 := (ComputableInPolyTime.snd S0 encPbsSignerCoinsWord).comp
    (ComputableInPolyTime.fst S1 encPbsBlindingCoinsWord)
  have pbc2 := ComputableInPolyTime.snd S1 encPbsBlindingCoinsWord
  have hcm2 := F.computableInPolyTime_pbsSignerCommitWord (pd0.comp p0_2) (pz0.comp p0_2) psc2
  have hcm'2 := F.computableInPolyTime_pbsBlindCommitWord (pd0.comp p0_2) (ppk0.comp p0_2)
    (pz0.comp p0_2) hcm2 pbc2
  have hreq : ComputableInPolyTime _ S2 encBits :=
    ComputableInPolyTime.encoding_comp (output := encPbsHashInput)
      (hcm'2.prod ((pz0.comp p0_2).prod (pmsg0.comp p0_2)))
  have hq := IsOraclePPTOn.query_take (() : Unit) hreq (pm0.comp p0_2)
  have p2_3 := ComputableInPolyTime.fst S2 encBits
  have p0_3 := p0_2.comp p2_3
  have hcm3 := hcm2.comp p2_3
  have he3 := F.computableInPolyTime_pbsBlindChallengeWord (pd0.comp p0_3)
    (ComputableInPolyTime.snd S2 encBits) (pbc2.comp p2_3)
  have hresp3 := F.computableInPolyTime_pbsSignerRespondWord (pd0.comp p0_3)
    (psk0.comp p0_3) he3 (psc2.comp p2_3)
  have hc := F.computableInPolyTime_pbsViewValidWord (pd0.comp p0_3) (ppk0.comp p0_3)
    (pz0.comp p0_3) hcm3 he3 hresp3
  have hs := (ComputableInPolyTime.optionSome encPbsSignatureWord).comp
    (F.computableInPolyTime_pbsUnblindWord (pd0.comp p0_3) hresp3 (pbc2.comp p2_3))
  exact hs1.bind_with (hs2.bind_with (hq.bind_with
    (IsOraclePPTOn.cond hc hs.isOraclePPTOn
      (ComputableInPolyTime.const (none : Option PbsSignatureWord)).isOraclePPTOn)))

/-- Native word-ROM verification of a `PbsSignatureWord` against public key `pk`, tag `z`,
message `msg`, and `m`-bit hash oracle. -/
@[expose] def pbsROMVerify (d : F.Desc) (m : ℕ) (pk z msg : List Bool) (sig : PbsSignatureWord) :
    WordOracleComp Unit Bool := do
  let cm' := F.pbsReconCommitWord d pk z sig
  let eps ← List.take m <$> ProbOracleComp.query ((), encPbsHashInput (cm', z, msg))
  return F.pbsVerifyWord d sig eps

/-- `pbsROMVerify` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_pbsROMVerify :
    IsOraclePPTOn (encPbsVerifyInput F) encBool
      (fun p => F.pbsROMVerify p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let V0 := encPbsVerifyInput F
  let V_tl1 := encProd encUnary
    (encProd encBits (encProd encBits (encProd encBits encPbsSignatureWord)))
  let V_tl2 := encProd encBits (encProd encBits (encProd encBits encPbsSignatureWord))
  let V_tl3 := encProd encBits (encProd encBits encPbsSignatureWord)
  let V_tl4 := encProd encBits encPbsSignatureWord
  have pd := ComputableInPolyTime.fst F.encDesc V_tl1
  have p1 := ComputableInPolyTime.snd F.encDesc V_tl1
  have pm := (ComputableInPolyTime.fst encUnary V_tl2).comp p1
  have p2 := (ComputableInPolyTime.snd encUnary V_tl2).comp p1
  have ppk := (ComputableInPolyTime.fst encBits V_tl3).comp p2
  have p3 := (ComputableInPolyTime.snd encBits V_tl3).comp p2
  have pz := (ComputableInPolyTime.fst encBits V_tl4).comp p3
  have p4 := (ComputableInPolyTime.snd encBits V_tl4).comp p3
  have pmsg := (ComputableInPolyTime.fst encBits encPbsSignatureWord).comp p4
  have psig := (ComputableInPolyTime.snd encBits encPbsSignatureWord).comp p4
  have hcm' := F.computableInPolyTime_pbsReconCommitWord pd ppk pz psig
  have hreq : ComputableInPolyTime _ V0 encBits :=
    ComputableInPolyTime.encoding_comp (output := encPbsHashInput) (hcm'.prod (pz.prod pmsg))
  have hq := IsOraclePPTOn.query_take (() : Unit) hreq pm
  have pV0 := ComputableInPolyTime.fst V0 encBits
  have hpost := F.computableInPolyTime_pbsVerifyWord (pd.comp pV0) (psig.comp pV0)
    (ComputableInPolyTime.snd V0 encBits)
  exact hq.bind_with hpost.isOraclePPTOn

private theorem pbsSignSessionHonest_step (d : F.Desc) (m : ℕ) (sk : List Bool)
    (u zv : F.Carrier d) (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u)
    (msg : List Bool) (sc : PbsSignerCoinsWord) (bc : PbsBlindingCoinsWord)
    (st : List (List Bool × BitString m)) :
    (ProbOracleComp.runWith
      (fun (q : Unit × List Bool) s =>
        ((ROMSignature.oracle (BitString m) q.2 s).map (Prod.map List.ofFn id)))
      (do
        let cm := F.pbsSignerCommitWord d (F.encode d zv) sc
        let cm' := F.pbsBlindCommitWord d (F.encode d u) (F.encode d zv) cm bc
        let eps ← List.take m <$> ProbOracleComp.query
          ((), encPbsHashInput (cm', F.encode d zv, msg))
        let e := F.pbsBlindChallengeWord d eps bc
        let resp := F.pbsSignerRespondWord d sk e sc
        if F.pbsViewValidWord d (F.encode d u) (F.encode d zv) cm e resp then
          F.pbsROMVerify d m (F.encode d u) (F.encode d zv) msg (F.pbsUnblindWord d resp bc)
        else
          return false) st).map Prod.fst = PMF.pure true := by
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, PMF.map_bind]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) ?_).trans
    (PMF.bind_const _ _)
  rintro ⟨c, st'⟩ hc
  obtain ⟨⟨c₁, st₁⟩, hc₁, hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
  obtain ⟨⟨c₀, st₀⟩, hc₀, hpair0⟩ := (PMF.mem_support_map_iff _ _ _).mp hc₁
  simp only [Prod.map, id_eq, Prod.mk.injEq] at hpair hpair0
  obtain ⟨rfl, rfl⟩ := hpair
  obtain ⟨rfl, rfl⟩ := hpair0
  have htake : List.take m (List.ofFn c₀) = List.ofFn c₀ :=
    List.take_of_length_le (by rw [List.length_ofFn])
  have hview := F.pbsViewValidWord_honest d sk u zv hsk sc
    (F.pbsBlindChallengeWord d (List.ofFn c₀) bc)
  obtain ⟨hrec, hver⟩ := F.pbsVerifyWord_unblind_honest d sk u zv hsk sc bc (List.ofFn c₀)
  have hor := ROMSignature.run_oracle_of_lookup_eq_some
    (ROMSignature.lookup_of_mem_support_oracle hc₀)
  simp only [htake, hview, ↓reduceIte, pbsROMVerify, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    hrec]
  change (PMF.map Prod.fst ((PMF.map (Prod.map (List.take m) id)
    (PMF.map (Prod.map List.ofFn id)
      ((ROMSignature.oracle (BitString m) (encPbsHashInput
        (F.pbsBlindCommitWord d (F.encode d u) (F.encode d zv)
          (F.pbsSignerCommitWord d (F.encode d zv) sc) bc,
        F.encode d zv, msg))).run st₀))).bind _)) = PMF.pure true
  rw [hor]
  simp only [Prod.map, id_eq, PMF.pure_map, PMF.pure_bind, htake, hver]

/-- Exact completeness of the native four-move signing session followed by `pbsROMVerify` against
any shared lazy uniform `m`-bit random oracle under valid key and canonical tag. -/
theorem pbsSignSessionHonest_complete (n : ℕ) (d : F.Desc) (m : ℕ) (sk : List Bool)
    (u zv : F.Carrier d) (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u)
    (msg : List Bool) (cache : List (List Bool × BitString m)) :
    (ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st =>
        ((ROMSignature.oracle (BitString m) q.2 st).map (Prod.map List.ofFn id)))
      (do
        match ← F.pbsSignSessionHonest n d m (F.encode d u) sk (F.encode d zv) msg with
        | none => return false
        | some sig => F.pbsROMVerify d m (F.encode d u) (F.encode d zv) msg sig)
      cache).map Prod.fst = PMF.pure true := by
  have hwrap :
      (do
        match ← F.pbsSignSessionHonest n d m (F.encode d u) sk (F.encode d zv) msg with
        | none => return false
        | some sig => F.pbsROMVerify d m (F.encode d u) (F.encode d zv) msg sig) =
      (do
        let sc ← ProbOracleComp.sample (F.pbsSampleSignerCoins n d)
        let bc ← ProbOracleComp.sample (F.pbsSampleBlindingCoins n d)
        let cm := F.pbsSignerCommitWord d (F.encode d zv) sc
        let cm' := F.pbsBlindCommitWord d (F.encode d u) (F.encode d zv) cm bc
        let eps ← List.take m <$> ProbOracleComp.query
          ((), encPbsHashInput (cm', F.encode d zv, msg))
        let e := F.pbsBlindChallengeWord d eps bc
        let resp := F.pbsSignerRespondWord d sk e sc
        if F.pbsViewValidWord d (F.encode d u) (F.encode d zv) cm e resp then
          F.pbsROMVerify d m (F.encode d u) (F.encode d zv) msg (F.pbsUnblindWord d resp bc)
        else
          return false) := by
    simp only [pbsSignSessionHonest, bind_assoc]
    congr 1 with sc; congr 1 with bc; congr 1 with eps
    split_ifs <;> rfl
  rw [hwrap, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind,
    PMF.bind_map]
  dsimp only [Function.comp_def]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) ?_).trans
    (PMF.bind_const _ _)
  intro sc _
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) ?_).trans
    (PMF.bind_const _ _)
  intro bc _
  exact F.pbsSignSessionHonest_step d m sk u zv hsk msg sc bc cache

/-! ### Static-info word-ROM and native-ROM schemes -/

/-- Witness-indistinguishable Schnorr-OR Sigma protocol for Abe–Okamoto static-info signatures. -/
@[expose] noncomputable def pbsWordSigma (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    SigmaProtocol (ZMod (F.order d) ⊕ ZMod (F.order d)) (F.Carrier d × F.Carrier d)
      (F.Carrier d × CommitPair (F.Carrier d)) (BitString m) PbsSignatureWord where
  State := SignerCoins (F.order d)
  commit w y := (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
    fun (u, s, d') =>
      let sc : SignerCoins (F.order d) := ⟨u, s, d'⟩
      match w with
      | .inl _ => ((y.2, signerCommit (F.generator d) y.2 sc), sc)
      | .inr _ => ((y.2, ⟨sc.u • F.generator d + sc.s • y.1, sc.d • F.generator d⟩), sc)
  respond w _ sc eps :=
    match w with
    | .inl x =>
      let resp := signerRespond x sc (F.challengeEmbedding d hm eps)
      F.toPbsSignatureWord d ⟨resp.r, resp.c, resp.s, resp.d⟩
    | .inr α =>
      let d' := F.challengeEmbedding d hm eps - sc.s
      let s' := sc.d - d' * α
      F.toPbsSignatureWord d ⟨sc.u, sc.s, s', d'⟩
  verify y t eps sigW :=
    let sig := F.decodePbsSignature d sigW
    decide (t.1 = y.2 ∧ reconCommit (F.generator d) y.1 y.2 sig = t.2 ∧
      sig.omega + sig.delta = F.challengeEmbedding d hm eps)

/-- Witness relation `(inl x, (pk, z)) ↦ x•g = pk`, `(inr α, (pk, z)) ↦ α•g = z`. -/
@[expose] def PbsOrWitnessRel (d : F.Desc) :
    (ZMod (F.order d) ⊕ ZMod (F.order d)) → (F.Carrier d × F.Carrier d) → Prop
  | .inl x, (pk, _) => x • F.generator d = pk
  | .inr α, (_, z) => α • F.generator d = z

noncomputable instance (d : F.Desc) : DecidableRel (F.PbsOrWitnessRel d) :=
  fun _ _ => Classical.propDecidable _

/-- Characterization of `pbsWordSigma` acceptance. -/
theorem pbsWordSigma_accepts_iff (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (y : F.Carrier d × F.Carrier d) (t : F.Carrier d × CommitPair (F.Carrier d))
    (eps : BitString m) (sigW : PbsSignatureWord) :
    (F.pbsWordSigma d hm).Accepts y t eps sigW ↔
      t.1 = y.2 ∧ reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW) = t.2 ∧
        (F.decodePbsSignature d sigW).omega + (F.decodePbsSignature d sigW).delta =
          F.challengeEmbedding d hm eps := by
  simp [SigmaProtocol.Accepts, pbsWordSigma]

/-- `pbsWordSigma` is complete for `PbsOrWitnessRel`. -/
theorem pbsWordSigma_complete (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordSigma d hm).Complete (F.PbsOrWitnessRel d) := by
  intro w ⟨pk, z⟩ hw eps tr hmem
  dsimp only [PbsOrWitnessRel] at hw
  cases w with
  | inl x =>
    simp only [SigmaProtocol.transcript, pbsWordSigma, PMF.map_comp, PMF.mem_support_map_iff,
      Function.comp_def] at hmem
    obtain ⟨p, _, rfl⟩ := hmem
    rw [pbsWordSigma_accepts_iff]
    refine ⟨rfl, ?_, by simp [decodePbsSignature_toWord, signerRespond]⟩
    simp only [decodePbsSignature_toWord, reconCommit, signerRespond, signerCommit]
    rw [CommitPair.mk.injEq]
    exact ⟨by rw [← hw]; module, rfl⟩
  | inr α =>
    simp only [SigmaProtocol.transcript, pbsWordSigma, PMF.map_comp, PMF.mem_support_map_iff,
      Function.comp_def] at hmem
    obtain ⟨p, _, rfl⟩ := hmem
    rw [pbsWordSigma_accepts_iff]
    refine ⟨rfl, ?_, by simp [decodePbsSignature_toWord]⟩
    simp only [decodePbsSignature_toWord, reconCommit]
    rw [CommitPair.mk.injEq]
    exact ⟨rfl, by rw [← hw]; module⟩

/-- Witness-free OR simulator for `pbsWordSigma`. -/
@[expose] noncomputable def pbsWordSimulate (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (y : F.Carrier d × F.Carrier d) (eps : BitString m) :
    PMF ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) :=
  (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
    fun (rho, omega, sigma) =>
      let delta := F.challengeEmbedding d hm eps - omega
      let sig : Protocols.PartiallyBlindSig.Signature (F.order d) := ⟨rho, omega, sigma, delta⟩
      ((y.2, reconCommit (F.generator d) y.1 y.2 sig), F.toPbsSignatureWord d sig)

/-- `pbsWordSigma` satisfies exact `SpecialHVZK` with `pbsWordSimulate`. -/
theorem pbsWordSigma_specialHVZK (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordSigma d hm).SpecialHVZK (F.PbsOrWitnessRel d) (F.pbsWordSimulate d hm) where
  accepts y eps tr hmem := by
    obtain ⟨p, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    rw [pbsWordSigma_accepts_iff]
    simp [decodePbsSignature_toWord]
  transcript_eq w y hw eps := by
    obtain ⟨pk, z⟩ := y
    let e : (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) ≃
        (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :=
      match w with
      | .inl x =>
        { toFun := fun (u, s, d') =>
            let c := F.challengeEmbedding d hm eps - d'
            (u - c * x, c, s)
          invFun := fun (r, c, s) =>
            let d' := F.challengeEmbedding d hm eps - c
            (r + c * x, s, d')
          left_inv := fun ⟨u, s, d'⟩ => by simp [sub_sub_cancel]
          right_inv := fun ⟨r, c, s⟩ => by simp [sub_sub_cancel] }
      | .inr α =>
        { toFun := fun (r, c, u_z) =>
            let d' := F.challengeEmbedding d hm eps - c
            (r, c, u_z - d' * α)
          invFun := fun (r, c, s) =>
            let d' := F.challengeEmbedding d hm eps - c
            (r, c, s + d' * α)
          left_inv := fun ⟨r, c, u_z⟩ => by simp
          right_inv := fun ⟨r, c, s⟩ => by simp }
    rw [SigmaProtocol.transcript, pbsWordSimulate, ← PMF.uniformOfFintype_map_equiv e]
    simp only [pbsWordSigma, PMF.map_comp, Function.comp_def]
    refine congrArg (fun f => PMF.map f _) (funext fun (a, b, c) => ?_)
    cases w with
    | inl x =>
      dsimp only [PbsOrWitnessRel] at hw
      dsimp only [e, Equiv.coe_fn_mk]
      refine Prod.ext (Prod.ext rfl ?_)
        (congrArg (F.toPbsSignatureWord d) (by simp [signerRespond, sub_sub_cancel]))
      rw [CommitPair.mk.injEq]
      exact ⟨by simp only [signerCommit, reconCommit]; rw [← hw]; module,
        by simp [signerCommit, reconCommit, sub_sub_cancel]⟩
    | inr α =>
      dsimp only [PbsOrWitnessRel] at hw
      dsimp only [e, Equiv.coe_fn_mk]
      refine Prod.ext (Prod.ext rfl ?_) (congrArg (F.toPbsSignatureWord d) (by simp))
      rw [CommitPair.mk.injEq]
      exact ⟨rfl, by simp only [reconCommit]; rw [← hw]; module⟩

/-- Two-fork OR-branch extractor for `pbsWordSigma`. -/
@[expose] noncomputable def pbsWordExtract (d : F.Desc) {m : ℕ} (_ : 2 ^ m ≤ F.order d)
    (_ : F.Carrier d × F.Carrier d) (_ : F.Carrier d × CommitPair (F.Carrier d))
    (_ : BitString m) (sigW₁ : PbsSignatureWord) (_ : BitString m) (sigW₂ : PbsSignatureWord) :
    ZMod (F.order d) ⊕ ZMod (F.order d) :=
  let s₁ := F.decodePbsSignature d sigW₁
  let s₂ := F.decodePbsSignature d sigW₂
  if s₁.omega ≠ s₂.omega then
    .inl (extractDlog s₁.rho s₁.omega s₂.rho s₂.omega)
  else
    .inr (extractDlog s₁.sigma s₁.delta s₂.sigma s₂.delta)

private theorem pbs_extractDlog_eq {G : Type*} {q : ℕ} [Fact q.Prime] [AddCommGroup G]
    [Module (ZMod q) G] {g y : G} {r₁ c₁ r₂ c₂ : ZMod q}
    (heq : r₁ • g + c₁ • y = r₂ • g + c₂ • y) (hne : c₁ ≠ c₂) :
    extractDlog r₁ c₁ r₂ c₂ • g = y := by
  have h1 : (c₁ - c₂) • y = (r₂ - r₁) • g := by
    rw [sub_smul, sub_smul, sub_eq_iff_eq_add]
    calc c₁ • y = (r₁ • g + c₁ • y) - r₁ • g := (add_sub_cancel_left _ _).symm
      _ = (r₂ • g + c₂ • y) - r₁ • g := by rw [heq]
      _ = r₂ • g - r₁ • g + c₂ • y := add_sub_right_comm _ _ _
  rw [extractDlog, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]

/-- `pbsWordSigma` satisfies `SpecialSoundness` via `PartiallyBlindSig.extractDlog`. -/
theorem pbsWordSigma_specialSoundness (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordSigma d hm).SpecialSoundness (F.PbsOrWitnessRel d) (F.pbsWordExtract d hm) := by
  intro ⟨pk, z⟩ ⟨z', cm'⟩ eps₁ sigW₁ eps₂ sigW₂ hne hv₁ hv₂
  rw [pbsWordSigma_accepts_iff] at hv₁ hv₂
  obtain ⟨hz', hrec₁, hchal₁⟩ := hv₁
  obtain ⟨-, hrec₂, hchal₂⟩ := hv₂
  dsimp only at hz' hrec₁ hrec₂ hchal₁ hchal₂
  subst hz'
  have hrecon := hrec₁.trans hrec₂.symm
  have hhash : (F.decodePbsSignature d sigW₁).omega + (F.decodePbsSignature d sigW₁).delta ≠
      (F.decodePbsSignature d sigW₂).omega + (F.decodePbsSignature d sigW₂).delta := by
    rw [hchal₁, hchal₂]
    exact (F.challengeEmbedding d hm).injective.ne hne
  dsimp only [pbsWordExtract]
  split_ifs with hω
  · exact pbs_extractDlog_eq (congrArg CommitPair.a hrecon) hω
  · have hδ : (F.decodePbsSignature d sigW₁).delta ≠ (F.decodePbsSignature d sigW₂).delta := by
      intro h; apply hhash; rw [not_not.mp hω, h]
    exact pbs_extractDlog_eq (congrArg CommitPair.b hrecon) hδ

private theorem pbsCommit_hinj_le (d : F.Desc) (t : F.Carrier d × CommitPair (F.Carrier d))
    (f : ZMod (F.order d) → F.Carrier d × CommitPair (F.Carrier d)) (hf : Function.Injective f) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).map f) t ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply]
  by_cases ht : ∃ a, f a = t
  · obtain ⟨a, rfl⟩ := ht
    simp only [hf.eq_iff, tsum_ite_eq', PMF.uniformOfFintype_apply, ZMod.card, le_refl]
  · simp [show ∀ a, t ≠ f a from fun a h => ht ⟨a, h.symm⟩]

private theorem pbsCommit_left_eq (d : F.Desc) (y : F.Carrier d × F.Carrier d) :
    ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        fun sc => (y.2, signerCommit (F.generator d) y.2 ⟨sc.1, sc.2.1, sc.2.2⟩)) =
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun sd =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun u =>
          (y.2, signerCommit (F.generator d) y.2 ⟨u, sd.1, sd.2⟩) := by
  let e : (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) ≃
      (ZMod (F.order d) × ZMod (F.order d)) × ZMod (F.order d) :=
    ⟨fun x => ((x.2.1, x.2.2), x.1), fun p => (p.2, p.1.1, p.1.2),
      fun ⟨_, _, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  rw [← PMF.uniformOfFintype_map_equiv e.symm, ← PMF.uniformOfFintype_prod]
  simp [PMF.map_bind, PMF.map_comp, Function.comp_def, e]

private theorem pbsCommit_right_eq (d : F.Desc) (y : F.Carrier d × F.Carrier d) :
    ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        fun sc => (y.2, (⟨sc.1 • F.generator d + sc.2.1 • y.1,
          sc.2.2 • F.generator d⟩ : CommitPair (F.Carrier d)))) =
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun us =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun dv =>
          (y.2, (⟨us.1 • F.generator d + us.2 • y.1,
            dv • F.generator d⟩ : CommitPair (F.Carrier d))) := by
  let e : (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) ≃
      (ZMod (F.order d) × ZMod (F.order d)) × ZMod (F.order d) :=
    ⟨fun x => ((x.1, x.2.1), x.2.2), fun p => (p.1.1, p.1.2, p.2),
      fun ⟨_, _, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  rw [← PMF.uniformOfFintype_map_equiv e.symm, ← PMF.uniformOfFintype_prod]
  simp [PMF.map_bind, PMF.map_comp, Function.comp_def, e]

private theorem pbsCommit_bind_le {α : Type} [Fintype α] [Nonempty α] (d : F.Desc)
    (f : α → ZMod (F.order d) → F.Carrier d × CommitPair (F.Carrier d))
    (hinj : ∀ a, Function.Injective (f a)) (t : F.Carrier d × CommitPair (F.Carrier d)) :
    ((PMF.uniformOfFintype α).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map (f a)) t ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  rw [PMF.bind_apply]
  calc ∑' a, PMF.uniformOfFintype α a *
        ((PMF.uniformOfFintype (ZMod (F.order d))).map (f a)) t
      ≤ ∑' a, PMF.uniformOfFintype α a * (F.order d : ℝ≥0∞)⁻¹ :=
        tsum_le_tsum fun a => by gcongr; exact pbsCommit_hinj_le F d t _ (hinj a)
    _ = (F.order d : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Unpredictable commitments for `pbsWordSigma`: `≤ 1 / F.order d`. -/
theorem pbsWordSigma_commit_map_fst_le (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (w : ZMod (F.order d) ⊕ ZMod (F.order d)) (y : F.Carrier d × F.Carrier d)
    (t : F.Carrier d × CommitPair (F.Carrier d)) :
    ((F.pbsWordSigma d hm).commit w y).map Prod.fst t ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  rw [pbsWordSigma, PMF.map_comp]
  dsimp only [Function.comp_def]
  cases w with
  | inl _ =>
    rw [pbsCommit_left_eq]
    exact pbsCommit_bind_le F d
      (fun (sd : ZMod (F.order d) × ZMod (F.order d)) u =>
        (y.2, signerCommit (F.generator d) y.2 ⟨u, sd.1, sd.2⟩))
      (fun _ _ _ h => F.smul_generator_injective d (congrArg (fun p => p.2.a) h)) t
  | inr _ =>
    rw [pbsCommit_right_eq]
    exact pbsCommit_bind_le F d
      (fun (us : ZMod (F.order d) × ZMod (F.order d)) dv =>
        (y.2, ⟨us.1 • F.generator d + us.2 • y.1, dv • F.generator d⟩))
      (fun _ _ _ h => F.smul_generator_injective d (congrArg (fun p => p.2.b) h)) t

/-- Injective ROM hash embedding mapping `(msg, (z, cm'))` to `encPbsHashInput (cm', z, msg)`. -/
@[expose] def pbsHashPointEmbedding (d : F.Desc) :
    (List Bool × (F.Carrier d × CommitPair (F.Carrier d))) ↪ List Bool where
  toFun := fun (msg, (z, cm)) =>
    encPbsHashInput (F.toPbsCommitPairWord d cm, F.encode d z, msg)
  inj' := fun (msg₁, (z₁, cm₁)) (msg₂, (z₂, cm₂)) h => by
    obtain ⟨hcm, hzm⟩ := Prod.mk.inj (encPbsHashInput.injective h)
    obtain ⟨hz, hmsg⟩ := Prod.mk.inj hzm
    exact Prod.ext hmsg (Prod.ext (F.encode_injective d hz) (F.toPbsCommitPairWord_injective d hcm))

/-- Ideal static-info witness-statement key generator `((x, α_z) ← uniform)`. -/
@[expose] noncomputable def pbsIdealWitnessKeyGen (d : F.Desc) :
    PMF ((ZMod (F.order d) ⊕ ZMod (F.order d)) × (F.Carrier d × F.Carrier d)) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun α =>
      (.inl x, (x • F.generator d, α • F.generator d))

theorem mem_support_pbsIdealWitnessKeyGen (d : F.Desc)
    {key : (ZMod (F.order d) ⊕ ZMod (F.order d)) × (F.Carrier d × F.Carrier d)}
    (h : key ∈ (F.pbsIdealWitnessKeyGen d).support) : F.PbsOrWitnessRel d key.1 key.2 := by
  simp only [pbsIdealWitnessKeyGen, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨x, _, α, _, rfl⟩ := h
  rfl

/-- Canonical word-ROM Fiat–Shamir instantiation of Abe–Okamoto static-info signatures. -/
@[expose] noncomputable def pbsWordROMScheme (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    ROMSignature.Scheme (F.Carrier d × F.Carrier d)
      ((ZMod (F.order d) ⊕ ZMod (F.order d)) × (F.Carrier d × F.Carrier d))
      (List Bool) ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord)
      (List Bool) (BitString m) :=
  fiatShamir (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) (F.pbsIdealWitnessKeyGen d)

/-- Word-ROM scheme correctness. -/
theorem pbsWordROMScheme_correct (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordROMScheme d hm).Correct :=
  fiatShamir_correct (F.pbsHashPointEmbedding d) (F.pbsWordSigma_complete d hm)
    fun _ h => F.mem_support_pbsIdealWitnessKeyGen d h

/-- Concrete word-interface static-info scheme with explicit key and signer-coin laws. -/
@[expose] noncomputable def pbsStaticInfoEncodedROMScheme (d : F.Desc) (m : ℕ)
    (keyLaw : PMF (List Bool × List Bool))
    (coinsLaw : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString m) where
  keyGen := keyLaw
  SignCoins := ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)
  signCoins _ _ := coinsLaw
  sign skz msg := fun (u, s, dv) =>
    let (sk, z) := (Decoder.bits.pair Decoder.bits).decode skz
    let scW := F.toPbsSignerCoinsWord d ⟨u, s, dv⟩
    let cmW := F.pbsSignerCommitWord d z scW
    (fun eps =>
      let resp := F.pbsSignerRespondWord d sk (List.ofFn eps) scW
      encPbsSignatureWord ⟨resp.r, resp.c, resp.s, resp.d⟩) <$>
      OracleComp.query (encPbsHashInput (cmW, z, msg))
  verify pkz msg sig :=
    let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
    let sigW := decoderPbsSignatureWord.decode sig
    let cmW := F.pbsReconCommitWord d pk z sigW
    (fun eps => F.pbsVerifyWord d sigW (List.ofFn eps)) <$>
      OracleComp.query (encPbsHashInput (cmW, z, msg))

/-- **The Abe–Okamoto static-info signature scheme in the ROM** with native `sampleExp` keygen,
public tag generation, and signer randomness (`3` exponent draws per signature). -/
@[expose] noncomputable def pbsStaticInfoNativeROMScheme (n : ℕ) (d : F.Desc) (m : ℕ) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString m) :=
  F.pbsStaticInfoEncodedROMScheme d m (ProbComp.eval (F.pbsStaticInfoKeyGen n d))
    ((ProbComp.eval (F.pbsSampleSignerCoins n d)).map fun sc =>
      (ofBits sc.u, ofBits sc.s, ofBits sc.d))

/-- Adapt a word forger `A` to the canonical statement `(pk, z)` and `(T × Z)` output of
`pbsWordROMScheme`. -/
@[expose] def pbsDecodedForger (d : F.Desc) {Digest : Type}
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest) :
    Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) Digest where
  Coins := A.Coins
  coins := A.coins
  forge y coins :=
    (fun out : List Bool × List Bool =>
      let sigW := decoderPbsSignatureWord.decode out.2
      let cm := reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)
      (out.1, ((y.2, cm), sigW))) <$>
    OracleComp.interpret (OracleComp.sumHandler
      (fun msg => (fun s : _ × PbsSignatureWord => encPbsSignatureWord s.2) <$>
        OracleComp.query (spec := ForgerSpec _ _ _ Digest) (Sum.inl msg))
      (fun word => OracleComp.query (spec := ForgerSpec _ _ _ Digest) (Sum.inr word)))
      (A.forge (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coins)

/-- Preserves both call budgets of any word forger. -/
theorem callBounded_pbsDecodedForger (d : F.Desc) {Digest : Type}
    {A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (F.pbsDecodedForger d A).CallBounded Qs Qro := by
  intro y coins
  have hroute (cost : List Bool ⊕ List Bool → ℕ) (q : List Bool ⊕ List Bool) :
      IsCostBounded cost (OracleComp.sumHandler
        (fun msg => (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
            encPbsSignatureWord s.2) <$>
          OracleComp.query (spec := ForgerSpec _ _ _ Digest) (Sum.inl msg))
        (fun word => OracleComp.query (spec := ForgerSpec _ _ _ Digest) (Sum.inr word)) q)
        (cost q) := by
    cases q with
    | inl _ => exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
    | inr _ => exact IsCostBounded.query _
  exact ⟨(isCostBounded_map_iff _ _ _).mpr
      (IsCostBounded.interpret (hroute signingCost)
        (hA (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coins).1),
    (isCostBounded_map_iff _ _ _).mpr
      (IsCostBounded.interpret (hroute hashCost)
        (hA (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coins).2)⟩

private theorem pbsStaticInfoEncodedROMScheme_sign_eq {d : F.Desc} {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (keyLaw : PMF (List Bool × List Bool))
    (coinsLaw : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))
    (x : ZMod (F.order d)) (pk zv : F.Carrier d) (msg : List Bool)
    (p : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :
    (F.pbsStaticInfoEncodedROMScheme d m keyLaw coinsLaw).sign
        (encPbsKeyPairWord (F.encScalar d x, F.encode d zv)) msg p =
      (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
          encPbsSignatureWord s.2) <$>
        (F.pbsWordROMScheme d hm).sign (.inl x, (pk, zv)) msg
          ((zv, signerCommit (F.generator d) zv ⟨p.1, p.2.1, p.2.2⟩), ⟨p.1, p.2.1, p.2.2⟩) := by
  rcases p with ⟨u, s, dv⟩
  simp only [pbsStaticInfoEncodedROMScheme, pbsWordROMScheme, fiatShamir, pbsWordSigma,
    pbsHashPointEmbedding, Decoder.decode_enc, pbsSignerCommitWord_encode,
    decodePbsSignerCoins_toWord, Functor.map_map]
  congr 1
  funext eps
  have hce : F.challengeEmbedding d hm eps = (ofBits (List.ofFn eps) : ZMod (F.order d)) := rfl
  have hs := F.decodePbsSignerResp_pbsSignerRespondWord d (F.encScalar d x) (List.ofFn eps)
    (F.toPbsSignerCoinsWord d ⟨u, s, dv⟩)
  rw [decodePbsSignerCoins_toWord, encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ofBits_bits, ZMod.natCast_zmod_val] at hs
  have hr : F.pbsSignerRespondWord d (F.encScalar d x) (List.ofFn eps)
      (F.toPbsSignerCoinsWord d ⟨u, s, dv⟩) =
      F.toPbsSignerRespWord d (signerRespond x ⟨u, s, dv⟩
        (F.challengeEmbedding d hm eps)) := by
    rw [hce]
    apply (by
      intro a b h1 h2 h3 h4
      exact PbsSignerRespWord.ext h1 h2 h3 h4 : ∀ {a b : PbsSignerRespWord},
        a.r = b.r → a.c = b.c → a.s = b.s → a.d = b.d → a = b)
    · have := congrArg ZMod.val (congrArg SignerResp.r hs)
      simpa [pbsSignerRespondWord, toPbsSignerRespWord, encScalar, encNat_apply,
        ← ZMod.val_natCast, ofBits_bits, decodePbsSignerResp, signerRespond] using this
    · have := congrArg ZMod.val (congrArg SignerResp.c hs)
      simpa [pbsSignerRespondWord, toPbsSignerRespWord, encScalar, encNat_apply,
        ← ZMod.val_natCast, ofBits_bits, decodePbsSignerResp, signerRespond] using this
    · simp [pbsSignerRespondWord, toPbsSignerRespWord, toPbsSignerCoinsWord, encScalar,
        encNat_apply, ofBits_bits, Nat.mod_eq_of_lt (ZMod.val_lt _), signerRespond]
    · simp [pbsSignerRespondWord, toPbsSignerRespWord, toPbsSignerCoinsWord, encScalar,
        encNat_apply, ofBits_bits, Nat.mod_eq_of_lt (ZMod.val_lt _), signerRespond]
  rw [hr]
  rfl

private theorem pbsStaticInfoEncodedROMScheme_verify_eq {d : F.Desc} {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) (keyLaw : PMF (List Bool × List Bool))
    (coinsLaw : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))
    (pk zv : F.Carrier d) (msg rawSig : List Bool) :
    (F.pbsStaticInfoEncodedROMScheme d m keyLaw coinsLaw).verify
        (encPbsKeyPairWord (F.encode d pk, F.encode d zv)) msg rawSig =
      (F.pbsWordROMScheme d hm).verify (pk, zv) msg
        ((zv, reconCommit (F.generator d) pk zv
            (F.decodePbsSignature d (decoderPbsSignatureWord.decode rawSig))),
          decoderPbsSignatureWord.decode rawSig) := by
  simp only [pbsStaticInfoEncodedROMScheme, pbsWordROMScheme, fiatShamir, pbsWordSigma,
    pbsHashPointEmbedding, Decoder.decode_enc, pbsReconCommitWord_encode]
  congr 1
  funext eps
  have hce : F.challengeEmbedding d hm eps = (ofBits (List.ofFn eps) : ZMod (F.order d)) := rfl
  rw [hce, Bool.eq_iff_iff, pbsVerifyWord_eq_true_iff, decide_eq_true_iff]
  simp

private theorem runWith_pbsStaticInfoEncodedROMScheme_sign_ideal (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) (keyLaw : PMF (List Bool × List Bool))
    (x : ZMod (F.order d)) (pk zv : F.Carrier d)
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString m))
    (msg : List Bool) (state : Store) :
    ((F.pbsStaticInfoEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))).signCoins
        (encPbsKeyPairWord (F.encScalar d x, F.encode d zv)) msg).bind
      (fun sc => runWith reply ((F.pbsStaticInfoEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))).sign
        (encPbsKeyPairWord (F.encScalar d x, F.encode d zv)) msg sc) state) =
      (((F.pbsWordROMScheme d hm).signCoins (.inl x, (pk, zv)) msg).bind fun coins =>
        runWith reply ((F.pbsWordROMScheme d hm).sign (.inl x, (pk, zv)) msg coins) state).map
          (Prod.map (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
            encPbsSignatureWord s.2) id) := by
  change (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).bind _ = _
  simp only [pmf_norm, pbsWordROMScheme, fiatShamir, pbsWordSigma]
  apply PMF.bind_congr_on_support
  intro sc _
  rw [F.pbsStaticInfoEncodedROMScheme_sign_eq hm keyLaw _ x pk zv msg sc, runWith_map]
  rfl

private theorem runWith_pbsDecodedForger (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (keyLaw : PMF (List Bool × List Bool))
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    (x : ZMod (F.order d)) (pk zv pk₀ zv₀ : F.Carrier d) (coins : A.Coins)
    (state : List (List Bool × BitString m) × List (List Bool)) :
    runWith (handler (F.pbsWordROMScheme d hm) (.inl x, (pk, zv)))
      ((F.pbsDecodedForger d A).forge (pk₀, zv₀) coins) state =
      (runWith (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))))
        (encPbsKeyPairWord (F.encScalar d x, F.encode d zv)))
        (A.forge (encPbsKeyPairWord (F.encode d pk₀, F.encode d zv₀)) coins) state).map
          (Prod.map (Prod.map id (fun raw =>
            let sigW := decoderPbsSignatureWord.decode raw
            ((zv₀, reconCommit (F.generator d) pk₀ zv₀ (F.decodePbsSignature d sigW)), sigW)))
            id) := by
  unfold pbsDecodedForger
  rw [runWith_map]
  congr 1
  rw [← OracleComp.substitute_eq_interpret, OracleComp.runWith_substitute]
  congr 2 with q : 1
  cases q with
  | inl msg =>
    funext st
    change (((fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
        encPbsSignatureWord s.2) <$>
      handler (F.pbsWordROMScheme d hm) (.inl x, (pk, zv)) (Sum.inl msg)).run st) = _
    rw [StateT.run_map]
    simpa only [pmf_norm, StateT.run, handler, PMF.map, Prod.map, id_eq,
      OracleComp.runWith_eq_run_interpret] using
      congrArg (PMF.map fun out => (out.1, (out.2, msg :: st.2)))
        (F.runWith_pbsStaticInfoEncodedROMScheme_sign_ideal d hm keyLaw x pk zv
          (oracle (BitString m)) msg st.1).symm
  | inr word => simp [sumHandler, handler]

/-- Exact equality of ideal static-info EUF-CMA game and `pbsWordROMScheme` EUF-CMA game. -/
theorem eufCmaGame_pbsStaticInfoEncodedROMScheme_eq (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m)) :
    eufCmaGame (F.pbsStaticInfoEncodedROMScheme d m (F.pbsStaticInfoIdealKeyGen d)
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))) A =
      eufCmaGame (F.pbsWordROMScheme d hm) (F.pbsDecodedForger d A) := by
  have hkey : (F.pbsStaticInfoEncodedROMScheme d m (F.pbsStaticInfoIdealKeyGen d)
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))).keyGen =
      ((F.pbsWordROMScheme d hm).keyGen).map
        (fun ((pk, z), w, _) =>
          let x := match w with | .inl x => x | .inr _ => 0
          (encPbsKeyPairWord (F.encode d pk, F.encode d z),
            encPbsKeyPairWord (F.encScalar d x, F.encode d z))) := by
    simp only [pbsStaticInfoEncodedROMScheme, pbsStaticInfoIdealKeyGen, schnorrIdealKeyGen,
      pbsWordROMScheme, fiatShamir, pbsIdealWitnessKeyGen, PMF.map_bind, PMF.map_comp,
      PMF.bind_map, Function.comp_def]
  unfold eufCmaGame
  rw [hkey]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
  apply PMF.bind_congr_on_support
  rintro ⟨y₀, w, y₁⟩ hmem
  simp only [pbsWordROMScheme, fiatShamir, pbsIdealWitnessKeyGen, PMF.mem_support_map_iff,
    PMF.mem_support_bind_iff] at hmem
  obtain ⟨⟨w', y'⟩, ⟨x, _, α, _, heq⟩, hpair⟩ := hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hpair
  apply PMF.bind_congr_on_support
  intro coins _
  rw [← OracleComp.runWith_eq_run_interpret
    (handler (F.pbsStaticInfoEncodedROMScheme d m (F.pbsStaticInfoIdealKeyGen d)
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))))
      (encPbsKeyPairWord (F.encScalar d x, F.encode d (α • F.generator d))))
    (A.forge (encPbsKeyPairWord (F.encode d (x • F.generator d), F.encode d (α • F.generator d)))
      coins) ([], [])]
  rw [← OracleComp.runWith_eq_run_interpret
    (handler (F.pbsWordROMScheme d hm) (.inl x, (x • F.generator d, α • F.generator d)))
    ((F.pbsDecodedForger d A).forge (x • F.generator d, α • F.generator d) coins) ([], [])]
  rw [F.runWith_pbsDecodedForger d hm (F.pbsStaticInfoIdealKeyGen d) A x
    (x • F.generator d) (α • F.generator d) (x • F.generator d) (α • F.generator d) coins ([], []),
    PMF.bind_map]
  apply PMF.bind_congr_on_support
  intro out _
  simp only [Function.comp_def, Prod.map, id_eq,
    F.pbsStaticInfoEncodedROMScheme_verify_eq hm]

private theorem closeTo_pbsSignerCoins (n : ℕ) (d : F.Desc) :
    CloseTo
      ((ProbComp.eval (F.pbsSampleSignerCoins n d)).map fun sc =>
        ((ofBits sc.u : ZMod (F.order d)), (ofBits sc.s : ZMod (F.order d)),
          (ofBits sc.d : ZMod (F.order d))))
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))
      (3 / 2 ^ n : ℝ≥0) := by
  have hm := (F.closeTo_pbsSampleSignerCoins n d).symm.map fun w : PbsSignerCoinsWord =>
    ((ofBits w.u : ZMod (F.order d)), (ofBits w.s : ZMod (F.order d)),
      (ofBits w.d : ZMod (F.order d)))
  simpa only [PMF.map_comp, Function.comp_def, toPbsSignerCoinsWord, encScalar,
    Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, ZMod.natCast_zmod_val,
    show (fun x : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) =>
      (x.1, x.2.1, x.2.2)) = id from funext fun ⟨_, _, _⟩ => rfl, PMF.map_id] using hm

/-- Adaptive signing pays `3 / 2 ^ n` sampler error per signing call, retaining cache and log. -/
theorem closeTo_runWith_pbsStaticInfoEncodedROMScheme (n : ℕ) (d : F.Desc) (m : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (sk : List Bool) {α : Type}
    (program : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m)) α)
    {Qs : ℕ} (h : IsCostBounded signingCost program Qs)
    (state : List (List Bool × BitString m) × List (List Bool)) :
    CloseTo
      (runWith (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw
        ((ProbComp.eval (F.pbsSampleSignerCoins n d)).map fun sc =>
          (ofBits sc.u, ofBits sc.s, ofBits sc.d))) sk) program state)
      (runWith (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))) sk)
        program state)
      (Qs * (3 / 2 ^ n : ℝ≥0)) := by
  apply Cslib.OracleComp.IsCostBounded.closeTo_runWith h
  intro q st
  cases q with
  | inl msg =>
    simpa only [signingCost, Nat.cast_one, one_mul, handler, pbsStaticInfoEncodedROMScheme,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, OracleComp.runWith_eq_run_interpret] using
      (F.closeTo_pbsSignerCoins n d).bind_left fun sc => do
        let signed ← runWith (oracle (BitString m))
          ((F.pbsStaticInfoEncodedROMScheme d m keyLaw
            (PMF.uniformOfFintype
              (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))).sign sk msg sc) st.1
        return (signed.1, (signed.2, msg :: st.2))
  | inr word =>
    simpa only [signingCost, Nat.cast_zero, zero_mul, handler] using
      CloseTo.refl (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))) sk
        (Sum.inr word) st)

/-- Statistical distance between `pbsStaticInfoNativeROMScheme` and canonical `pbsWordROMScheme`. -/
theorem closeTo_eufCmaGame_pbsStaticInfoNativeROMScheme (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    CloseTo (eufCmaGame (F.pbsStaticInfoNativeROMScheme n d m) A)
      (eufCmaGame (F.pbsWordROMScheme d hm) (F.pbsDecodedForger d A))
      ((3 * Qs + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  unfold pbsStaticInfoNativeROMScheme
  rw [← F.eufCmaGame_pbsStaticInfoEncodedROMScheme_eq d hm A]
  have hcontains (log : List (List Bool)) (msg : List Bool) :
      @List.contains (List Bool) instBEqOfDecidableEq log msg = log.contains msg :=
    Bool.eq_iff_iff.mpr (by simp)
  unfold eufCmaGame
  have hhand : ∀ (k₁ k₂ : PMF (List Bool × List Bool)) (c₁ c₂ sk : _),
      (c₁ = c₂) →
      handler (F.pbsStaticInfoEncodedROMScheme d m k₁ c₁) sk =
        handler (F.pbsStaticInfoEncodedROMScheme d m k₂ c₂) sk := by
    rintro k₁ k₂ c₁ c₂ sk rfl
    funext q st
    cases q <;> simp [handler, pbsStaticInfoEncodedROMScheme]
  have hvis : ∀ k₁ k₂ c₁ c₂,
      (F.pbsStaticInfoEncodedROMScheme d m k₁ c₁).verify =
        (F.pbsStaticInfoEncodedROMScheme d m k₂ c₂).verify := fun _ _ _ _ => rfl
  simp only [PMF.monad_bind_eq_bind, hcontains]
  have hmain :=
    (F.closeTo_pbsStaticInfoKeyGen n d).symm.bind (δ := Qs * (3 / 2 ^ n : ℝ≥0)) fun keys _ =>
      CloseTo.bind_right A.coins fun coins _ =>
        (F.closeTo_runWith_pbsStaticInfoEncodedROMScheme n d m (F.pbsStaticInfoIdealKeyGen d)
          keys.2 (A.forge keys.1 coins) (hA keys.1 coins).1 ([], [])).bind_left fun forged => do
            let verified ← runWith (oracle (BitString m))
              ((F.pbsStaticInfoEncodedROMScheme d m (F.pbsStaticInfoIdealKeyGen d)
                (PMF.uniformOfFintype
                  (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))).verify
                  keys.1 forged.1.1 forged.1.2) forged.2.1
            return verified.1 && !(forged.2.2.contains forged.1.1)
  have hdelta : (↑(2 / 2 ^ n : ℝ≥0) + ↑(↑Qs * (3 / 2 ^ n : ℝ≥0)) : ℝ≥0∞) =
      ↑((3 * Qs + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
    rw [← ENNReal.coe_add]
    congr 1
    push_cast
    ring
  convert hmain using 1
  · congr 1; funext keys; congr 1; funext coins
    rw [← OracleComp.runWith_eq_run_interpret,
      hhand _ (F.pbsStaticInfoIdealKeyGen d) _ _ keys.2 rfl,
      hvis _ (F.pbsStaticInfoIdealKeyGen d) _
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))]
    simp [OracleComp.runWith_eq_run_interpret]
  · simp [pbsStaticInfoEncodedROMScheme, OracleComp.runWith_eq_run_interpret]
  · exact hdelta.symm

/-- Transport an oracle-PPT native word forger against `pbsStaticInfoNativeROMScheme` to a
parameter-only query budget and `pbsWordROMScheme`. -/
theorem exists_closeTo_wordEufCmaGame_pbsStaticInfoNativeROMScheme
    (description : ℕ → F.Desc)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    (width : ℕ → ℕ) (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    {program : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      IsOraclePPTOn encReplayInput (encProd encBits encBits)
        (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
          c e keyC keyD) ∧
      ∀ n,
        let A := savedCoinForger machine (encBitString (width n)) c e keyC keyD n
        let budget := savedCoinBudget c e keyC keyD n
        A.CallBounded budget budget ∧
        CloseTo
          (wordEufCmaGame (encBitString (width n))
            (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) (program n))
          (eufCmaGame (F.pbsWordROMScheme (description n) (hwq n))
            (F.pbsDecodedForger (description n) A))
          ((3 * budget + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_pbsStaticInfoKeyGen.length_le
  obtain ⟨keyC, keyD, hinputBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        genC * ((encProd encUnary F.encDesc (n, description n)).length + 1) ^ genD by
      simp only [length_encProd, encUnary_apply, List.length_replicate]; fun_prop)
  obtain ⟨k, Control, hfinite, machine, c, e, hefficient, hgame⟩ :=
    exists_eufCmaGame_savedCoinForger (gen := fun n => F.pbsStaticInfoKeyGen n (description n))
      (program := program)
      (fun n keys hkeys => (length_le_encProd_left encBits encBits keys).trans
        ((hgenLength (n, description n) keys hkeys).trans (hinputBound n))) hprogram
  refine ⟨k, Control, hfinite, machine, c, e, keyC, keyD, hefficient, fun n => ?_⟩
  obtain ⟨hbudget, heq⟩ := hgame n (BitString (width n)) (encBitString (width n))
    (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) rfl
  exact ⟨hbudget, heq ▸ F.closeTo_eufCmaGame_pbsStaticInfoNativeROMScheme n (description n)
    (hwq n) _ hbudget⟩

end Cslib.Crypto.PrimeOrderGroupFamily
