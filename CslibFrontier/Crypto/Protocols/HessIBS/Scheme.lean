/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HessIBS
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Word-level Hess identity-based signatures over decodable pairing families

This module builds the word-level algorithms, polynomial-time and strict-PPT certificates,
verification equivalence, completeness, and fork key-extraction theorems for Florian Hess's
pairing-based identity-based signature scheme (`CslibFrontier.Crypto.Protocols.HessIBS`) over a
`DecodablePairingGroupFamily`.

In the `PairingGroupFamily` conventions, `P.G₀` plays the role of the identity-hash and signature
group (`G₁` in `Params`), `P.G₁` plays the role of the master-public-key group (`G₂` in `Params`),
and `P.GT` is the target group. Every description `d : P.G₀.Desc` yields fixed parameters
`toParams P d` whose pairing is left-nondegenerate at `g₂` (`leftNondegenerate_toParams`).
The Fiat–Shamir hash oracle `H₂` binds `(id, msg, r)` via `encodeHashPoint` so that equal-index
forks automatically share the target identity, message, and pairing commitment.

## Main definitions

* `Cslib.Crypto.Protocols.HessIBS.toParams`: fixed `Params` induced by a pairing family and `d`.
* `Cslib.Crypto.Protocols.HessIBS.encodeSig`, `Cslib.Crypto.Protocols.HessIBS.decodeSig`,
  `Cslib.Crypto.Protocols.HessIBS.isValidSig`, `Cslib.Crypto.Protocols.HessIBS.encodeHashPoint`:
  canonical word codecs for Hess signatures `(u, v) ∈ G₀ × ZMod q` and hash inputs `(id, msg, r)`.
* `Cslib.Crypto.Protocols.HessIBS.hessSetupWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessExtractWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessSignCoreWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessRecoverCommitWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessExtractKeyWord`:
  word-level master setup, key extraction, signing, verification, and fork extraction.
* `Cslib.Crypto.Protocols.HessIBS.hessExtractOracleWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessSignOracleWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessVerifyOracleWord`:
  word-level random-oracle algorithms over two hash channels (`false` for `H₁`, `true` for `H₂`).

## Main results

* `Cslib.Crypto.Protocols.HessIBS.isPPTOn_hessSetupWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessExtractWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessCommitWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessSignCoreWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessRecoverCommitWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessVerifyCheckWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessExtractKeyWord`,
  `Cslib.Crypto.Protocols.HessIBS.isOraclePPTOn_hessExtractOracleWord`,
  `Cslib.Crypto.Protocols.HessIBS.isOraclePPTOn_hessSignOracleWord`,
  `Cslib.Crypto.Protocols.HessIBS.isOraclePPTOn_hessVerifyOracleWord`:
  uniform strict-PPT and polynomial-time certificates for every word-level algorithm.
* `Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord_iff_verify`,
  `Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord_hessSignCoreWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessExtractKeyWord_of_fork`:
  word-level verification equivalence, completeness, and fork key recovery.

## References

* Florian Hess, *Efficient Identity Based Signature Schemes Based on Pairings*, Selected Areas in
  Cryptography (SAC 2002), 2003.
-/

public section

namespace Cslib.Crypto.Protocols.HessIBS

open Cslib.Crypto
open Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Bridge to `Params` and compound encodings -/

/-- Fixed Hess IBS `Params` induced by a `PairingGroupFamily` `P` and description `d`, mapping
`P.G₀` to `G₁`, `P.G₁` to `G₂`, and `P.GT` to `GT`. -/
@[expose] def toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  p₁ := P.G₀.generator d
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- The pairing of `toParams P d` is left-nondegenerate at `g₂`. -/
theorem leftNondegenerate_toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ∀ x : P.G₀.Carrier d, (toParams P d).pair x (toParams P d).g₂ = 0 → x = 0 := by
  intro x hx
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨α, rfl⟩ := (P.G₀.smul_generator_bijective d).surjective x
  change P.pair d (α • P.G₀.generator d) (P.G₁.generator d) = 0 at hx
  rw [map_smul, LinearMap.smul_apply, P.pair_generator d] at hx
  rcases smul_eq_zero.mp hx with rfl | h0
  · simp
  · exact absurd h0 (P.GT.generator_ne_zero d)

/-- The base pairing value `pair p₁ g₂` in `toParams P d` is nonzero. -/
theorem pair_p₁_g₂_ne_zero (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (toParams P d).pair (toParams P d).p₁ (toParams P d).g₂ ≠ 0 := by
  change P.pair d (P.G₀.generator d) (P.G₁.generator d) ≠ 0
  rw [P.pair_generator d]
  exact P.GT.generator_ne_zero d

/-- In `toParams P d`, commitment `commit k` equals `k • P.GT.generator d`. -/
@[simp] theorem toParams_commit (P : PairingGroupFamily) (d : P.G₀.Desc)
    (k : ZMod (P.G₀.order d)) :
    (toParams P d).commit k = k • P.GT.generator d := by
  change k • P.pair d (P.G₀.generator d) (P.G₁.generator d) = k • P.GT.generator d
  rw [P.pair_generator d]

/-- Canonical framing of a pair of bitstrings. -/
abbrev encWordPair : List Bool × List Bool ↪ List Bool :=
  encProd encBits encBits

/-- Canonical framing of a triple of bitstrings. -/
abbrev encWordTriple : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits encWordPair

/-- Encoding of `(d, w)` for a group description and bitstring. -/
abbrev encDescWord (P : PairingGroupFamily) : P.G₀.Desc × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc encBits

/-- Encoding of `(d, k)` for a group description and binary natural number. -/
abbrev encDescNat (P : PairingGroupFamily) : P.G₀.Desc × ℕ ↪ List Bool :=
  encProd P.G₀.encDesc encNat

/-- Encoding of `(d, w₁, w₂)` for a group description and pair of bitstrings. -/
abbrev encDescWordPair (P : PairingGroupFamily) :
    P.G₀.Desc × List Bool × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc encWordPair

/-- Encoding of `(d, sk, k, v)` for word-level signing core inputs. -/
abbrev encDescWordNatWord (P : PairingGroupFamily) :
    P.G₀.Desc × List Bool × ℕ × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd encNat encBits))

/-- Encoding of `(d, w₁, w₂, w₃, w₄)` for four-word operations over a group description. -/
abbrev encDescFourWords (P : PairingGroupFamily) :
    P.G₀.Desc × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd encBits encWordPair))

/-- Encoding of `(d, width, msk, id)` for bounded-reply oracle extraction. -/
abbrev encHessExtractOracleInput (P : PairingGroupFamily) :
    P.G₀.Desc × ℕ × List Bool × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encUnary encWordPair)

/-- Encoding of `(n, d, width, sk, id, msg)` for bounded-reply oracle signing. -/
abbrev encHessSignOracleInput (P : PairingGroupFamily) :
    ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc (encProd encUnary encWordTriple))

/-- Encoding of `(d, width, mpk, id, msg, sig)` for bounded-reply oracle verification. -/
abbrev encHessVerifyOracleInput (P : PairingGroupFamily) :
    P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encUnary (encProd encBits encWordTriple))

/-- Total pair decoder for framing pairs of bitstrings. -/
@[expose] def hessPairDecoder : Decoder encWordPair :=
  Decoder.bits.pair Decoder.bits

/-- Total triple decoder for `(id, msg, sig)` bitstring triples. -/
@[expose] def hessTripleDecoder : Decoder encWordTriple :=
  Decoder.bits.pair hessPairDecoder

private theorem encScalar_eq_mod_bits (P : PairingGroupFamily) (d : P.G₀.Desc) (k : ℕ) :
    P.G₀.encScalar d (k : ZMod (P.G₀.order d)) = (k % P.G₀.order d).bits := by
  simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ZMod.val_natCast]

private theorem ofBits_encScalar (P : PairingGroupFamily) (d : P.G₀.Desc)
    (v : ZMod (P.G₀.order d)) :
    ofBits (P.G₀.encScalar d v) = v.val := by
  simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ofBits_bits]

private theorem ofBits_encScalar_cast (P : PairingGroupFamily) (d : P.G₀.Desc)
    (v : ZMod (P.G₀.order d)) :
    (ofBits (P.G₀.encScalar d v) : ZMod (P.G₀.order d)) = v := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [ofBits_encScalar, ZMod.natCast_zmod_val]

private theorem natCast_order_sub_mod (P : PairingGroupFamily) (d : P.G₀.Desc) (k : ℕ) :
    ((P.G₀.order d - k % P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) =
      -(k : ZMod (P.G₀.order d)) := by
  have hpos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hle : k % P.G₀.order d ≤ P.G₀.order d := le_of_lt (Nat.mod_lt k hpos)
  rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

/-! ### Canonical signature and hash-point encodings -/

/-- Canonical word encoding of a Hess IBS signature `(u, v) ∈ G₀ × ZMod q`. -/
@[expose] def encodeSig (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sig : Signature (P.G₀.Carrier d) (P.G₀.order d)) : List Bool :=
  encWordPair (P.G₀.encode d sig.u, P.G₀.encScalar d sig.v)

/-- Canonical framing of a Fiat–Shamir hash query `(id, msg, rWord)` for `H₂`. -/
@[expose] def encodeHashPoint (id msg rWord : List Bool) : List Bool :=
  encWordTriple (id, msg, rWord)

/-- `encodeHashPoint` is injective in `(id, msg, rWord)`. -/
theorem encodeHashPoint_injective :
    Function.Injective fun ((id, msg, rWord) : List Bool × List Bool × List Bool) =>
      encodeHashPoint id msg rWord :=
  encWordTriple.injective

/-- `encodeSig` is injective on `Signature (P.G₀.Carrier d) (P.G₀.order d)`. -/
theorem encodeSig_injective (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Function.Injective (encodeSig P d) := by
  intro s₁ s₂ h
  have hp := encWordPair.injective h
  exact Signature.ext (P.G₀.encode_injective d (congrArg Prod.fst hp))
    ((P.G₀.encScalar d).injective (congrArg Prod.snd hp))

/-- Canonical decoder for a word-level Hess IBS signature `(u, v)`. Rejects non-canonical outer
pair framings, non-canonical `G₀` elements, and non-canonical scalar encodings. -/
@[expose] def decodeSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) : Option (Signature (P.G₀.Carrier d) (P.G₀.order d)) :=
  let uv := hessPairDecoder.decode w
  if w == encWordPair uv then
    match P.decode₀ d uv.1 with
    | some u =>
      let v : ZMod (P.G₀.order d) := (ofBits uv.2 : ZMod (P.G₀.order d))
      if uv.2 == P.G₀.encScalar d v then some ⟨u, v⟩ else none
    | none => none
  else none

/-- Boolean polynomial-time recognizer for canonical word-level Hess IBS signatures. -/
@[expose] def isValidSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) : Bool :=
  let uv := hessPairDecoder.decode w
  (w == encWordPair uv) && P.isElem₀ (d, uv.1) &&
    (uv.2 == (ofBits uv.2 % P.G₀.order d).bits)

/-- Decoding a canonically encoded Hess signature recovers it. -/
@[simp] theorem decodeSig_encodeSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sig : Signature (P.G₀.Carrier d) (P.G₀.order d)) :
    decodeSig P d (encodeSig P.toPairingGroupFamily d sig) = some sig := by
  have hdec : hessPairDecoder.decode (encodeSig P.toPairingGroupFamily d sig) =
      (P.G₀.encode d sig.u, P.G₀.encScalar d sig.v) :=
    hessPairDecoder.decode_enc (P.G₀.encode d sig.u, P.G₀.encScalar d sig.v)
  have hv : (ofBits (P.G₀.encScalar d sig.v) : ZMod (P.G₀.order d)) = sig.v :=
    ofBits_encScalar_cast P.toPairingGroupFamily d sig.v
  unfold decodeSig
  dsimp only
  rw [hdec]
  simp only [encodeSig, beq_self_eq_true, ↓reduceIte, P.decode₀_encode, hv]

/-- `decodeSig` succeeds only on canonical encodings. -/
theorem encodeSig_eq_of_decodeSig_eq_some {P : DecodablePairingGroupFamily} {d : P.G₀.Desc}
    {w : List Bool} {sig : Signature (P.G₀.Carrier d) (P.G₀.order d)}
    (h : decodeSig P d w = some sig) :
    w = encodeSig P.toPairingGroupFamily d sig := by
  unfold decodeSig at h
  dsimp only at h
  by_cases hframe : (w == encWordPair (hessPairDecoder.decode w)) = true
  · simp only [hframe, ↓reduceIte] at h
    cases hdec : P.decode₀ d (hessPairDecoder.decode w).1 with
    | none => simp [hdec] at h
    | some u =>
      simp only [hdec] at h
      by_cases hsc :
          ((hessPairDecoder.decode w).2 ==
            P.G₀.encScalar d (ofBits (hessPairDecoder.decode w).2 : ZMod (P.G₀.order d))) = true
      · simp only [hsc, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hw := beq_iff_eq.mp hframe
        have hu := P.encode_eq_of_decode₀_eq_some hdec
        have hv := beq_iff_eq.mp hsc
        calc w = encWordPair (hessPairDecoder.decode w) := hw
          _ = encWordPair (P.G₀.encode d u,
                P.G₀.encScalar d (ofBits (hessPairDecoder.decode w).2 : ZMod (P.G₀.order d))) :=
            congrArg encWordPair (Prod.ext hu hv)
          _ = encodeSig P.toPairingGroupFamily d _ := rfl
      · simp only [hsc, ↓reduceIte, reduceCtorEq] at h
  · simp only [hframe, ↓reduceIte, reduceCtorEq] at h

/-- `isValidSig` agrees exactly with `(decodeSig P d w).isSome`. -/
theorem isValidSig_iff_decodeSig_isSome (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) :
    isValidSig P d w = (decodeSig P d w).isSome := by
  have hbits : (ofBits (hessPairDecoder.decode w).2 % P.G₀.order d).bits =
      P.G₀.encScalar d (ofBits (hessPairDecoder.decode w).2 : ZMod (P.G₀.order d)) :=
    (encScalar_eq_mod_bits P.toPairingGroupFamily d _).symm
  unfold isValidSig decodeSig
  dsimp only
  rw [hbits]
  by_cases hframe : (w == encWordPair (hessPairDecoder.decode w)) = true
  · simp only [hframe, ↓reduceIte, Bool.true_and]
    cases hdec : P.decode₀ d (hessPairDecoder.decode w).1 with
    | none =>
      simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
        DecodablePairingGroupFamily.toDecodableG₀, hdec]
    | some u =>
      simp only [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
        DecodablePairingGroupFamily.toDecodableG₀, hdec, Option.isSome_some, Bool.true_and]
      by_cases hsc :
          ((hessPairDecoder.decode w).2 ==
            P.G₀.encScalar d (ofBits (hessPairDecoder.decode w).2 : ZMod (P.G₀.order d))) = true
      · simp [hsc]
      · simp [hsc]
  · simp only [hframe, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Option.isSome_none]

/-- Canonical Hess signature validity is computable in polynomial time. -/
theorem computableInPolyTime_isValidSig (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => isValidSig P p.1 p.2)
      (encDescWord P.toPairingGroupFamily) encBool := by
  have hdec : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => hessPairDecoder.decode p.2)
      (encDescWord P.toPairingGroupFamily) encWordPair :=
    hessPairDecoder.computableInPolyTime.comp (by fun_prop)
  have hreenc : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => encWordPair (hessPairDecoder.decode p.2))
      (encDescWord P.toPairingGroupFamily) encBits :=
    ComputableInPolyTime.encoding_comp hdec
  have hdec1 : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => (hessPairDecoder.decode p.2).1)
      (encDescWord P.toPairingGroupFamily) encBits := by fun_prop
  have hdec2 : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => (hessPairDecoder.decode p.2).2)
      (encDescWord P.toPairingGroupFamily) encBits := by fun_prop
  have helem : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => P.isElem₀ (p.1, (hessPairDecoder.decode p.2).1))
      (encDescWord P.toPairingGroupFamily) encBool :=
    P.computableInPolyTime_isElem₀_app (by fun_prop) hdec1
  have hofBits : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => ofBits (hessPairDecoder.decode p.2).2)
      (encDescWord P.toPairingGroupFamily) encNat :=
    ComputableInPolyTime.bitsToNat.comp hdec2
  have hord : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.order p.1)
      (encDescWord P.toPairingGroupFamily) encNat :=
    P.G₀.computableInPolyTime_order.comp (by fun_prop)
  have hmod : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => ofBits (hessPairDecoder.decode p.2).2 % P.G₀.order p.1)
      (encDescWord P.toPairingGroupFamily) encNat :=
    ComputableInPolyTime.binary_mod' hofBits hord
  have hbits : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool =>
        (ofBits (hessPairDecoder.decode p.2).2 % P.G₀.order p.1).bits)
      (encDescWord P.toPairingGroupFamily) encBits :=
    hmod.of_enc_eq fun _ => rfl
  unfold isValidSig
  fun_prop

/-! ### Word-level Hess IBS algorithms and efficiency certificates -/

/-- Word-level master key generation `(mpkWord, mskWord)` using `P.G₁.toFamily.schnorrSigKeyGen`,
matching `P.blsNativeROMScheme`'s key generator. -/
@[expose] noncomputable def hessSetupWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (List Bool × List Bool) :=
  P.G₁.toFamily.schnorrSigKeyGen n d

/-- `hessSetupWord` is uniformly strict PPT in `(1^n, d)`. -/
theorem isPPTOn_hessSetupWord (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) encWordPair
      (fun p : ℕ × P.G₀.Desc => hessSetupWord P p.1 p.2) :=
  P.G₁.toFamily.isPPTOn_schnorrSigKeyGen

/-- `hessSetupWord` is within `1 / 2 ^ n` statistical distance of ideal uniform master key
generation `(P.G₁.encode d (s • g₁), P.G₀.encScalar d s)`. -/
theorem closeTo_hessSetupWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    CloseTo
      (ProbComp.eval (hessSetupWord P n d))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun s =>
        (P.G₁.encode d (s • P.G₁.generator d), P.G₀.encScalar d s))
      (1 / 2 ^ n : ℝ≥0) := by
  simpa only [hessSetupWord, PrimeOrderGroupFamily.schnorrIdealKeyGen,
    PrimeOrderGroupFamily.Companion.toFamily, PrimeOrderGroupFamily.encScalar] using
    (P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).symm

/-- Word-level identity key extraction: given master secret word `mskWord` and identity hash point
word `qidWord`, returns `s • qid` encoded in `G₀`. -/
@[expose] def hessExtractWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (mskWord qidWord : List Bool) : List Bool :=
  P.G₀.smul (d, ofBits mskWord, qidWord)

/-- `hessExtractWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessExtractWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool =>
        hessExtractWord P p.1 p.2.1 p.2.2)
      (encDescWordPair P) encBits := by
  unfold hessExtractWord
  have hd : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool => p.1)
      (encDescWordPair P) P.G₀.encDesc := by fun_prop
  have hof : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool => ofBits p.2.1)
      (encDescWordPair P) encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hq : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool => p.2.2)
      (encDescWordPair P) encBits := by fun_prop
  exact P.G₀.computableInPolyTime_smul.comp (hd.prod (hof.prod hq))

/-- On canonical inputs, `hessExtractWord` computes `P.G₀.encode d (s • qid)`. -/
theorem hessExtractWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (qid : P.G₀.Carrier d) :
    hessExtractWord P d (P.G₀.encScalar d s) (P.G₀.encode d qid) =
      P.G₀.encode d (s • qid) := by
  simp only [hessExtractWord, P.G₀.smul_encode, ofBits_encScalar_cast]

/-- Word-level pairing commitment `k • g_T` encoded in `GT`. -/
@[expose] def hessCommitWord (P : PairingGroupFamily) (d : P.G₀.Desc) (k : ℕ) : List Bool :=
  P.GT.smul (d, k, P.GT.encode d (P.GT.generator d))

/-- `hessCommitWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessCommitWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × ℕ => hessCommitWord P p.1 p.2)
      (encDescNat P) encBits := by
  unfold hessCommitWord
  have hd : ComputableInPolyTime (fun p : P.G₀.Desc × ℕ => p.1)
      (encDescNat P) P.G₀.encDesc := by fun_prop
  have hgen : ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ => P.GT.encode p.1 (P.GT.generator p.1))
      (encDescNat P) encBits :=
    P.GT.computableInPolyTime_generator.comp hd
  have hk : ComputableInPolyTime (fun p : P.G₀.Desc × ℕ => p.2) (encDescNat P) encNat := by
    fun_prop
  exact P.GT.computableInPolyTime_smul.comp (hd.prod (hk.prod hgen))

/-- `hessCommitWord` computes `P.GT.encode d ((toParams P d).commit k)`. -/
theorem hessCommitWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (k : ℕ) :
    hessCommitWord P d k = P.GT.encode d ((toParams P d).commit (k : ZMod (P.G₀.order d))) := by
  simp only [hessCommitWord, P.GT.smul_encode, toParams_commit]

/-- Word-level signing core: given extracted secret word `skWord`, nonce `k`, and Fiat–Shamir
challenge word `vWord`, returns `encWordPair (v • sk + k • g₀, vWord)`. -/
@[expose] def hessSignCoreWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (skWord : List Bool) (k : ℕ) (vWord : List Bool) : List Bool :=
  let vSk := P.G₀.smul (d, ofBits vWord, skWord)
  let kG₀ := P.G₀.smul (d, k, P.G₀.encode d (P.G₀.generator d))
  encWordPair (P.G₀.add (d, vSk, kG₀), vWord)

/-- `hessSignCoreWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessSignCoreWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × ℕ × List Bool =>
        hessSignCoreWord P p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encDescWordNatWord P) encBits := by
  unfold hessSignCoreWord
  have hd : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × ℕ × List Bool => p.1)
      (encDescWordNatWord P) P.G₀.encDesc := by fun_prop
  have hsk : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × ℕ × List Bool => p.2.1)
      (encDescWordNatWord P) encBits := by fun_prop
  have hk : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × ℕ × List Bool => p.2.2.1)
      (encDescWordNatWord P) encNat := by fun_prop
  have hv : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × ℕ × List Bool => p.2.2.2)
      (encDescWordNatWord P) encBits := by fun_prop
  have hof : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × ℕ × List Bool => ofBits p.2.2.2)
      (encDescWordNatWord P) encNat :=
    ComputableInPolyTime.bitsToNat.comp hv
  have hvSk : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × ℕ × List Bool => P.G₀.smul (p.1, ofBits p.2.2.2, p.2.1))
      (encDescWordNatWord P) encBits :=
    P.G₀.computableInPolyTime_smul.comp (hd.prod (hof.prod hsk))
  have hgen : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × ℕ × List Bool => P.G₀.encode p.1 (P.G₀.generator p.1))
      (encDescWordNatWord P) encBits :=
    P.G₀.computableInPolyTime_generator.comp hd
  have hkG₀ : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × ℕ × List Bool =>
        P.G₀.smul (p.1, p.2.2.1, P.G₀.encode p.1 (P.G₀.generator p.1)))
      (encDescWordNatWord P) encBits :=
    P.G₀.computableInPolyTime_smul.comp (hd.prod (hk.prod hgen))
  have hu : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × ℕ × List Bool =>
        P.G₀.add (p.1, P.G₀.smul (p.1, ofBits p.2.2.2, p.2.1),
          P.G₀.smul (p.1, p.2.2.1, P.G₀.encode p.1 (P.G₀.generator p.1))))
      (encDescWordNatWord P) encBits :=
    P.G₀.computableInPolyTime_add.comp (hd.prod (hvSk.prod hkG₀))
  exact ComputableInPolyTime.encoding_comp (hu.prod hv)

/-- On canonical inputs, `hessSignCoreWord` matches `encodeSig` of `Params.sign`. -/
theorem hessSignCoreWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : P.G₀.Carrier d) (k : ℕ) (v : ZMod (P.G₀.order d)) :
    hessSignCoreWord P d (P.G₀.encode d sk) k (P.G₀.encScalar d v) =
      encodeSig P d ⟨v • sk + (k : ZMod (P.G₀.order d)) • P.G₀.generator d, v⟩ := by
  simp only [hessSignCoreWord, encodeSig, P.G₀.smul_encode, P.G₀.add_encode, ofBits_encScalar_cast]

/-- Word-level pairing commitment recovery `e(u, g₂) - v • e(qid, mpk)` encoded in `GT`. -/
@[expose] def hessRecoverCommitWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (mpkWord qidWord uWord vWord : List Bool) : List Bool :=
  let e₁ := P.pairEncoded (d, uWord, P.G₁.encode d (P.G₁.generator d))
  let e₂ := P.pairEncoded (d, qidWord, mpkWord)
  let negV := P.G₀.order d - ofBits vWord % P.G₀.order d
  P.GT.add (d, e₁, P.GT.smul (d, negV, e₂))

/-- `hessRecoverCommitWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessRecoverCommitWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        hessRecoverCommitWord P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encDescFourWords P) encBits := by
  unfold hessRecoverCommitWord
  have hd : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => p.1)
      (encDescFourWords P) P.G₀.encDesc := by fun_prop
  have hmpk : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => p.2.1)
      (encDescFourWords P) encBits := by fun_prop
  have hqid : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => p.2.2.1)
      (encDescFourWords P) encBits := by fun_prop
  have hu : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => p.2.2.2.1)
      (encDescFourWords P) encBits := by fun_prop
  have hv : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => p.2.2.2.2)
      (encDescFourWords P) encBits := by fun_prop
  have hgen₁ : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        P.G₁.encode p.1 (P.G₁.generator p.1))
      (encDescFourWords P) encBits :=
    P.G₁.computableInPolyTime_generator.comp hd
  have he₁ : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        P.pairEncoded (p.1, p.2.2.2.1, P.G₁.encode p.1 (P.G₁.generator p.1)))
      (encDescFourWords P) encBits :=
    P.computableInPolyTime_pairEncoded.comp (hd.prod (hu.prod hgen₁))
  have he₂ : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        P.pairEncoded (p.1, p.2.2.1, p.2.1))
      (encDescFourWords P) encBits :=
    P.computableInPolyTime_pairEncoded.comp (hd.prod (hqid.prod hmpk))
  have hord : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => P.G₀.order p.1)
      (encDescFourWords P) encNat :=
    P.G₀.computableInPolyTime_order.comp hd
  have hof : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => ofBits p.2.2.2.2)
      (encDescFourWords P) encNat :=
    ComputableInPolyTime.bitsToNat.comp hv
  have hnegV : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        P.G₀.order p.1 - ofBits p.2.2.2.2 % P.G₀.order p.1)
      (encDescFourWords P) encNat :=
    ComputableInPolyTime.binary_sub' hord (ComputableInPolyTime.binary_mod' hof hord)
  have hsmul : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        P.GT.smul (p.1, P.G₀.order p.1 - ofBits p.2.2.2.2 % P.G₀.order p.1,
          P.pairEncoded (p.1, p.2.2.1, p.2.1)))
      (encDescFourWords P) encBits :=
    P.GT.computableInPolyTime_smul.comp (hd.prod (hnegV.prod he₂))
  exact P.GT.computableInPolyTime_add.comp (hd.prod (he₁.prod hsmul))

/-- On canonical inputs, `hessRecoverCommitWord` computes
`P.GT.encode d (pair u g₂ - v • pair qid mpk)`. -/
theorem hessRecoverCommitWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (mpk : P.G₁.Carrier d) (qid u : P.G₀.Carrier d) (v : ZMod (P.G₀.order d)) :
    hessRecoverCommitWord P d (P.G₁.encode d mpk) (P.G₀.encode d qid)
        (P.G₀.encode d u) (P.G₀.encScalar d v) =
      P.GT.encode d ((toParams P d).pair u (toParams P d).g₂ -
        v • (toParams P d).pair qid mpk) := by
  simp only [hessRecoverCommitWord, P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode,
    natCast_order_sub_mod, ofBits_encScalar_cast, neg_smul, ← sub_eq_add_neg, toParams]

/-- Word-level signature verification predicate given the signature word and expected `H₂`
challenge word: checks canonical pair framing, `G₀` membership of `u`, and challenge match. -/
@[expose] def hessVerifyCheckWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sigWord h₂Word : List Bool) : Bool :=
  let uv := hessPairDecoder.decode sigWord
  (sigWord == encWordPair uv) && P.isElem₀ (d, uv.1) && (uv.2 == h₂Word)

/-- `hessVerifyCheckWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessVerifyCheckWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool => hessVerifyCheckWord P p.1 p.2.1 p.2.2)
      (encDescWordPair P.toPairingGroupFamily) encBool := by
  have hdec : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool => hessPairDecoder.decode p.2.1)
      (encDescWordPair P.toPairingGroupFamily) encWordPair :=
    hessPairDecoder.computableInPolyTime.comp (by fun_prop)
  have hreenc : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool => encWordPair (hessPairDecoder.decode p.2.1))
      (encDescWordPair P.toPairingGroupFamily) encBits :=
    ComputableInPolyTime.encoding_comp hdec
  have hdec1 : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool => (hessPairDecoder.decode p.2.1).1)
      (encDescWordPair P.toPairingGroupFamily) encBits := by fun_prop
  have helem : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool =>
        P.isElem₀ (p.1, (hessPairDecoder.decode p.2.1).1))
      (encDescWordPair P.toPairingGroupFamily) encBool :=
    P.computableInPolyTime_isElem₀_app (by fun_prop) hdec1
  unfold hessVerifyCheckWord
  fun_prop

/-- Word-level fork key extraction `(v₁ - v₂)⁻¹ • (u₁ - u₂)` encoded in `G₀`. -/
@[expose] def hessExtractKeyWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₁Word v₁Word u₂Word v₂Word : List Bool) : List Bool :=
  let q := P.G₀.order d
  let dv := (ofBits v₁Word % q + (q - ofBits v₂Word % q)) % q
  let inv := BinaryGcd.modInv dv q
  let du := P.G₀.add (d, u₁Word, P.G₀.smul (d, q - 1, u₂Word))
  P.G₀.smul (d, inv, du)

/-- `hessExtractKeyWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessExtractKeyWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        hessExtractKeyWord P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encDescFourWords P) encBits := by
  unfold hessExtractKeyWord
  have hd : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => p.1)
      (encDescFourWords P) P.G₀.encDesc := by fun_prop
  have hu₁ : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => p.2.1)
      (encDescFourWords P) encBits := by fun_prop
  have hv₁w : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => p.2.2.1)
      (encDescFourWords P) encBits := by fun_prop
  have hu₂ : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => p.2.2.2.1)
      (encDescFourWords P) encBits := by fun_prop
  have hv₂w : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => p.2.2.2.2)
      (encDescFourWords P) encBits := by fun_prop
  have hq : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => P.G₀.order p.1)
      (encDescFourWords P) encNat :=
    P.G₀.computableInPolyTime_order.comp hd
  have hv₁ : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        ofBits p.2.2.1 % P.G₀.order p.1)
      (encDescFourWords P) encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.bitsToNat.comp hv₁w) hq
  have hv₂ : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        ofBits p.2.2.2.2 % P.G₀.order p.1)
      (encDescFourWords P) encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.bitsToNat.comp hv₂w) hq
  have hdv : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        (ofBits p.2.2.1 % P.G₀.order p.1 +
          (P.G₀.order p.1 - ofBits p.2.2.2.2 % P.G₀.order p.1)) % P.G₀.order p.1)
      (encDescFourWords P) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add' hv₁ (ComputableInPolyTime.binary_sub' hq hv₂)) hq
  have hinv : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        BinaryGcd.modInv
          ((ofBits p.2.2.1 % P.G₀.order p.1 +
            (P.G₀.order p.1 - ofBits p.2.2.2.2 % P.G₀.order p.1)) % P.G₀.order p.1)
          (P.G₀.order p.1))
      (encDescFourWords P) encNat :=
    ComputableInPolyTime.binary_modInv' hdv hq
  have hqm1 : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool => P.G₀.order p.1 - 1)
      (encDescFourWords P) encNat :=
    ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.const 1)
  have hnegU₂ : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        P.G₀.smul (p.1, P.G₀.order p.1 - 1, p.2.2.2.1))
      (encDescFourWords P) encBits :=
    P.G₀.computableInPolyTime_smul.comp (hd.prod (hqm1.prod hu₂))
  have hdu : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        P.G₀.add (p.1, p.2.1, P.G₀.smul (p.1, P.G₀.order p.1 - 1, p.2.2.2.1)))
      (encDescFourWords P) encBits :=
    P.G₀.computableInPolyTime_add.comp (hd.prod (hu₁.prod hnegU₂))
  exact P.G₀.computableInPolyTime_smul.comp (hd.prod (hinv.prod hdu))

private theorem modInv_zmod_eq_inv {q : ℕ} [Fact q.Prime] {dv : ℕ}
    (hdv : (dv : ZMod q) ≠ 0) :
    (BinaryGcd.modInv dv q : ZMod q) = (dv : ZMod q)⁻¹ := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hcop : Nat.Coprime dv q := by
    rw [Nat.coprime_comm]
    refine (Fact.out : q.Prime).coprime_iff_not_dvd.mpr fun hdvd => hdv ?_
    exact (ZMod.natCast_eq_zero_iff dv q).mpr hdvd
  have hmul : ((dv * BinaryGcd.modInv dv q : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (BinaryGcd.mul_modInv_modEq_one hq hcop)
  push_cast at hmul
  exact eq_inv_of_mul_eq_one_right hmul

/-- On canonical inputs with `v₁ ≠ v₂`, `hessExtractKeyWord` computes
`P.G₀.encode d (extractKey ⟨u₁, v₁⟩ ⟨u₂, v₂⟩)`. -/
theorem hessExtractKeyWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₁ u₂ : P.G₀.Carrier d) {v₁ v₂ : ZMod (P.G₀.order d)} (hv : v₁ ≠ v₂) :
    hessExtractKeyWord P d (P.G₀.encode d u₁) (P.G₀.encScalar d v₁)
        (P.G₀.encode d u₂) (P.G₀.encScalar d v₂) =
      P.G₀.encode d (extractKey ⟨u₁, v₁⟩ ⟨u₂, v₂⟩) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hqpos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hdvCast :
      (((ofBits (P.G₀.encScalar d v₁) % P.G₀.order d +
          (P.G₀.order d - ofBits (P.G₀.encScalar d v₂) % P.G₀.order d)) %
          P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) = v₁ - v₂ := by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, ofBits_encScalar_cast,
      natCast_order_sub_mod, ofBits_encScalar_cast, ← sub_eq_add_neg]
  have hdvNe :
      (((ofBits (P.G₀.encScalar d v₁) % P.G₀.order d +
          (P.G₀.order d - ofBits (P.G₀.encScalar d v₂) % P.G₀.order d)) %
          P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) ≠ 0 := by
    rw [hdvCast]
    exact sub_ne_zero.mpr hv
  have hinv := modInv_zmod_eq_inv hdvNe
  rw [hdvCast] at hinv
  have hqm1 : ((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d)) = -1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hqpos), ZMod.natCast_self, Nat.cast_one, zero_sub]
  simp only [hessExtractKeyWord, P.G₀.smul_encode, P.G₀.add_encode, hinv, hqm1, neg_smul,
    one_smul, ← sub_eq_add_neg, extractKey]

/-! ### Oracle-PPT word-level extraction, signing, and verification -/

/-- Oracle-PPT word-level key extraction querying `H₁` on channel `false` and reading at most
`width` reply bits. -/
@[expose] def hessExtractOracleWord (P : PairingGroupFamily) (d : P.G₀.Desc) (width : ℕ)
    (mskWord id : List Bool) : WordOracleComp Bool (List Bool) := do
  let qidWord ← List.take width <$> ProbOracleComp.query (false, id)
  return hessExtractWord P d mskWord qidWord

/-- Oracle-PPT word-level signing querying `H₂` on channel `true` and reading at most `width`
reply bits. -/
@[expose] noncomputable def hessSignOracleWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (width : ℕ) (skWord id msg : List Bool) : WordOracleComp Bool (List Bool) := do
  let k ← ProbOracleComp.sample (P.G₀.sampleExp n d)
  let rWord := hessCommitWord P d k
  let vWord ← List.take width <$> ProbOracleComp.query (true, encodeHashPoint id msg rWord)
  return hessSignCoreWord P d skWord k vWord

/-- Oracle-PPT word-level verification querying `H₁` on channel `false` and `H₂` on `true`,
reading at most `width` reply bits from each query. -/
@[expose] def hessVerifyOracleWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (width : ℕ)
    (mpkWord id msg sigWord : List Bool) : WordOracleComp Bool Bool := do
  let uv := hessPairDecoder.decode sigWord
  let qidWord ← List.take width <$> ProbOracleComp.query (false, id)
  let rWord := hessRecoverCommitWord P.toPairingGroupFamily d mpkWord qidWord uv.1 uv.2
  let h₂Word ← List.take width <$> ProbOracleComp.query (true, encodeHashPoint id msg rWord)
  return hessVerifyCheckWord P d sigWord h₂Word

/-- `hessExtractOracleWord` is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_hessExtractOracleWord (P : PairingGroupFamily) :
    IsOraclePPTOn (encHessExtractOracleInput P) encBits
      (fun p : P.G₀.Desc × ℕ × List Bool × List Bool =>
        hessExtractOracleWord P p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let E := encHessExtractOracleInput P
  have hq : IsOraclePPTOn E encBits
      (fun p : P.G₀.Desc × ℕ × List Bool × List Bool =>
        List.take p.2.1 <$> ProbOracleComp.query (false, p.2.2.2)) :=
    IsOraclePPTOn.query_take false
      (by dsimp only [E, encHessExtractOracleInput, encWordPair]; fun_prop)
      (by dsimp only [E, encHessExtractOracleInput]; fun_prop)
  have hprep : ComputableInPolyTime
      (fun x : (P.G₀.Desc × ℕ × List Bool × List Bool) × List Bool => (x.1.1, x.1.2.2.1, x.2))
      (encProd E encBits) (encDescWordPair P) := by
    dsimp only [E, encHessExtractOracleInput, encDescWordPair, encWordPair]; fun_prop
  have hpost : ComputableInPolyTime
      (fun x : (P.G₀.Desc × ℕ × List Bool × List Bool) × List Bool =>
        hessExtractWord P x.1.1 x.1.2.2.1 x.2)
      (encProd E encBits) encBits :=
    (computableInPolyTime_hessExtractWord P).comp hprep
  exact hq.map_with hpost

/-- `hessSignOracleWord` is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_hessSignOracleWord (P : PairingGroupFamily) :
    IsOraclePPTOn (encHessSignOracleInput P) encBits
      (fun p : ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool =>
        hessSignOracleWord P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let E := encHessSignOracleInput P
  have hn : ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool => p.1) E encUnary := by
    dsimp only [E, encHessSignOracleInput]; fun_prop
  have hd : ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool => p.2.1) E P.G₀.encDesc := by
    dsimp only [E, encHessSignOracleInput]; fun_prop
  have hsample : IsOraclePPTOn E encNat
      (fun p : ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool =>
        (ProbOracleComp.sample (P.G₀.sampleExp p.1 p.2.1) : WordOracleComp Bool ℕ)) :=
    (P.G₀.isPPTOn_sampleExp hn hd).isOraclePPTOn (Operation := Bool)
  have hpt : ComputableInPolyTime
      (fun x : (ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool) × ℕ =>
        encodeHashPoint x.1.2.2.2.2.1 x.1.2.2.2.2.2 (hessCommitWord P x.1.2.1 x.2))
      (encProd E encNat) encBits := by
    have hcommPrep : ComputableInPolyTime
        (fun x : (ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool) × ℕ => (x.1.2.1, x.2))
        (encProd E encNat) (encDescNat P) := by
      dsimp only [E, encHessSignOracleInput, encDescNat]; fun_prop
    have hcomm : ComputableInPolyTime
        (fun x : (ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool) × ℕ =>
          hessCommitWord P x.1.2.1 x.2)
        (encProd E encNat) encBits :=
      (computableInPolyTime_hessCommitWord P).comp hcommPrep
    have hid : ComputableInPolyTime
        (fun x : (ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool) × ℕ =>
          x.1.2.2.2.2.1) (encProd E encNat) encBits := by
      dsimp only [E, encHessSignOracleInput, encWordTriple, encWordPair]; fun_prop
    have hmsg : ComputableInPolyTime
        (fun x : (ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool) × ℕ =>
          x.1.2.2.2.2.2) (encProd E encNat) encBits := by
      dsimp only [E, encHessSignOracleInput, encWordTriple, encWordPair]; fun_prop
    exact ComputableInPolyTime.encoding_comp (hid.prod (hmsg.prod hcomm))
  have hq : IsOraclePPTOn (encProd E encNat) encBits
      (fun x : (ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool) × ℕ =>
        List.take x.1.2.2.1 <$>
          ProbOracleComp.query (true,
            encodeHashPoint x.1.2.2.2.2.1 x.1.2.2.2.2.2 (hessCommitWord P x.1.2.1 x.2))) :=
    IsOraclePPTOn.query_take true hpt
      (by dsimp only [E, encHessSignOracleInput]; fun_prop)
  have hpostPrep : ComputableInPolyTime
      (fun y : ((ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool) × ℕ) × List Bool =>
        (y.1.1.2.1, y.1.1.2.2.2.1, y.1.2, y.2))
      (encProd (encProd E encNat) encBits) (encDescWordNatWord P) := by
    dsimp only [E, encHessSignOracleInput, encDescWordNatWord, encWordTriple, encWordPair]
    fun_prop
  have hpost : ComputableInPolyTime
      (fun y : ((ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool) × ℕ) × List Bool =>
        hessSignCoreWord P y.1.1.2.1 y.1.1.2.2.2.1 y.1.2 y.2)
      (encProd (encProd E encNat) encBits) encBits :=
    (computableInPolyTime_hessSignCoreWord P).comp hpostPrep
  exact hsample.bind_with (hq.map_with hpost)

private theorem computableInPolyTime_hessVerifyHashPoint (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun x : (P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool =>
        encodeHashPoint x.1.2.2.2.1 x.1.2.2.2.2.1
          (hessRecoverCommitWord P.toPairingGroupFamily x.1.1 x.1.2.2.1 x.2
            (hessPairDecoder.decode x.1.2.2.2.2.2).1
            (hessPairDecoder.decode x.1.2.2.2.2.2).2))
      (encProd (encHessVerifyOracleInput P.toPairingGroupFamily) encBits) encBits := by
  let E := encHessVerifyOracleInput P.toPairingGroupFamily
  have hdec : ComputableInPolyTime
      (fun x : (P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool =>
        hessPairDecoder.decode x.1.2.2.2.2.2)
      (encProd E encBits) encWordPair :=
    hessPairDecoder.computableInPolyTime.comp
      (by dsimp only [E, encHessVerifyOracleInput, encWordTriple, encWordPair]; fun_prop)
  have hd : ComputableInPolyTime
      (fun x : (P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool =>
        x.1.1) (encProd E encBits) P.G₀.encDesc := by
    dsimp only [E, encHessVerifyOracleInput]; fun_prop
  have hmpk : ComputableInPolyTime
      (fun x : (P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool =>
        x.1.2.2.1) (encProd E encBits) encBits := by
    dsimp only [E, encHessVerifyOracleInput]; fun_prop
  have hqid : ComputableInPolyTime
      (fun x : (P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool =>
        x.2) (encProd E encBits) encBits := by fun_prop
  have hrec := (computableInPolyTime_hessRecoverCommitWord P.toPairingGroupFamily).comp
    (hd.prod (hmpk.prod (hqid.prod hdec)))
  have hid : ComputableInPolyTime
      (fun x : (P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool =>
        x.1.2.2.2.1) (encProd E encBits) encBits := by
    dsimp only [E, encHessVerifyOracleInput, encWordTriple, encWordPair]; fun_prop
  have hmsg : ComputableInPolyTime
      (fun x : (P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool =>
        x.1.2.2.2.2.1) (encProd E encBits) encBits := by
    dsimp only [E, encHessVerifyOracleInput, encWordTriple, encWordPair]; fun_prop
  exact ComputableInPolyTime.encoding_comp (hid.prod (hmsg.prod hrec))

/-- `hessVerifyOracleWord` is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_hessVerifyOracleWord (P : DecodablePairingGroupFamily) :
    IsOraclePPTOn (encHessVerifyOracleInput P.toPairingGroupFamily) encBool
      (fun p : P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool =>
        hessVerifyOracleWord P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let E := encHessVerifyOracleInput P.toPairingGroupFamily
  have hq₁ : IsOraclePPTOn E encBits
      (fun p : P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool =>
        List.take p.2.1 <$> ProbOracleComp.query (false, p.2.2.2.1)) :=
    IsOraclePPTOn.query_take false
      (by dsimp only [E, encHessVerifyOracleInput, encWordTriple, encWordPair]; fun_prop)
      (by dsimp only [E, encHessVerifyOracleInput]; fun_prop)
  have hq₂ : IsOraclePPTOn (encProd E encBits) encBits
      (fun x : (P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool =>
        List.take x.1.2.1 <$>
          ProbOracleComp.query (true,
            encodeHashPoint x.1.2.2.2.1 x.1.2.2.2.2.1
              (hessRecoverCommitWord P.toPairingGroupFamily x.1.1 x.1.2.2.1 x.2
                (hessPairDecoder.decode x.1.2.2.2.2.2).1
                (hessPairDecoder.decode x.1.2.2.2.2.2).2))) :=
    IsOraclePPTOn.query_take true (computableInPolyTime_hessVerifyHashPoint P)
      (by dsimp only [E, encHessVerifyOracleInput]; fun_prop)
  have hpostPrep : ComputableInPolyTime
      (fun y : ((P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool) ×
          List Bool => (y.1.1.1, y.1.1.2.2.2.2.2, y.2))
      (encProd (encProd E encBits) encBits) (encDescWordPair P.toPairingGroupFamily) := by
    dsimp only [E, encHessVerifyOracleInput, encDescWordPair, encWordTriple, encWordPair]
    fun_prop
  have hpost : ComputableInPolyTime
      (fun y : ((P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool) ×
          List Bool =>
        hessVerifyCheckWord P y.1.1.1 y.1.1.2.2.2.2.2 y.2)
      (encProd (encProd E encBits) encBits) encBool :=
    (computableInPolyTime_hessVerifyCheckWord P).comp hpostPrep
  exact hq₁.bind_with (hq₂.map_with hpost)

/-! ### Word-level verification equivalence, completeness, and fork extraction -/

/-- Word-level verification against a hash function `H : (List Bool × List Bool) → GT → ZMod q`
is equivalent to decoding a canonical signature that satisfies `(toParams P d).Verify H`. -/
theorem hessVerifyCheckWord_iff_verify (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (H : (List Bool × List Bool) → P.GT.Carrier d → ZMod (P.G₀.order d))
    (mpk : P.G₁.Carrier d) (qid : P.G₀.Carrier d) (id msg sigWord : List Bool) :
    (let uv := hessPairDecoder.decode sigWord
     let rWord := hessRecoverCommitWord P.toPairingGroupFamily d
       (P.G₁.encode d mpk) (P.G₀.encode d qid) uv.1 uv.2
     ∃ r : P.GT.Carrier d, rWord = P.GT.encode d r ∧
       hessVerifyCheckWord P d sigWord (P.G₀.encScalar d (H (id, msg) r)) = true) ↔
    ∃ sig : Signature (P.G₀.Carrier d) (P.G₀.order d),
      sigWord = encodeSig P.toPairingGroupFamily d sig ∧
      (toParams P.toPairingGroupFamily d).Verify H mpk qid (id, msg) sig := by
  constructor
  · rintro ⟨r, hr, hchk⟩
    unfold hessVerifyCheckWord at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨hframe, helem⟩, hvEq⟩ := hchk
    have hdecSome : (P.decode₀ d (hessPairDecoder.decode sigWord).1).isSome = true := helem
    obtain ⟨u, huDec⟩ := Option.isSome_iff_exists.mp hdecSome
    have huEnc : (hessPairDecoder.decode sigWord).1 = P.G₀.encode d u :=
      P.encode_eq_of_decode₀_eq_some huDec
    set v := H (id, msg) r
    have hsigEq : sigWord = encodeSig P.toPairingGroupFamily d ⟨u, v⟩ := by
      simpa [encodeSig, huEnc, hvEq] using hframe
    refine ⟨⟨u, v⟩, hsigEq, ?_⟩
    rw [huEnc, hvEq, hessRecoverCommitWord_encode] at hr
    have hrEq : (toParams P.toPairingGroupFamily d).pair u
        (toParams P.toPairingGroupFamily d).g₂ -
        v • (toParams P.toPairingGroupFamily d).pair qid mpk = r :=
      P.GT.encode_injective d hr
    simp [Params.Verify, hrEq, v]
  · rintro ⟨sig, rfl, hver⟩
    have hdec : hessPairDecoder.decode (encodeSig P.toPairingGroupFamily d sig) =
        (P.G₀.encode d sig.u, P.G₀.encScalar d sig.v) :=
      hessPairDecoder.decode_enc (P.G₀.encode d sig.u, P.G₀.encScalar d sig.v)
    refine ⟨(toParams P.toPairingGroupFamily d).pair sig.u
        (toParams P.toPairingGroupFamily d).g₂ -
        sig.v • (toParams P.toPairingGroupFamily d).pair qid mpk, ?_, ?_⟩
    · simp only [hdec, hessRecoverCommitWord_encode]
    · have hv : sig.v = H (id, msg) ((toParams P.toPairingGroupFamily d).pair sig.u
          (toParams P.toPairingGroupFamily d).g₂ -
          sig.v • (toParams P.toPairingGroupFamily d).pair qid mpk) := hver
      unfold hessVerifyCheckWord
      dsimp only
      rw [hdec]
      have helem : P.isElem₀ (d, P.G₀.encode d sig.u) = true := by
        change (P.decode₀ d (P.G₀.encode d sig.u)).isSome = true
        rw [P.decode₀_encode]; rfl
      have hbeq : (P.G₀.encScalar d sig.v ==
          P.G₀.encScalar d (H (id, msg) ((toParams P.toPairingGroupFamily d).pair sig.u
            (toParams P.toPairingGroupFamily d).g₂ -
            sig.v • (toParams P.toPairingGroupFamily d).pair qid mpk))) = true :=
        beq_iff_eq.mpr (congrArg (P.G₀.encScalar d) hv)
      rw [helem, hbeq]
      simp only [encodeSig, beq_self_eq_true, Bool.and_self]

/-- **Word-level completeness**: for every master secret `s`, identity hash `qid`, message
`(id, msg)`, and nonce `k`, `hessSignCoreWord` produces a signature accepted by
`hessVerifyCheckWord` with recovered commitment `hessCommitWord P d k`. -/
theorem hessVerifyCheckWord_hessSignCoreWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (H : (List Bool × List Bool) → P.GT.Carrier d → ZMod (P.G₀.order d))
    (s : ZMod (P.G₀.order d)) (qid : P.G₀.Carrier d) (id msg : List Bool) (k : ℕ) :
    let skWord := hessExtractWord P.toPairingGroupFamily d (P.G₀.encScalar d s) (P.G₀.encode d qid)
    let r := (toParams P.toPairingGroupFamily d).commit (k : ZMod (P.G₀.order d))
    let sigWord := hessSignCoreWord P.toPairingGroupFamily d skWord k
      (P.G₀.encScalar d (H (id, msg) r))
    let uv := hessPairDecoder.decode sigWord
    hessRecoverCommitWord P.toPairingGroupFamily d
        (P.G₁.encode d ((toParams P.toPairingGroupFamily d).mpk s))
        (P.G₀.encode d qid) uv.1 uv.2 =
      hessCommitWord P.toPairingGroupFamily d k ∧
    hessVerifyCheckWord P d sigWord (P.G₀.encScalar d (H (id, msg) r)) = true := by
  intro skWord r sigWord uv
  have hsk : skWord = P.G₀.encode d (s • qid) :=
    hessExtractWord_encode P.toPairingGroupFamily d s qid
  set sig := (toParams P.toPairingGroupFamily d).sign H (s • qid) (id, msg)
    (k : ZMod (P.G₀.order d))
  have hsigEq : sigWord = encodeSig P.toPairingGroupFamily d sig := by
    have hcore := hessSignCoreWord_encode P.toPairingGroupFamily d (s • qid) k (H (id, msg) r)
    simpa only [sigWord, hsk, sig, Params.sign, r, toParams] using hcore
  have hdec : uv = (P.G₀.encode d sig.u, P.G₀.encScalar d sig.v) := by
    rw [show uv = hessPairDecoder.decode sigWord from rfl, hsigEq]
    exact hessPairDecoder.decode_enc (P.G₀.encode d sig.u, P.G₀.encScalar d sig.v)
  have hcomm :
      (toParams P.toPairingGroupFamily d).pair sig.u (toParams P.toPairingGroupFamily d).g₂ -
        sig.v • (toParams P.toPairingGroupFamily d).pair qid
          ((toParams P.toPairingGroupFamily d).mpk s) = r := by
    dsimp only [sig, Params.sign, Params.mpk, r, Params.commit]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_smul,
      add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [hdec, hessRecoverCommitWord_encode, hcomm, hessCommitWord_eq]
  · unfold hessVerifyCheckWord
    dsimp only
    rw [show hessPairDecoder.decode sigWord = uv from rfl, hdec, hsigEq]
    have helem : P.isElem₀ (d, P.G₀.encode d sig.u) = true := by
      change (P.decode₀ d (P.G₀.encode d sig.u)).isSome = true
      rw [P.decode₀_encode]; rfl
    have hv : sig.v = H (id, msg) r := rfl
    simp only [encodeSig, helem, hv, beq_self_eq_true, Bool.and_self]

/-- **Word-level fork key extraction**: given two valid word-level signatures recovering the same
commitment word under `mpk = s • g₁` and `qid` with distinct challenge scalars `v₁ ≠ v₂`,
`hessExtractKeyWord` recovers `P.G₀.encode d (s • qid)`. -/
theorem hessExtractKeyWord_of_fork (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (qid : P.G₀.Carrier d)
    {sig₁Word sig₂Word : List Bool} {v₁ v₂ : ZMod (P.G₀.order d)}
    (h₁ : hessVerifyCheckWord P d sig₁Word (P.G₀.encScalar d v₁) = true)
    (h₂ : hessVerifyCheckWord P d sig₂Word (P.G₀.encScalar d v₂) = true)
    (hcomm :
      hessRecoverCommitWord P.toPairingGroupFamily d
          (P.G₁.encode d ((toParams P.toPairingGroupFamily d).mpk s)) (P.G₀.encode d qid)
          (hessPairDecoder.decode sig₁Word).1 (hessPairDecoder.decode sig₁Word).2 =
      hessRecoverCommitWord P.toPairingGroupFamily d
          (P.G₁.encode d ((toParams P.toPairingGroupFamily d).mpk s)) (P.G₀.encode d qid)
          (hessPairDecoder.decode sig₂Word).1 (hessPairDecoder.decode sig₂Word).2)
    (hv : v₁ ≠ v₂) :
    hessExtractKeyWord P.toPairingGroupFamily d
        (hessPairDecoder.decode sig₁Word).1 (hessPairDecoder.decode sig₁Word).2
        (hessPairDecoder.decode sig₂Word).1 (hessPairDecoder.decode sig₂Word).2 =
      P.G₀.encode d (s • qid) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold hessVerifyCheckWord at h₁ h₂
  dsimp only at h₁ h₂
  simp only [Bool.and_eq_true, beq_iff_eq] at h₁ h₂
  have hdec₁ : (P.decode₀ d (hessPairDecoder.decode sig₁Word).1).isSome = true := h₁.1.2
  have hdec₂ : (P.decode₀ d (hessPairDecoder.decode sig₂Word).1).isSome = true := h₂.1.2
  obtain ⟨u₁, hu₁⟩ := Option.isSome_iff_exists.mp hdec₁
  obtain ⟨u₂, hu₂⟩ := Option.isSome_iff_exists.mp hdec₂
  have hu₁E := P.encode_eq_of_decode₀_eq_some hu₁
  have hu₂E := P.encode_eq_of_decode₀_eq_some hu₂
  rw [hu₁E, h₁.2, hu₂E, h₂.2] at hcomm ⊢
  rw [hessRecoverCommitWord_encode, hessRecoverCommitWord_encode] at hcomm
  have hcommGT := P.GT.encode_injective d hcomm
  rw [hessExtractKeyWord_encode P.toPairingGroupFamily d u₁ u₂ hv,
    (toParams P.toPairingGroupFamily d).extractKey_of_fork
      (leftNondegenerate_toParams P.toPairingGroupFamily d) s qid ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hcommGT hv]

end Cslib.Crypto.Protocols.HessIBS
