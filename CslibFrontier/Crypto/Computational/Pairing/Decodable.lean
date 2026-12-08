/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.Pairing

/-!
# Pairing group families with canonical polynomial-time decoders

This module defines decodable extensions of `Cslib.Crypto.PairingGroupFamily`:

## Main definitions

* `Cslib.Crypto.DecodablePairingGroupFamily`: a `PairingGroupFamily` whose first source group
  `G₀` admits a canonical polynomial-time recognizable decoder (`DecodablePrimeOrderGroupFamily`),
  used for native word-level BLS signature verification.
* `Cslib.Crypto.BiDecodablePairingGroupFamily`: a `DecodablePairingGroupFamily` whose second
  source group `G₁` also admits a canonical polynomial-time recognizable decoder, used when
  verifiers and aggregators must validate arbitrary encoded public keys in `G₁` (e.g., aggregate
  signatures).
* `Cslib.Crypto.FullDecodablePairingGroupFamily`: a `BiDecodablePairingGroupFamily` whose target
  group `GT` also admits a canonical polynomial-time recognizable decoder, used when word-level
  schemes accept `GT` plaintexts and validate `G₀`, `G₁`, and `GT` components.
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM

/-- A pairing group family whose first source group `G₀` admits a canonical polynomial-time
recognizable decoder (`DecodablePrimeOrderGroupFamily`), so arbitrary signature bit strings can be
tested and decoded in polynomial time without external validity stand-ins. -/
structure DecodablePairingGroupFamily extends PairingGroupFamily where
  /-- Decode a bit string as an element of `G₀.Carrier d`, returning `none` if the word is not
  the canonical encoding of any element. -/
  decode₀ : ∀ d : G₀.Desc, List Bool → Option (G₀.Carrier d)
  /-- Decoding the encoding of any element recovers it. -/
  decode₀_encode : ∀ (d : G₀.Desc) (x : G₀.Carrier d), decode₀ d (G₀.encode d x) = some x
  /-- `decode₀` rejects non-canonical encodings. -/
  encode_eq_of_decode₀_eq_some :
    ∀ {d : G₀.Desc} {w : List Bool} {x : G₀.Carrier d}, decode₀ d w = some x → w = G₀.encode d x
  /-- Testing membership in `Set.range (G₀.encode d)` is computable in polynomial time. -/
  computableInPolyTime_isElem₀ :
    ComputableInPolyTime (fun p : G₀.Desc × List Bool => (decode₀ p.1 p.2).isSome)
      (encProd G₀.encDesc encBits) encBool

namespace DecodablePairingGroupFamily

variable (P : DecodablePairingGroupFamily)

/-- View the first source group of `P` as a `DecodablePrimeOrderGroupFamily`. -/
@[expose] def toDecodableG₀ : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := P.G₀
  decode := P.decode₀
  decode_encode := P.decode₀_encode
  encode_eq_of_decode_eq_some := P.encode_eq_of_decode₀_eq_some
  computableInPolyTime_isElem := P.computableInPolyTime_isElem₀

/-- Boolean group-element membership test on `G₀`: `true` iff `P.decode₀ d w` succeeds. -/
@[expose] def isElem₀ (p : P.G₀.Desc × List Bool) : Bool :=
  P.toDecodableG₀.isElem p

@[fun_prop] theorem computableInPolyTime_isElem₀_app {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {w : α → List Bool} (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => P.isElem₀ (d a, w a)) enc encBool :=
  DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app hd hw

@[simp] theorem isElem₀_encode (d : P.G₀.Desc) (x : P.G₀.Carrier d) :
    P.isElem₀ (d, P.G₀.encode d x) = true := by
  simp [isElem₀, DecodablePrimeOrderGroupFamily.isElem, toDecodableG₀, P.decode₀_encode]

/-- Build a `DecodablePairingGroupFamily` from a `DecodablePrimeOrderGroupFamily` for `G₀` and
the remaining pairing components. -/
abbrev ofDecodable (F₀ : DecodablePrimeOrderGroupFamily)
    (G₁ GT : F₀.toPrimeOrderGroupFamily.Companion)
    (pair : ∀ d,
      F₀.Carrier d →ₗ[ZMod (F₀.order d)] G₁.Carrier d →ₗ[ZMod (F₀.order d)] GT.Carrier d)
    (pair_generator : ∀ d, pair d (F₀.generator d) (G₁.generator d) = GT.generator d)
    (pairEncoded : F₀.Desc × List Bool × List Bool → List Bool)
    (pairEncoded_encode : ∀ d u v,
      pairEncoded (d, F₀.encode d u, G₁.encode d v) = GT.encode d (pair d u v))
    (computableInPolyTime_pairEncoded :
      ComputableInPolyTime pairEncoded (encDescBitsPair F₀.encDesc) encBits) :
    DecodablePairingGroupFamily where
  G₀ := F₀.toPrimeOrderGroupFamily
  G₁ := G₁
  GT := GT
  pair := pair
  pair_generator := pair_generator
  pairEncoded := pairEncoded
  pairEncoded_encode := pairEncoded_encode
  computableInPolyTime_pairEncoded := computableInPolyTime_pairEncoded
  decode₀ := F₀.decode
  decode₀_encode := F₀.decode_encode
  encode_eq_of_decode₀_eq_some := F₀.encode_eq_of_decode_eq_some
  computableInPolyTime_isElem₀ := F₀.computableInPolyTime_isElem

end DecodablePairingGroupFamily

/-- A `DecodablePairingGroupFamily` whose second source group `G₁` also admits a canonical
polynomial-time recognizable decoder and membership test. -/
structure BiDecodablePairingGroupFamily extends DecodablePairingGroupFamily where
  /-- Decode a bit string as an element of `G₁.Carrier d`. -/
  decode₁ : ∀ d : G₀.Desc, List Bool → Option (G₁.Carrier d)
  /-- Decoding the encoding of any element of `G₁.Carrier d` recovers that element. -/
  decode₁_encode : ∀ (d : G₀.Desc) (x : G₁.Carrier d), decode₁ d (G₁.encode d x) = some x
  /-- `decode₁` rejects non-canonical encodings. -/
  encode₁_eq_of_decode₁_eq_some :
    ∀ {d : G₀.Desc} {w : List Bool} {x : G₁.Carrier d}, decode₁ d w = some x → w = G₁.encode d x
  /-- Testing membership in `Set.range (G₁.encode d)` is computable in polynomial time. -/
  computableInPolyTime_isElem₁ :
    ComputableInPolyTime (fun p : G₀.Desc × List Bool => (decode₁ p.1 p.2).isSome)
      (encProd G₀.encDesc encBits) encBool

namespace BiDecodablePairingGroupFamily

variable (P : BiDecodablePairingGroupFamily)

/-- View the second source group of `P` as a `DecodablePrimeOrderGroupFamily`. -/
@[expose] def G₁Dec : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := P.G₁.toFamily
  decode := P.decode₁
  decode_encode := P.decode₁_encode
  encode_eq_of_decode_eq_some := P.encode₁_eq_of_decode₁_eq_some
  computableInPolyTime_isElem := P.computableInPolyTime_isElem₁

/-- Boolean group-element membership test on `G₁`: `true` iff `P.decode₁ d w` succeeds. -/
@[expose] def isElem₁ (p : P.G₀.Desc × List Bool) : Bool :=
  P.G₁Dec.isElem p

@[fun_prop] theorem computableInPolyTime_isElem₁_app {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {w : α → List Bool} (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => P.isElem₁ (d a, w a)) enc encBool :=
  DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app hd hw

@[simp] theorem isElem₁_encode (d : P.G₀.Desc) (x : P.G₁.Carrier d) :
    P.isElem₁ (d, P.G₁.encode d x) = true := by
  simp [isElem₁, DecodablePrimeOrderGroupFamily.isElem, G₁Dec, P.decode₁_encode]

/-- Extend a `DecodablePairingGroupFamily` to a `BiDecodablePairingGroupFamily` by supplying a
canonical polynomial-time recognizable decoder for `G₁`. -/
abbrev ofDecodable (P : DecodablePairingGroupFamily)
    (decode₁ : ∀ d : P.G₀.Desc, List Bool → Option (P.G₁.Carrier d))
    (decode₁_encode : ∀ (d : P.G₀.Desc) (x : P.G₁.Carrier d),
      decode₁ d (P.G₁.encode d x) = some x)
    (encode₁_eq_of_decode₁_eq_some :
      ∀ {d : P.G₀.Desc} {w : List Bool} {x : P.G₁.Carrier d},
        decode₁ d w = some x → w = P.G₁.encode d x)
    (computableInPolyTime_isElem₁ :
      ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => (decode₁ p.1 p.2).isSome)
        (encProd P.G₀.encDesc encBits) encBool) :
    BiDecodablePairingGroupFamily where
  toDecodablePairingGroupFamily := P
  decode₁ := decode₁
  decode₁_encode := decode₁_encode
  encode₁_eq_of_decode₁_eq_some := encode₁_eq_of_decode₁_eq_some
  computableInPolyTime_isElem₁ := computableInPolyTime_isElem₁

end BiDecodablePairingGroupFamily

/-- A `BiDecodablePairingGroupFamily` whose target group `GT` also admits a canonical
polynomial-time recognizable decoder and membership test, allowing word-level schemes to accept
`GT` plaintexts and validate `G₀`, `G₁`, and `GT` components. -/
structure FullDecodablePairingGroupFamily extends BiDecodablePairingGroupFamily where
  /-- Decode a bit string as an element of `GT.Carrier d`. -/
  decodeT : ∀ d : G₀.Desc, List Bool → Option (GT.Carrier d)
  /-- Decoding the encoding of any element in `GT` recovers it. -/
  decodeT_encode : ∀ (d : G₀.Desc) (x : GT.Carrier d), decodeT d (GT.encode d x) = some x
  /-- `decodeT` rejects non-canonical encodings. -/
  encodeT_eq_of_decodeT_eq_some :
    ∀ {d : G₀.Desc} {w : List Bool} {x : GT.Carrier d}, decodeT d w = some x → w = GT.encode d x
  /-- Testing membership in `Set.range (GT.encode d)` is computable in polynomial time. -/
  computableInPolyTime_isElemT :
    ComputableInPolyTime (fun p : G₀.Desc × List Bool => (decodeT p.1 p.2).isSome)
      (encProd G₀.encDesc encBits) encBool

namespace FullDecodablePairingGroupFamily

variable (P : FullDecodablePairingGroupFamily)

/-- View the target group of `P` as a `DecodablePrimeOrderGroupFamily`. -/
@[expose] def GTDec : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := P.GT.toFamily
  decode := P.decodeT
  decode_encode := P.decodeT_encode
  encode_eq_of_decode_eq_some := P.encodeT_eq_of_decodeT_eq_some
  computableInPolyTime_isElem := P.computableInPolyTime_isElemT

/-- Boolean group-element membership test on `GT`: `true` iff `P.decodeT d w` succeeds. -/
@[expose] def isElemT (p : P.G₀.Desc × List Bool) : Bool :=
  P.GTDec.isElem p

@[fun_prop] theorem computableInPolyTime_isElemT_app {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {w : α → List Bool} (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => P.isElemT (d a, w a)) enc encBool :=
  DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app hd hw

@[simp] theorem isElemT_encode (d : P.G₀.Desc) (x : P.GT.Carrier d) :
    P.isElemT (d, P.GT.encode d x) = true := by
  simp [isElemT, GTDec, DecodablePrimeOrderGroupFamily.isElem, P.decodeT_encode]

/-- Recover the encoded element `x : P.GT.Carrier d` whenever `P.isElemT (d, w) = true`. -/
theorem exists_encode_of_isElemT {d : P.G₀.Desc} {w : List Bool}
    (h : P.isElemT (d, w) = true) : ∃ x : P.GT.Carrier d, w = P.GT.encode d x :=
  (P.GTDec.exists_decode_eq_some_of_isElem h).imp fun _ hx => hx.2.symm

end FullDecodablePairingGroupFamily

end Cslib.Crypto
