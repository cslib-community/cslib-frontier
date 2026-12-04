/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.Pairing.BLS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Tactic.PPT

/-!
# Boneh–Boyen (`BB1`) Selective-ID Identity-Based Encryption

This module formalizes the first Boneh–Boyen selective-ID IBE scheme (`BB1`, Section 4 of
Boneh–Boyen, EUROCRYPT 2004; see also [BonehShoup2023], Section 15.6.3) at both the typed
algebraic level and the canonical word level over a pairing group family.

Because `Cslib.Crypto.PairingGroupFamily` supports general (possibly asymmetric) pairings
`e : G₀ × G₁ → GT` of prime order `q = G₀.order d`:

* Public parameters include `(g₁₀, g₁₁, h₀, h₁, e₁₂)` where `g₁₀ = α • g₀`, `g₁₁ = α • g₁`,
  `h₀ = δ • g₀`, `h₁ = δ • g₁`, and `e₁₂ = e(β • g₀, g₁₁) = (α * β) • gT`.
* The master secret key holds `((α * β) • g₀, g₁₀, h₀)`.
* Key extraction for `id : ZMod q` draws `r ← ZMod q` and outputs
  `(d₀, d₁) = (msk₀ + r • (id • g₁₀ + h₀), r • g₀) ∈ G₀ × G₀`.
* Encryption of `m ∈ GT` to `id : ZMod q` draws `s ← ZMod q` and outputs
  `(c₀, c₁, c₂) = (m + s • e₁₂, s • g₁, s • (id • g₁₁ + h₁)) ∈ GT × G₁ × G₁`.
* Decryption computes `c₀ - e(d₀, c₁) + e(d₁, c₂) = m`.

For the word-level `WordIBE (List Bool)` scheme (`bb1WordIBE`), `FullDecodablePairingGroupFamily`
extends `DecodablePairingGroupFamily` with canonical polynomial-time decodability for `G₁` and `GT`.
Identities are canonical binary naturals `< q`, so two distinct valid identity words never collide
modulo `q`, and malformed identities, non-canonical group encodings, or untagged tuples are
rejected explicitly.

## Main definitions

* `Cslib.Crypto.FullDecodablePairingGroupFamily`: `DecodablePairingGroupFamily` with canonical
  decoders and polynomial-time membership tests for `G₀`, `G₁`, and `GT`.
* `Cslib.Crypto.PairingGroupFamily.bb1TypedIBE`: typed `BB1` scheme over any `PairingGroupFamily`.
* `Cslib.Crypto.FullDecodablePairingGroupFamily.bb1IsValidId`, `.bb1WordSetup`, `.bb1WordKeyGen`,
  `.bb1WordEncrypt`, `.bb1WordDecrypt`, `.bb1WordScheme`, `.bb1WordIBE`, `.bb1Valid`: word-level
  `BB1` scheme algorithms and validity predicate.

## Main results

* `Cslib.Crypto.PairingGroupFamily.bb1TypedIBE_correct`: unconditional completeness of
  `bb1TypedIBE` over any pairing group family.
* `Cslib.Crypto.FullDecodablePairingGroupFamily.bb1WordScheme_correct`: completeness of
  `bb1WordScheme` on valid identities and canonical target-group plaintexts.
* `Cslib.Crypto.FullDecodablePairingGroupFamily.isPPTOn_bb1WordSetup`,
  `.isPPTOn_bb1WordKeyGen`, `.isPPTOn_bb1WordEncrypt`, `.computableInPolyTime_bb1WordDecrypt`:
  uniform strict-PPT and polynomial-time certificates for all four word-level algorithms.

## References

* D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004, Section 4.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.6.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Pairing group families with decodable `G₀`, `G₁`, and `GT` -/

/-- A `DecodablePairingGroupFamily` whose second source group `G₁` and target group `GT` also admit
canonical polynomial-time recognizable decoders, allowing word-level schemes to accept `GT`
plaintexts and validate `G₁`/`GT` ciphertext components. -/
structure FullDecodablePairingGroupFamily extends DecodablePairingGroupFamily where
  /-- Decode a bit string as an element of `G₁.Carrier d`. -/
  decode₁ : ∀ d : G₀.Desc, List Bool → Option (G₁.Carrier d)
  /-- Decoding the encoding of any element in `G₁` recovers it. -/
  decode₁_encode : ∀ (d : G₀.Desc) (x : G₁.Carrier d), decode₁ d (G₁.encode d x) = some x
  /-- `decode₁` rejects non-canonical encodings. -/
  encode_eq_of_decode₁_eq_some :
    ∀ {d : G₀.Desc} {w : List Bool} {x : G₁.Carrier d}, decode₁ d w = some x → w = G₁.encode d x
  /-- Testing membership in `Set.range (G₁.encode d)` is computable in polynomial time. -/
  computableInPolyTime_isElem₁ :
    ComputableInPolyTime (fun p : G₀.Desc × List Bool => (decode₁ p.1 p.2).isSome)
      (encProd G₀.encDesc encBits) encBool
  /-- Decode a bit string as an element of `GT.Carrier d`. -/
  decodeT : ∀ d : G₀.Desc, List Bool → Option (GT.Carrier d)
  /-- Decoding the encoding of any element in `GT` recovers it. -/
  decodeT_encode : ∀ (d : G₀.Desc) (x : GT.Carrier d), decodeT d (GT.encode d x) = some x
  /-- `decodeT` rejects non-canonical encodings. -/
  encode_eq_of_decodeT_eq_some :
    ∀ {d : G₀.Desc} {w : List Bool} {x : GT.Carrier d}, decodeT d w = some x → w = GT.encode d x
  /-- Testing membership in `Set.range (GT.encode d)` is computable in polynomial time. -/
  computableInPolyTime_isElemT :
    ComputableInPolyTime (fun p : G₀.Desc × List Bool => (decodeT p.1 p.2).isSome)
      (encProd G₀.encDesc encBits) encBool

namespace FullDecodablePairingGroupFamily

variable (P : FullDecodablePairingGroupFamily)

/-- View `G₁` as a `DecodablePrimeOrderGroupFamily`. -/
@[expose] def toDecodableG₁ : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := P.G₁.toFamily
  decode := P.decode₁
  decode_encode := P.decode₁_encode
  encode_eq_of_decode_eq_some := P.encode_eq_of_decode₁_eq_some
  computableInPolyTime_isElem := P.computableInPolyTime_isElem₁

/-- View `GT` as a `DecodablePrimeOrderGroupFamily`. -/
@[expose] def toDecodableGT : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := P.GT.toFamily
  decode := P.decodeT
  decode_encode := P.decodeT_encode
  encode_eq_of_decode_eq_some := P.encode_eq_of_decodeT_eq_some
  computableInPolyTime_isElem := P.computableInPolyTime_isElemT

/-- Boolean group-element membership test on `G₁`. -/
@[expose] def isElem₁ (p : P.G₀.Desc × List Bool) : Bool :=
  P.toDecodableG₁.isElem p

/-- Boolean group-element membership test on `GT`. -/
@[expose] def isElemT (p : P.G₀.Desc × List Bool) : Bool :=
  P.toDecodableGT.isElem p

@[fun_prop] theorem computableInPolyTime_isElem₁_app {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {w : α → List Bool} (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => P.isElem₁ (d a, w a)) enc encBool :=
  DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app hd hw

@[fun_prop] theorem computableInPolyTime_isElemT_app {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {w : α → List Bool} (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => P.isElemT (d a, w a)) enc encBool :=
  DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app hd hw

@[simp] theorem isElem₀_encode (d : P.G₀.Desc) (x : P.G₀.Carrier d) :
    P.isElem₀ (d, P.G₀.encode d x) = true := by
  simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
    DecodablePairingGroupFamily.toDecodableG₀, P.decode₀_encode]

@[simp] theorem isElem₁_encode (d : P.G₀.Desc) (x : P.G₁.Carrier d) :
    P.isElem₁ (d, P.G₁.encode d x) = true := by
  simp [isElem₁, toDecodableG₁, DecodablePrimeOrderGroupFamily.isElem, P.decode₁_encode]

@[simp] theorem isElemT_encode (d : P.G₀.Desc) (x : P.GT.Carrier d) :
    P.isElemT (d, P.GT.encode d x) = true := by
  simp [isElemT, toDecodableGT, DecodablePrimeOrderGroupFamily.isElem, P.decodeT_encode]

theorem exists_encode_of_isElem₀ {d : P.G₀.Desc} {w : List Bool}
    (h : P.isElem₀ (d, w) = true) : ∃ x : P.G₀.Carrier d, w = P.G₀.encode d x :=
  (P.toDecodableG₀.exists_decode_eq_some_of_isElem h).imp fun _ hx => hx.2.symm

theorem exists_encode_of_isElem₁ {d : P.G₀.Desc} {w : List Bool}
    (h : P.isElem₁ (d, w) = true) : ∃ x : P.G₁.Carrier d, w = P.G₁.encode d x :=
  (P.toDecodableG₁.exists_decode_eq_some_of_isElem h).imp fun _ hx => hx.2.symm

theorem exists_encode_of_isElemT {d : P.G₀.Desc} {w : List Bool}
    (h : P.isElemT (d, w) = true) : ∃ x : P.GT.Carrier d, w = P.GT.encode d x :=
  (P.toDecodableGT.exists_decode_eq_some_of_isElem h).imp fun _ hx => hx.2.symm

/-- Extend a `DecodablePairingGroupFamily` with canonical decoders on `G₁` and `GT`. -/
abbrev ofDecodable (P : DecodablePairingGroupFamily)
    (decode₁ : ∀ d : P.G₀.Desc, List Bool → Option (P.G₁.Carrier d))
    (decode₁_encode : ∀ d x, decode₁ d (P.G₁.encode d x) = some x)
    (encode_eq_of_decode₁_eq_some : ∀ {d w x}, decode₁ d w = some x → w = P.G₁.encode d x)
    (computableInPolyTime_isElem₁ :
      ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => (decode₁ p.1 p.2).isSome)
        (encProd P.G₀.encDesc encBits) encBool)
    (decodeT : ∀ d : P.G₀.Desc, List Bool → Option (P.GT.Carrier d))
    (decodeT_encode : ∀ d x, decodeT d (P.GT.encode d x) = some x)
    (encode_eq_of_decodeT_eq_some : ∀ {d w x}, decodeT d w = some x → w = P.GT.encode d x)
    (computableInPolyTime_isElemT :
      ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => (decodeT p.1 p.2).isSome)
        (encProd P.G₀.encDesc encBits) encBool) : FullDecodablePairingGroupFamily where
  toDecodablePairingGroupFamily := P
  decode₁ := decode₁
  decode₁_encode := decode₁_encode
  encode_eq_of_decode₁_eq_some := encode_eq_of_decode₁_eq_some
  computableInPolyTime_isElem₁ := computableInPolyTime_isElem₁
  decodeT := decodeT
  decodeT_encode := decodeT_encode
  encode_eq_of_decodeT_eq_some := encode_eq_of_decodeT_eq_some
  computableInPolyTime_isElemT := computableInPolyTime_isElemT

end FullDecodablePairingGroupFamily

/-! ### Typed Boneh–Boyen (`BB1`) IBE over any pairing group family -/

namespace PairingGroupFamily

variable (P : PairingGroupFamily)

/-- Typed master public key of `BB1`: `(g₁₀, g₁₁, h₀, h₁, e₁₂)`. -/
abbrev BB1MPK (d : P.G₀.Desc) : Type :=
  P.G₀.Carrier d × P.G₁.Carrier d × P.G₀.Carrier d × P.G₁.Carrier d × P.GT.Carrier d

/-- Typed master secret key of `BB1`: `((α * β) • g₀, g₁₀, h₀)`. -/
abbrev BB1MSK (d : P.G₀.Desc) : Type :=
  P.G₀.Carrier d × P.G₀.Carrier d × P.G₀.Carrier d

/-- Typed user secret key of `BB1`: `(d₀, d₁) ∈ G₀ × G₀`. -/
abbrev BB1SK (d : P.G₀.Desc) : Type :=
  P.G₀.Carrier d × P.G₀.Carrier d

/-- Typed ciphertext of `BB1`: `(c₀, c₁, c₂) ∈ GT × G₁ × G₁`. -/
abbrev BB1CT (d : P.G₀.Desc) : Type :=
  P.GT.Carrier d × P.G₁.Carrier d × P.G₁.Carrier d

/-- Typed Boneh–Boyen selective-ID IBE (`BB1`, Section 4 of Boneh–Boyen, EUROCRYPT 2004) over
group parameters `d`. -/
@[expose] noncomputable def bb1TypedIBE (d : P.G₀.Desc) :
    IBE (P.BB1MPK d) (P.BB1MSK d) (ZMod (P.G₀.order d)) (P.BB1SK d) (P.GT.Carrier d)
      (P.BB1CT d) where
  setup := do
    let α ← ProbComp.uniform (ZMod (P.G₀.order d))
    let β ← ProbComp.uniform (ZMod (P.G₀.order d))
    let δ ← ProbComp.uniform (ZMod (P.G₀.order d))
    let g₁₀ := α • P.G₀.generator d
    let g₁₁ := α • P.G₁.generator d
    let h₀ := δ • P.G₀.generator d
    let h₁ := δ • P.G₁.generator d
    let e₁₂ := P.pair d (β • P.G₀.generator d) g₁₁
    return ((g₁₀, g₁₁, h₀, h₁, e₁₂), ((α * β) • P.G₀.generator d, g₁₀, h₀))
  keyGen msk id := do
    let (msk₀, g₁₀, h₀) := msk
    let r ← ProbComp.uniform (ZMod (P.G₀.order d))
    return (msk₀ + r • (id • g₁₀ + h₀), r • P.G₀.generator d)
  encrypt mpk id m := do
    let (_, g₁₁, _, h₁, e₁₂) := mpk
    let s ← ProbComp.uniform (ZMod (P.G₀.order d))
    return (m + s • e₁₂, s • P.G₁.generator d, s • (id • g₁₁ + h₁))
  decrypt sk ct :=
    let (k₀, k₁) := sk
    let (c₀, c₁, c₂) := ct
    some (c₀ - P.pair d k₀ c₁ + P.pair d k₁ c₂)

/-- Decryption cancellation for `BB1` at explicit exponents `(α, β, δ, r, s)`. -/
theorem bb1_decrypt_cancel (d : P.G₀.Desc) (α β δ r s id : ZMod (P.G₀.order d))
    (m : P.GT.Carrier d) :
    (m + s • P.pair d (β • P.G₀.generator d) (α • P.G₁.generator d)) -
        P.pair d ((α * β) • P.G₀.generator d + r • (id • (α • P.G₀.generator d) +
          δ • P.G₀.generator d)) (s • P.G₁.generator d) +
        P.pair d (r • P.G₀.generator d)
          (s • (id • (α • P.G₁.generator d) + δ • P.G₁.generator d)) = m := by
  simp only [map_smul, LinearMap.smul_apply, P.pair_generator, smul_smul, ← add_smul]
  rw [add_sub_assoc, add_assoc, ← sub_smul, ← add_smul,
    show s * (α * β) - s * (α * β + r * (id * α + δ)) + s * (id * α + δ) * r = 0 by ring,
    zero_smul, add_zero]

/-- **Completeness of typed `BB1`**: every honestly encrypted target-group plaintext decrypts to
itself under every honestly extracted secret key for the same identity. -/
theorem bb1TypedIBE_correct (d : P.G₀.Desc) : (P.bb1TypedIBE d).Correct := by
  intro keys hkeys id m sk hsk ct hct
  rcases keys with ⟨mpk, msk⟩
  simp only [bb1TypedIBE, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hsk hct
  obtain ⟨α, _, β, _, δ, _, hpair⟩ := hkeys
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  obtain ⟨r, _, rfl⟩ := hsk
  obtain ⟨s, _, rfl⟩ := hct
  simp only [bb1TypedIBE, Option.some.injEq]
  exact P.bb1_decrypt_cancel d α β δ r s id m

end PairingGroupFamily

/-! ### Word-level packing and canonical identity predicate -/

namespace FullDecodablePairingGroupFamily

/-- Framed encoding of a pair of bit words. -/
@[expose] def enc2Bits : List Bool × List Bool ↪ List Bool :=
  encProd encBits encBits

/-- Framed encoding of a triple of bit words. -/
@[expose] def enc3Bits : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits enc2Bits

/-- Framed encoding of a 5-tuple of bit words. -/
@[expose] def enc5Bits :
    List Bool × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits enc3Bits)

/-- Inverse projection for `enc2Bits`. -/
@[expose] def dec2Bits (w : List Bool) : List Bool × List Bool :=
  (undelimit w, dropDelimited w)

/-- Inverse projection for `enc3Bits`. -/
@[expose] def dec3Bits (w : List Bool) : List Bool × List Bool × List Bool :=
  (undelimit w, dec2Bits (dropDelimited w))

/-- Inverse projection for `enc5Bits`. -/
@[expose] def dec5Bits (w : List Bool) :
    List Bool × List Bool × List Bool × List Bool × List Bool :=
  (undelimit w, undelimit (dropDelimited w), dec3Bits (dropDelimited (dropDelimited w)))

@[simp] theorem enc2Bits_apply (a b : List Bool) :
    enc2Bits (a, b) = encProd encBits encBits (a, b) := rfl

@[simp] theorem enc3Bits_apply (a b c : List Bool) :
    enc3Bits (a, b, c) = encProd encBits (encProd encBits encBits) (a, b, c) := rfl

@[simp] theorem enc5Bits_apply (a b c d e : List Bool) :
    enc5Bits (a, b, c, d, e) =
      encProd encBits (encProd encBits (encProd encBits (encProd encBits encBits)))
        (a, b, c, d, e) := rfl

@[simp] theorem dec2Bits_enc2Bits (x : List Bool × List Bool) :
    dec2Bits (enc2Bits x) = x := by
  rcases x with ⟨a, b⟩
  simp [dec2Bits, enc2Bits]

@[simp] theorem dec3Bits_enc3Bits (x : List Bool × List Bool × List Bool) :
    dec3Bits (enc3Bits x) = x := by
  rcases x with ⟨a, b, c⟩
  simp [dec3Bits, enc3Bits, dec2Bits, enc2Bits]

@[simp] theorem dec5Bits_enc5Bits (x : List Bool × List Bool × List Bool × List Bool × List Bool) :
    dec5Bits (enc5Bits x) = x := by
  rcases x with ⟨a, b, c, d, e⟩
  simp [dec5Bits, enc5Bits, dec3Bits, enc3Bits, dec2Bits, enc2Bits]

@[fun_prop] theorem computableInPolyTime_enc2Bits {α : Type} {enc : α ↪ List Bool}
    {f : α → List Bool × List Bool} (hf : ComputableInPolyTime f enc (encProd encBits encBits)) :
    ComputableInPolyTime (fun x => enc2Bits (f x)) enc encBits :=
  (ComputableInPolyTime.id' (encIn := encProd encBits encBits)).encoding_comp.comp hf

@[fun_prop] theorem computableInPolyTime_enc3Bits {α : Type} {enc : α ↪ List Bool}
    {f : α → List Bool × List Bool × List Bool}
    (hf : ComputableInPolyTime f enc enc3Bits) :
    ComputableInPolyTime (fun x => enc3Bits (f x)) enc encBits :=
  (ComputableInPolyTime.id' (encIn := enc3Bits)).encoding_comp.comp hf

@[fun_prop] theorem computableInPolyTime_enc5Bits {α : Type} {enc : α ↪ List Bool}
    {f : α → List Bool × List Bool × List Bool × List Bool × List Bool}
    (hf : ComputableInPolyTime f enc enc5Bits) :
    ComputableInPolyTime (fun x => enc5Bits (f x)) enc encBits :=
  (ComputableInPolyTime.id' (encIn := enc5Bits)).encoding_comp.comp hf

@[fun_prop] theorem computableInPolyTime_dec2Bits :
    ComputableInPolyTime dec2Bits encBits (encProd encBits encBits) :=
  ComputableInPolyTime.undelimit.prod ComputableInPolyTime.dropDelimited

@[fun_prop] theorem computableInPolyTime_dec3Bits :
    ComputableInPolyTime dec3Bits encBits enc3Bits :=
  ComputableInPolyTime.undelimit.prod
    (computableInPolyTime_dec2Bits.comp ComputableInPolyTime.dropDelimited)

@[fun_prop] theorem computableInPolyTime_dec5Bits :
    ComputableInPolyTime dec5Bits encBits enc5Bits := by
  unfold dec5Bits
  exact ComputableInPolyTime.undelimit.prod
    ((ComputableInPolyTime.undelimit.comp ComputableInPolyTime.dropDelimited).prod
      (computableInPolyTime_dec3Bits.comp
        (ComputableInPolyTime.dropDelimited.comp ComputableInPolyTime.dropDelimited)))

/-- Canonical identity predicate: `idW` is the canonical binary representation `(ofBits idW).bits`
of a residue strictly below `P.G₀.order d`. Distinct valid words represent distinct elements of
`ZMod (P.G₀.order d)`. -/
@[expose] def bb1IsValidId (P : PairingGroupFamily) (d : P.G₀.Desc) (idW : List Bool) : Bool :=
  idW == (ofBits idW).bits && decide (ofBits idW < P.G₀.order d)

theorem bb1IsValidId_iff {P : PairingGroupFamily} {d : P.G₀.Desc} {idW : List Bool} :
    bb1IsValidId P d idW = true ↔ idW = (ofBits idW).bits ∧ ofBits idW < P.G₀.order d := by
  simp [bb1IsValidId]

theorem ofBits_inj_of_bb1IsValidId {P : PairingGroupFamily} {d : P.G₀.Desc}
    {w₁ w₂ : List Bool} (h₁ : bb1IsValidId P d w₁ = true) (h₂ : bb1IsValidId P d w₂ = true)
    (heq : (ofBits w₁ : ZMod (P.G₀.order d)) = (ofBits w₂ : ZMod (P.G₀.order d))) :
    w₁ = w₂ := by
  obtain ⟨hc₁, hlt₁⟩ := bb1IsValidId_iff.mp h₁
  obtain ⟨hc₂, hlt₂⟩ := bb1IsValidId_iff.mp h₂
  have hv : ofBits w₁ = ofBits w₂ := by
    have hval := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] using hval
  rw [hc₁, hc₂, hv]

@[fun_prop] theorem computableInPolyTime_bb1IsValidId (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {w : α → List Bool}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => bb1IsValidId P (d a) (w a)) enc encBool := by
  unfold bb1IsValidId
  have hbits : ComputableInPolyTime (fun a => (ofBits (w a)).bits) enc encBits :=
    (Decoder.nat.computableInPolyTime.comp hw).encoding_comp
  have hlt := (Decoder.nat.computableInPolyTime.comp hw).binary_lt'
    (P.G₀.computableInPolyTime_order.comp hd)
  exact ComputableInPolyTime.bool_and' (hw.beq hbits) hlt

/-! ### Word-level Boneh–Boyen (`BB1`) scheme algorithms -/

variable (P : FullDecodablePairingGroupFamily)

/-- Word-level `BB1` master key generation at security parameter `n` and group parameters `d`. -/
@[expose] noncomputable def bb1WordSetup (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (List Bool × List Bool) := do
  let α ← P.G₀.sampleExp n d
  let β ← P.G₀.sampleExp n d
  let δ ← P.G₀.sampleExp n d
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let g₁W := P.G₁.encode d (P.G₁.generator d)
  let g₁₀W := P.G₀.smul (d, α, g₀W)
  let g₁₁W := P.G₁.smul (d, α, g₁W)
  let h₀W := P.G₀.smul (d, δ, g₀W)
  let h₁W := P.G₁.smul (d, δ, g₁W)
  let e₁₂W := P.pairEncoded (d, P.G₀.smul (d, β, g₀W), g₁₁W)
  let msk₀W := P.G₀.smul (d, β, g₁₀W)
  return (enc5Bits (g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W), enc3Bits (msk₀W, g₁₀W, h₀W))

/-- Word-level `BB1` key extraction: rejects malformed master keys and non-canonical identity words
by returning `[]`. -/
@[expose] noncomputable def bb1WordKeyGen (n : ℕ) (d : P.G₀.Desc) (mskW idW : List Bool) :
    ProbComp (List Bool) :=
  let (msk₀W, g₁₀W, h₀W) := dec3Bits mskW
  if bb1IsValidId P.toPairingGroupFamily d idW &&
      mskW == enc3Bits (msk₀W, g₁₀W, h₀W) && P.isElem₀ (d, msk₀W) &&
      P.isElem₀ (d, g₁₀W) && P.isElem₀ (d, h₀W) then do
    let r ← P.G₀.sampleExp n d
    let g₀W := P.G₀.encode d (P.G₀.generator d)
    let id := ofBits idW
    let d₀W := P.G₀.add (d, msk₀W, P.G₀.smul (d, r, P.G₀.add (d, P.G₀.smul (d, id, g₁₀W), h₀W)))
    let d₁W := P.G₀.smul (d, r, g₀W)
    return enc2Bits (d₀W, d₁W)
  else
    return []

/-- Word-level `BB1` encryption: validates the master public key, identity word, and target-group
plaintext word before sampling encryption randomness `s`. -/
@[expose] noncomputable def bb1WordEncrypt (n : ℕ) (d : P.G₀.Desc) (mpkW idW mW : List Bool) :
    ProbComp (List Bool) :=
  let (g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W) := dec5Bits mpkW
  if bb1IsValidId P.toPairingGroupFamily d idW && P.isElemT (d, mW) &&
      mpkW == enc5Bits (g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W) && P.isElem₀ (d, g₁₀W) &&
      P.isElem₁ (d, g₁₁W) && P.isElem₀ (d, h₀W) && P.isElem₁ (d, h₁W) &&
      P.isElemT (d, e₁₂W) then do
    let s ← P.G₀.sampleExp n d
    let g₁W := P.G₁.encode d (P.G₁.generator d)
    let id := ofBits idW
    let c₀W := P.GT.add (d, mW, P.GT.smul (d, s, e₁₂W))
    let c₁W := P.G₁.smul (d, s, g₁W)
    let c₂W := P.G₁.smul (d, s, P.G₁.add (d, P.G₁.smul (d, id, g₁₁W), h₁W))
    return enc3Bits (c₀W, c₁W, c₂W)
  else
    return []

/-- Word-level `BB1` decryption: verifies canonical encodings on both `skW` and `ctW`, then
evaluates `c₀ - e(d₀, c₁) + e(d₁, c₂)` in `GT`. -/
@[expose] def bb1WordDecrypt (d : P.G₀.Desc) (skW ctW : List Bool) : Option (List Bool) :=
  let (d₀W, d₁W) := dec2Bits skW
  let (c₀W, c₁W, c₂W) := dec3Bits ctW
  if skW == enc2Bits (d₀W, d₁W) && ctW == enc3Bits (c₀W, c₁W, c₂W) &&
      P.isElem₀ (d, d₀W) && P.isElem₀ (d, d₁W) &&
      P.isElemT (d, c₀W) && P.isElem₁ (d, c₁W) && P.isElem₁ (d, c₂W) then
    let e₀ := P.pairEncoded (d, d₀W, c₁W)
    let e₁ := P.pairEncoded (d, d₁W, c₂W)
    let negE₀ := P.GT.smul (d, P.G₀.order d - 1, e₀)
    some (P.GT.add (d, P.GT.add (d, c₀W, negE₀), e₁))
  else
    none

/-- Word-level `BB1` IBE scheme at parameter `n` and group description `d`. -/
@[expose] noncomputable def bb1WordScheme (n : ℕ) (d : P.G₀.Desc) :
    IBE (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  setup := P.bb1WordSetup n d
  keyGen := P.bb1WordKeyGen n d
  encrypt := P.bb1WordEncrypt n d
  decrypt := P.bb1WordDecrypt d

/-- Word-level `BB1` IBE scheme family parameterized by `description : ℕ → P.G₀.Desc`. -/
@[expose] noncomputable def bb1WordIBE (description : ℕ → P.G₀.Desc) :
    Encryption.WordIBE (List Bool) :=
  fun n => P.bb1WordScheme n (description n)

/-- Challenge admissibility for `bb1WordIBE`: identical canonical identities `< q` and canonical
target-group plaintexts. -/
@[expose] def bb1Valid (description : ℕ → P.G₀.Desc) (n : ℕ) (_mpk : List Bool)
    (p₀ p₁ : List Bool × List Bool) : Bool :=
  p₀.1 == p₁.1 && bb1IsValidId P.toPairingGroupFamily (description n) p₀.1 &&
    P.isElemT (description n, p₀.2) && P.isElemT (description n, p₁.2)

/-! ### Completeness of `bb1WordScheme` -/

/-- **Completeness of word-level `BB1`**: every valid identity and canonical target-group
plaintext decrypts to the original plaintext word under every honestly generated keypair. -/
theorem bb1WordScheme_correct (n : ℕ) (d : P.G₀.Desc)
    {mpkW mskW : List Bool} (hkeys : (mpkW, mskW) ∈ (ProbComp.eval (P.bb1WordSetup n d)).support)
    {idW mW : List Bool} (hid : bb1IsValidId P.toPairingGroupFamily d idW = true)
    (hm : P.isElemT (d, mW) = true)
    {skW : List Bool} (hsk : skW ∈ (ProbComp.eval (P.bb1WordKeyGen n d mskW idW)).support)
    {ctW : List Bool} (hct : ctW ∈ (ProbComp.eval (P.bb1WordEncrypt n d mpkW idW mW)).support) :
    P.bb1WordDecrypt d skW ctW = some mW := by
  obtain ⟨m, rfl⟩ := P.exists_encode_of_isElemT hm
  simp only [bb1WordSetup, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hkeys
  obtain ⟨α, _, β, _, δ, _, hpair⟩ := hkeys
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  have hsetup_enc :
      P.G₀.smul (d, α, P.G₀.encode d (P.G₀.generator d)) =
        P.G₀.encode d ((α : ZMod (P.G₀.order d)) • P.G₀.generator d) ∧
      P.G₁.smul (d, α, P.G₁.encode d (P.G₁.generator d)) =
        P.G₁.encode d ((α : ZMod (P.G₀.order d)) • P.G₁.generator d) ∧
      P.G₀.smul (d, δ, P.G₀.encode d (P.G₀.generator d)) =
        P.G₀.encode d ((δ : ZMod (P.G₀.order d)) • P.G₀.generator d) ∧
      P.G₁.smul (d, δ, P.G₁.encode d (P.G₁.generator d)) =
        P.G₁.encode d ((δ : ZMod (P.G₀.order d)) • P.G₁.generator d) ∧
      P.pairEncoded (d, P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d)),
        P.G₁.smul (d, α, P.G₁.encode d (P.G₁.generator d))) =
        P.GT.encode d (P.pair d ((β : ZMod (P.G₀.order d)) • P.G₀.generator d)
          ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)) ∧
      P.G₀.smul (d, β, P.G₀.smul (d, α, P.G₀.encode d (P.G₀.generator d))) =
        P.G₀.encode d (((α : ZMod (P.G₀.order d)) * β) • P.G₀.generator d) := by
    refine ⟨P.G₀.smul_encode _ _ _, P.G₁.smul_encode _ _ _, P.G₀.smul_encode _ _ _,
      P.G₁.smul_encode _ _ _, ?_, ?_⟩
    · rw [P.G₀.smul_encode, P.G₁.smul_encode, P.pairEncoded_encode]
    · rw [P.G₀.smul_encode, P.G₀.smul_encode, smul_smul, mul_comm]
  rcases hsetup_enc with ⟨hg₁₀, hg₁₁, hh₀, hh₁, he₁₂, hmsk₀⟩
  dsimp only [bb1WordKeyGen] at hsk
  rw [dec3Bits_enc3Bits, hmsk₀, hg₁₀, hh₀] at hsk
  simp only [hid, beq_self_eq_true, isElem₀_encode, Bool.and_self, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hsk
  obtain ⟨r, _, rfl⟩ := hsk
  dsimp only [bb1WordEncrypt] at hct
  rw [dec5Bits_enc5Bits, he₁₂, hg₁₀, hg₁₁, hh₀, hh₁] at hct
  simp only [hid, isElemT_encode, beq_self_eq_true, isElem₀_encode, isElem₁_encode,
    Bool.and_self, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  obtain ⟨s, _, rfl⟩ := hct
  simp only [bb1WordDecrypt, dec2Bits_enc2Bits, dec3Bits_enc3Bits, beq_self_eq_true,
    P.G₀.smul_encode, P.G₀.add_encode, P.G₁.smul_encode, P.G₁.add_encode, P.GT.smul_encode,
    P.GT.add_encode, isElem₀_encode, isElem₁_encode, isElemT_encode, Bool.and_self, ↓reduceIte,
    P.pairEncoded_encode, ZMod.natCast_self_sub_one, neg_one_smul, ← sub_eq_add_neg,
    Option.some.injEq]
  congr 1
  exact P.toPairingGroupFamily.bb1_decrypt_cancel d α β δ r s (ofBits idW) m

/-! ### Efficiency certificates for word-level `BB1` algorithms -/

/-- `bb1WordSetup` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_bb1WordSetup :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits)
      (fun x => P.bb1WordSetup x.1 x.2) := by
  let hs {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {d : γ → P.G₀.Desc}
      (hn : ComputableInPolyTime n enc encUnary)
      (hd : ComputableInPolyTime d enc P.G₀.encDesc) := P.G₀.isPPTOn_sampleExp hn hd
  refine (hs (by fun_prop) (by fun_prop)).bind_with
    ((hs (by fun_prop) (by fun_prop)).bind_with
      ((hs (by fun_prop) (by fun_prop)).bind_with ?_))
  let E := encProd (encProd (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat) encNat
  have hd : ComputableInPolyTime (fun p : (((ℕ × P.G₀.Desc) × ℕ) × ℕ) × ℕ => p.1.1.1.2)
      E P.G₀.encDesc := by fun_prop
  have hα : ComputableInPolyTime (fun p : (((ℕ × P.G₀.Desc) × ℕ) × ℕ) × ℕ => p.1.1.2)
      E encNat := by fun_prop
  have hβ : ComputableInPolyTime (fun p : (((ℕ × P.G₀.Desc) × ℕ) × ℕ) × ℕ => p.1.2)
      E encNat := by fun_prop
  have hδ : ComputableInPolyTime (fun p : (((ℕ × P.G₀.Desc) × ℕ) × ℕ) × ℕ => p.2)
      E encNat := by fun_prop
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
  have hg₁ := P.G₁.computableInPolyTime_encode_generator hd
  have hg₁₀ := P.G₀.computableInPolyTime_smul_comp hd hα hg₀
  have hg₁₁ := P.G₁.computableInPolyTime_smul.comp (hd.prod (hα.prod hg₁))
  have hh₀ := P.G₀.computableInPolyTime_smul_comp hd hδ hg₀
  have hh₁ := P.G₁.computableInPolyTime_smul.comp (hd.prod (hδ.prod hg₁))
  have he₁₂ := P.computableInPolyTime_pairEncoded.comp
    (hd.prod ((P.G₀.computableInPolyTime_smul_comp hd hβ hg₀).prod hg₁₁))
  have hmsk₀ := P.G₀.computableInPolyTime_smul_comp hd hβ hg₁₀
  have hmpk := computableInPolyTime_enc5Bits (hg₁₀.prod (hg₁₁.prod (hh₀.prod (hh₁.prod he₁₂))))
  have hmsk := computableInPolyTime_enc3Bits (hmsk₀.prod (hg₁₀.prod hh₀))
  exact (hmpk.prod hmsk).isPPTOn

private theorem isPPTOn_bb1WordKeyGen_ok :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))) encBits
      (fun x : ℕ × P.G₀.Desc × List Bool × List Bool => do
        let (msk₀W, g₁₀W, h₀W) := dec3Bits x.2.2.1
        let r ← P.G₀.sampleExp x.1 x.2.1
        let g₀W := P.G₀.encode x.2.1 (P.G₀.generator x.2.1)
        let id := ofBits x.2.2.2
        let d₀W := P.G₀.add (x.2.1, msk₀W,
          P.G₀.smul (x.2.1, r, P.G₀.add (x.2.1, P.G₀.smul (x.2.1, id, g₁₀W), h₀W)))
        let d₁W := P.G₀.smul (x.2.1, r, g₀W)
        return enc2Bits (d₀W, d₁W)) := by
  refine (P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).bind_with ?_
  let E := encProd (encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))) encNat
  have hd : ComputableInPolyTime (fun p : _ => p.1.2.1) E P.G₀.encDesc := by fun_prop
  have hr : ComputableInPolyTime (fun p : _ => p.2) E encNat := by fun_prop
  have hmsk : ComputableInPolyTime (fun p : _ => dec3Bits p.1.2.2.1) E _ :=
    computableInPolyTime_dec3Bits.comp (by fun_prop)
  have hid : ComputableInPolyTime (fun p : _ => ofBits p.1.2.2.2) E encNat :=
    Decoder.nat.computableInPolyTime.comp (by fun_prop)
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
  have hd₀ := P.G₀.computableInPolyTime_add_comp hd hmsk.fst'
    (P.G₀.computableInPolyTime_smul_comp hd hr
      (P.G₀.computableInPolyTime_add_comp hd
        (P.G₀.computableInPolyTime_smul_comp hd hid hmsk.snd'.fst') hmsk.snd'.snd'))
  have hd₁ := P.G₀.computableInPolyTime_smul_comp hd hr hg₀
  exact (computableInPolyTime_enc2Bits (hd₀.prod hd₁)).isPPTOn

/-- `bb1WordKeyGen` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_bb1WordKeyGen :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))) encBits
      (fun x => P.bb1WordKeyGen x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let E := encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))
  have hd : ComputableInPolyTime (fun x : _ => x.2.1) E P.G₀.encDesc := by fun_prop
  have hmskW : ComputableInPolyTime (fun x : _ => x.2.2.1) E encBits := by fun_prop
  have hidW : ComputableInPolyTime (fun x : _ => x.2.2.2) E encBits := by fun_prop
  have hdec := computableInPolyTime_dec3Bits.comp hmskW
  have hc : ComputableInPolyTime (fun x : ℕ × P.G₀.Desc × List Bool × List Bool =>
      bb1IsValidId P.toPairingGroupFamily x.2.1 x.2.2.2 &&
        x.2.2.1 == enc3Bits (dec3Bits x.2.2.1) && P.isElem₀ (x.2.1, (dec3Bits x.2.2.1).1) &&
        P.isElem₀ (x.2.1, (dec3Bits x.2.2.1).2.1) &&
        P.isElem₀ (x.2.1, (dec3Bits x.2.2.1).2.2)) E encBool := by
    refine ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
        (computableInPolyTime_bb1IsValidId P.toPairingGroupFamily hd hidW)
        (hmskW.beq (computableInPolyTime_enc3Bits hdec)))
        (P.computableInPolyTime_isElem₀_app hd hdec.fst'))
        (P.computableInPolyTime_isElem₀_app hd hdec.snd'.fst'))
        (P.computableInPolyTime_isElem₀_app hd hdec.snd'.snd')
  exact (P.isPPTOn_bb1WordKeyGen_ok.cond hc
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn).congr fun _ => rfl

private theorem isPPTOn_bb1WordEncrypt_ok :
    IsPPTOn
      (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      encBits
      (fun x : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool => do
        let (_, g₁₁W, _, h₁W, e₁₂W) := dec5Bits x.2.2.1
        let s ← P.G₀.sampleExp x.1 x.2.1
        let g₁W := P.G₁.encode x.2.1 (P.G₁.generator x.2.1)
        let id := ofBits x.2.2.2.1
        let c₀W := P.GT.add (x.2.1, x.2.2.2.2, P.GT.smul (x.2.1, s, e₁₂W))
        let c₁W := P.G₁.smul (x.2.1, s, g₁W)
        let c₂W := P.G₁.smul (x.2.1, s, P.G₁.add (x.2.1, P.G₁.smul (x.2.1, id, g₁₁W), h₁W))
        return enc3Bits (c₀W, c₁W, c₂W)) := by
  refine (P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).bind_with ?_
  let E := encProd
    (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))) encNat
  have hd : ComputableInPolyTime (fun p : _ => p.1.2.1) E P.G₀.encDesc := by fun_prop
  have hs : ComputableInPolyTime (fun p : _ => p.2) E encNat := by fun_prop
  have hmpk : ComputableInPolyTime (fun p : _ => dec5Bits p.1.2.2.1) E enc5Bits :=
    computableInPolyTime_dec5Bits.comp (by fun_prop)
  have hid : ComputableInPolyTime (fun p : _ => ofBits p.1.2.2.2.1) E encNat :=
    Decoder.nat.computableInPolyTime.comp (by fun_prop)
  have hmW : ComputableInPolyTime (fun p : _ => p.1.2.2.2.2) E encBits := by fun_prop
  have hg₁ := P.G₁.computableInPolyTime_encode_generator hd
  have hc₀ := P.GT.computableInPolyTime_add.comp (hd.prod (hmW.prod
    (P.GT.computableInPolyTime_smul.comp (hd.prod (hs.prod hmpk.snd'.snd'.snd'.snd')))))
  have hc₁ := P.G₁.computableInPolyTime_smul.comp (hd.prod (hs.prod hg₁))
  have hc₂ := P.G₁.computableInPolyTime_smul.comp (hd.prod (hs.prod
    (P.G₁.computableInPolyTime_add.comp (hd.prod
      ((P.G₁.computableInPolyTime_smul.comp (hd.prod (hid.prod hmpk.snd'.fst'))).prod
        hmpk.snd'.snd'.snd'.fst')))))
  exact (computableInPolyTime_enc3Bits (hc₀.prod (hc₁.prod hc₂))).isPPTOn

/-- `bb1WordEncrypt` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_bb1WordEncrypt :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc enc3Bits)) encBits
      (fun x => P.bb1WordEncrypt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let E := encProd encUnary (encProd P.G₀.encDesc enc3Bits)
  have hd : ComputableInPolyTime (fun x : _ => x.2.1) E P.G₀.encDesc := by fun_prop
  have hmpkW : ComputableInPolyTime (fun x : _ => x.2.2.1) E encBits := by fun_prop
  have hidW : ComputableInPolyTime (fun x : _ => x.2.2.2.1) E encBits := by fun_prop
  have hmW : ComputableInPolyTime (fun x : _ => x.2.2.2.2) E encBits := by fun_prop
  have hdec := computableInPolyTime_dec5Bits.comp hmpkW
  have hc : ComputableInPolyTime (fun x : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool =>
      bb1IsValidId P.toPairingGroupFamily x.2.1 x.2.2.2.1 && P.isElemT (x.2.1, x.2.2.2.2) &&
        x.2.2.1 == enc5Bits (dec5Bits x.2.2.1) &&
        P.isElem₀ (x.2.1, (dec5Bits x.2.2.1).1) &&
        P.isElem₁ (x.2.1, (dec5Bits x.2.2.1).2.1) &&
        P.isElem₀ (x.2.1, (dec5Bits x.2.2.1).2.2.1) &&
        P.isElem₁ (x.2.1, (dec5Bits x.2.2.1).2.2.2.1) &&
        P.isElemT (x.2.1, (dec5Bits x.2.2.1).2.2.2.2)) E encBool := by
    refine ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_bb1IsValidId P.toPairingGroupFamily hd hidW)
        (P.computableInPolyTime_isElemT_app hd hmW))
        (hmpkW.beq (computableInPolyTime_enc5Bits hdec)))
        (P.computableInPolyTime_isElem₀_app hd hdec.fst'))
        (P.computableInPolyTime_isElem₁_app hd hdec.snd'.fst'))
        (P.computableInPolyTime_isElem₀_app hd hdec.snd'.snd'.fst'))
        (P.computableInPolyTime_isElem₁_app hd hdec.snd'.snd'.snd'.fst'))
        (P.computableInPolyTime_isElemT_app hd hdec.snd'.snd'.snd'.snd')
  exact (P.isPPTOn_bb1WordEncrypt_ok.cond hc
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn).congr fun _ => rfl

/-- `bb1WordDecrypt` is computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_bb1WordDecrypt :
    ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool =>
        P.bb1WordDecrypt x.1 x.2.1 x.2.2)
      (encProd P.G₀.encDesc (encProd encBits encBits)) (encSilentOption encBits) := by
  let E := encProd P.G₀.encDesc (encProd encBits encBits)
  have hd : ComputableInPolyTime (fun x : _ => x.1) E P.G₀.encDesc := by fun_prop
  have hskW : ComputableInPolyTime (fun x : _ => x.2.1) E encBits := by fun_prop
  have hctW : ComputableInPolyTime (fun x : _ => x.2.2) E encBits := by fun_prop
  have hsk := computableInPolyTime_dec2Bits.comp hskW
  have hct := computableInPolyTime_dec3Bits.comp hctW
  have hcond : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool =>
      x.2.1 == enc2Bits (dec2Bits x.2.1) && x.2.2 == enc3Bits (dec3Bits x.2.2) &&
        P.isElem₀ (x.1, (dec2Bits x.2.1).1) && P.isElem₀ (x.1, (dec2Bits x.2.1).2) &&
        P.isElemT (x.1, (dec3Bits x.2.2).1) && P.isElem₁ (x.1, (dec3Bits x.2.2).2.1) &&
        P.isElem₁ (x.1, (dec3Bits x.2.2).2.2)) E encBool :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
        (hskW.beq (computableInPolyTime_enc2Bits hsk))
        (hctW.beq (computableInPolyTime_enc3Bits hct)))
        (P.computableInPolyTime_isElem₀_app hd hsk.fst'))
        (P.computableInPolyTime_isElem₀_app hd hsk.snd'))
        (P.computableInPolyTime_isElemT_app hd hct.fst'))
        (P.computableInPolyTime_isElem₁_app hd hct.snd'.fst'))
        (P.computableInPolyTime_isElem₁_app hd hct.snd'.snd')
  have he₀ := P.computableInPolyTime_pairEncoded.comp (hd.prod (hsk.fst'.prod hct.snd'.fst'))
  have he₁ := P.computableInPolyTime_pairEncoded.comp (hd.prod (hsk.snd'.prod hct.snd'.snd'))
  have hnegE₀ := P.GT.computableInPolyTime_smul.comp
    (hd.prod (((P.G₀.computableInPolyTime_order.comp hd).binary_sub'
      (ComputableInPolyTime.const 1)).prod he₀))
  have hout := P.GT.computableInPolyTime_add.comp
    (hd.prod ((P.GT.computableInPolyTime_add.comp (hd.prod (hct.fst'.prod hnegE₀))).prod he₁))
  exact (hcond.ite ((ComputableInPolyTime.optionSome encBits).comp hout)
    (ComputableInPolyTime.const (encOut := encSilentOption encBits) none)).of_enc_eq fun _ => rfl

end FullDecodablePairingGroupFamily

end Cslib.Crypto
