/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Tactic.PPT

/-!
# Boneh–Boyen (`BB1`) Word-Level Selective-ID Identity-Based Encryption

This module formalizes, over words, the selective-ID identity-based encryption scheme of Boneh and
Boyen ([BonehBoyen2011], Section 4.1) at hierarchy depth `1` (general-`ℓ` HIBE remains open in
#5739): the scheme `bb1WordIBE` (whose master public key `bb1EncMPK` omits the group description
`d`). Its selective-ID security under Decision BDH ([BonehBoyen2011], Theorem 4.1, Section 4.2) is
proved in `CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security`, whose module docstring lists
the differences from the source.

The source uses an asymmetric pairing `e : G × Ĝ → Gt`. `Cslib.Crypto.PairingGroupFamily` provides
`e : G₀ × G₁ → GT` of prime order `q = G₀.order d`, and the scheme takes `G₀` for the source's `Ĝ`
and `G₁` for its `G`:

* The master public key is `(g₁₀, g₁₁, h₀, h₁, e₁₂)` where `g₁₀ = α • g₀`, `g₁₁ = α • g₁`,
  `h₀ = δ • g₀`, `h₁ = δ • g₁`, and `e₁₂ = e(β • g₀, g₁₁) = (α * β) • gT`: both copies of the
  source's `g₁` and `h`, and its `v = e(g, ĝ)^{αβ}`.
* The master secret key is `((α * β) • g₀, g₁₀, h₀)`: the source's master key `ĝ^{αβ}`, followed
  by the two public elements that key extraction uses.
* Key extraction for `id : ZMod q` draws `r` and outputs
  `(d₀, d₁) = (msk₀ + r • (id • g₁₀ + h₀), r • g₀) ∈ G₀ × G₀`.
* Encryption of a target-group element `m ∈ GT` to `id : ZMod q` draws `s` and outputs
  `(c₀, c₁, c₂) = (m + s • e₁₂, s • g₁, s • (id • g₁₁ + h₁)) ∈ GT × G₁ × G₁`.
* Decryption computes `c₀ - e(d₀, c₁) + e(d₁, c₂) = m`.

For the word-level `WordIBE (List Bool)` scheme (`bb1WordIBE`), `FullDecodablePairingGroupFamily`
extends `DecodablePairingGroupFamily` with canonical polynomial-time decodability for `G₁` and `GT`.
Identities are canonical binary naturals `< q`, so two distinct valid identity words never collide
modulo `q`, and malformed identities, non-canonical group encodings, or untagged tuples are
rejected explicitly.

Each randomized algorithm is one function of its exponents (`bb1SetupWords`, `bb1KeyGenWords`,
`bb1EncryptWords`) run with exponents drawn by a sampler (`bb1SetupWith`, `bb1KeyGenWith`,
`bb1EncryptWith`). The scheme draws them with `PrimeOrderGroupFamily.sampleExp`; the security proof
runs the same definitions with `PrimeOrderGroupFamily.uniformExp`.

## Main definitions

* `Cslib.Crypto.FullDecodablePairingGroupFamily`: `DecodablePairingGroupFamily` with canonical
  decoders and polynomial-time membership tests for `G₀`, `G₁`, and `GT`.
* `Cslib.Crypto.FullDecodablePairingGroupFamily.bb1EncMPK`, `.bb1EncMSK`, `.bb1EncSK`,
  `.bb1EncCT`: the word encodings of master public keys, master secret keys, identity keys and
  ciphertexts.
* `Cslib.Crypto.FullDecodablePairingGroupFamily.bb1SetupWith`, `.bb1KeyGenWith`,
  `.bb1EncryptWith`: the randomized algorithms with their exponents drawn by a given sampler.
* `Cslib.Crypto.FullDecodablePairingGroupFamily.bb1IsValidId`, `.bb1WordSetup`, `.bb1WordKeyGen`,
  `.bb1WordEncrypt`, `.bb1WordDecrypt`, `.bb1WordScheme`, `.bb1WordIBE`, `.bb1Valid`: word-level
  `BB1` scheme algorithms and validity predicate.

## Main results

* `Cslib.Crypto.FullDecodablePairingGroupFamily.bb1WordScheme_correct`: completeness of
  `bb1WordScheme` on valid identities and canonical target-group plaintexts.
* `Cslib.Crypto.FullDecodablePairingGroupFamily.isPPTOn_bb1WordSetup`,
  `.isPPTOn_bb1WordKeyGen`, `.isPPTOn_bb1WordEncrypt`, `.computableInPolyTime_bb1WordDecrypt`:
  uniform strict-PPT and polynomial-time certificates for all four word-level algorithms.

## References

* [D. Boneh, X. Boyen, *Efficient Selective Identity-Based Encryption Without Random
  Oracles*][BonehBoyen2011], Section 4.1 (construction) and Theorem 4.1 (Section 4.2).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.6.3.4 (Construction 2, pp. 651–652; related hybrid construction).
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

@[simp] theorem isElem₁_encode (d : P.G₀.Desc) (x : P.G₁.Carrier d) :
    P.isElem₁ (d, P.G₁.encode d x) = true := by
  simp [isElem₁, toDecodableG₁, DecodablePrimeOrderGroupFamily.isElem, P.decode₁_encode]

@[simp] theorem isElemT_encode (d : P.G₀.Desc) (x : P.GT.Carrier d) :
    P.isElemT (d, P.GT.encode d x) = true := by
  simp [isElemT, toDecodableGT, DecodablePrimeOrderGroupFamily.isElem, P.decodeT_encode]

theorem exists_encode_of_isElem₁ {d : P.G₀.Desc} {w : List Bool}
    (h : P.isElem₁ (d, w) = true) : ∃ x : P.G₁.Carrier d, w = P.G₁.encode d x :=
  (P.toDecodableG₁.exists_decode_eq_some_of_isElem h).imp fun _ hx => hx.2.symm

theorem exists_encode_of_isElemT {d : P.G₀.Desc} {w : List Bool}
    (h : P.isElemT (d, w) = true) : ∃ x : P.GT.Carrier d, w = P.GT.encode d x :=
  (P.toDecodableGT.exists_decode_eq_some_of_isElem h).imp fun _ hx => hx.2.symm

end FullDecodablePairingGroupFamily

/-! ### Boneh–Boyen (`BB1`) decryption cancellation -/

namespace PairingGroupFamily

variable (P : PairingGroupFamily)

/-- Decryption cancellation for `BB1` at explicit exponents `(α, β, δ, r, s)`. -/
private theorem bb1_decrypt_cancel (d : P.G₀.Desc) (α β δ r s id : ZMod (P.G₀.order d))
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

end PairingGroupFamily

/-! ### Canonical identity predicate -/

namespace FullDecodablePairingGroupFamily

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

/-! ### Word encodings of `BB1` keys and ciphertexts -/

/-- A `BB1` master public key `(g₁₀, g₁₁, h₀, h₁, e₁₂)`: the words of two `G₀` elements, two `G₁`
elements and a `GT` element in this order, each but the last framed. -/
abbrev bb1EncMPK : List Bool × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits (encProd encBits (encProd encBits encBits)))

/-- The total decoder of `bb1EncMPK`. -/
abbrev bb1DecMPK : Decoder bb1EncMPK :=
  Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)))

/-- A `BB1` master secret key `(msk₀, g₁₀, h₀)`: the words of three `G₀` elements, the first two
framed. -/
abbrev bb1EncMSK : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- The total decoder of `bb1EncMSK`. -/
abbrev bb1DecMSK : Decoder bb1EncMSK := Decoder.bits.pair (Decoder.bits.pair Decoder.bits)

/-- A `BB1` identity key `(d₀, d₁)`: the words of two `G₀` elements, the first framed. -/
abbrev bb1EncSK : List Bool × List Bool ↪ List Bool := encProd encBits encBits

/-- The total decoder of `bb1EncSK`. -/
abbrev bb1DecSK : Decoder bb1EncSK := Decoder.bits.pair Decoder.bits

/-- A `BB1` ciphertext `(c₀, c₁, c₂)`: the word of a `GT` element followed by the words of two
`G₁` elements, the first two framed. -/
abbrev bb1EncCT : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- The total decoder of `bb1EncCT`. -/
abbrev bb1DecCT : Decoder bb1EncCT := Decoder.bits.pair (Decoder.bits.pair Decoder.bits)

/-! ### Word-level Boneh–Boyen (`BB1`) scheme algorithms

Each randomized algorithm is written once, as a function of its exponents (`bb1SetupWords`,
`bb1KeyGenWords`, `bb1EncryptWords`) run with exponents drawn by a sampler `samp`
(`bb1SetupWith`, `bb1KeyGenWith`, `bb1EncryptWith`). The scheme draws them with `sampleExp`; the
security proof also runs the same algorithms with `uniformExp`. -/

variable (P : FullDecodablePairingGroupFamily)

/-- The `BB1` master key pair `(mpk, msk)` with exponents `α`, `β`, `δ`:
`mpk = (α • g₀, α • g₁, δ • g₀, δ • g₁, e(β • g₀, α • g₁))` and
`msk = ((α * β) • g₀, α • g₀, δ • g₀)`. -/
@[expose] def bb1SetupWords (d : P.G₀.Desc) (α β δ : ℕ) : List Bool × List Bool :=
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let g₁W := P.G₁.encode d (P.G₁.generator d)
  let g₁₀W := P.G₀.smul (d, α, g₀W)
  let g₁₁W := P.G₁.smul (d, α, g₁W)
  let h₀W := P.G₀.smul (d, δ, g₀W)
  let h₁W := P.G₁.smul (d, δ, g₁W)
  let e₁₂W := P.pairEncoded (d, P.G₀.smul (d, β, g₀W), g₁₁W)
  let msk₀W := P.G₀.smul (d, β, g₁₀W)
  (bb1EncMPK (g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W), bb1EncMSK (msk₀W, g₁₀W, h₀W))

/-- `BB1` master key generation with the three exponents drawn by `samp`. -/
@[expose] noncomputable def bb1SetupWith (samp : ProbComp ℕ) (d : P.G₀.Desc) :
    ProbComp (List Bool × List Bool) := do
  let α ← samp
  let β ← samp
  let δ ← samp
  return P.bb1SetupWords d α β δ

/-- Word-level `BB1` master key generation at security parameter `n` and group parameters `d`. -/
@[expose] noncomputable def bb1WordSetup (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (List Bool × List Bool) :=
  P.bb1SetupWith (P.G₀.sampleExp n d) d

/-- The inputs `BB1` key extraction accepts: `idW` is a canonical identity word and `mskW` is the
`bb1EncMSK` encoding of three `G₀` elements. -/
@[expose] def bb1KeyGenOk (d : P.G₀.Desc) (mskW idW : List Bool) : Bool :=
  let (msk₀W, g₁₀W, h₀W) := bb1DecMSK.decode mskW
  bb1IsValidId P.toPairingGroupFamily d idW && mskW == bb1EncMSK (msk₀W, g₁₀W, h₀W) &&
    P.isElem₀ (d, msk₀W) && P.isElem₀ (d, g₁₀W) && P.isElem₀ (d, h₀W)

/-- The `BB1` identity key `(msk₀ + r • (id • g₁₀ + h₀), r • g₀)` of the identity word `idW` under
the master secret key word `mskW`, with exponent `r`. -/
@[expose] def bb1KeyGenWords (d : P.G₀.Desc) (mskW idW : List Bool) (r : ℕ) : List Bool :=
  let (msk₀W, g₁₀W, h₀W) := bb1DecMSK.decode mskW
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let d₀W := P.G₀.add (d, msk₀W,
    P.G₀.smul (d, r, P.G₀.add (d, P.G₀.smul (d, ofBits idW, g₁₀W), h₀W)))
  let d₁W := P.G₀.smul (d, r, g₀W)
  bb1EncSK (d₀W, d₁W)

/-- `BB1` key extraction with the exponent drawn by `samp`: malformed master keys and
non-canonical identity words are rejected by returning `[]`. -/
@[expose] noncomputable def bb1KeyGenWith (samp : ProbComp ℕ) (d : P.G₀.Desc)
    (mskW idW : List Bool) : ProbComp (List Bool) :=
  if P.bb1KeyGenOk d mskW idW then do
    let r ← samp
    return P.bb1KeyGenWords d mskW idW r
  else
    return []

/-- Word-level `BB1` key extraction: rejects malformed master keys and non-canonical identity words
by returning `[]`. -/
@[expose] noncomputable def bb1WordKeyGen (n : ℕ) (d : P.G₀.Desc) (mskW idW : List Bool) :
    ProbComp (List Bool) :=
  P.bb1KeyGenWith (P.G₀.sampleExp n d) d mskW idW

/-- The inputs `BB1` encryption accepts: `idW` is a canonical identity word, `mW` is the word of a
`GT` element, and `mpkW` is the `bb1EncMPK` encoding of elements of the right groups. -/
@[expose] def bb1EncryptOk (d : P.G₀.Desc) (mpkW idW mW : List Bool) : Bool :=
  let (g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W) := bb1DecMPK.decode mpkW
  bb1IsValidId P.toPairingGroupFamily d idW && P.isElemT (d, mW) &&
    mpkW == bb1EncMPK (g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W) && P.isElem₀ (d, g₁₀W) &&
    P.isElem₁ (d, g₁₁W) && P.isElem₀ (d, h₀W) && P.isElem₁ (d, h₁W) && P.isElemT (d, e₁₂W)

/-- The `BB1` ciphertext `(m + s • e₁₂, s • g₁, s • (id • g₁₁ + h₁))` of the plaintext word `mW`
for the identity word `idW` under the master public key word `mpkW`, with exponent `s`. -/
@[expose] def bb1EncryptWords (d : P.G₀.Desc) (mpkW idW mW : List Bool) (s : ℕ) : List Bool :=
  let (_, g₁₁W, _, h₁W, e₁₂W) := bb1DecMPK.decode mpkW
  let g₁W := P.G₁.encode d (P.G₁.generator d)
  let c₀W := P.GT.add (d, mW, P.GT.smul (d, s, e₁₂W))
  let c₁W := P.G₁.smul (d, s, g₁W)
  let c₂W := P.G₁.smul (d, s, P.G₁.add (d, P.G₁.smul (d, ofBits idW, g₁₁W), h₁W))
  bb1EncCT (c₀W, c₁W, c₂W)

/-- `BB1` encryption with the exponent drawn by `samp`: rejected inputs yield `[]`. -/
@[expose] noncomputable def bb1EncryptWith (samp : ProbComp ℕ) (d : P.G₀.Desc)
    (mpkW idW mW : List Bool) : ProbComp (List Bool) :=
  if P.bb1EncryptOk d mpkW idW mW then do
    let s ← samp
    return P.bb1EncryptWords d mpkW idW mW s
  else
    return []

/-- Word-level `BB1` encryption: validates the master public key, identity word, and target-group
plaintext word before sampling encryption randomness `s`. -/
@[expose] noncomputable def bb1WordEncrypt (n : ℕ) (d : P.G₀.Desc) (mpkW idW mW : List Bool) :
    ProbComp (List Bool) :=
  P.bb1EncryptWith (P.G₀.sampleExp n d) d mpkW idW mW

/-- Word-level `BB1` decryption: verifies canonical encodings on both `skW` and `ctW`, then
evaluates `c₀ - e(d₀, c₁) + e(d₁, c₂)` in `GT`. -/
@[expose] def bb1WordDecrypt (d : P.G₀.Desc) (skW ctW : List Bool) : Option (List Bool) :=
  let (d₀W, d₁W) := bb1DecSK.decode skW
  let (c₀W, c₁W, c₂W) := bb1DecCT.decode ctW
  if skW == bb1EncSK (d₀W, d₁W) && ctW == bb1EncCT (c₀W, c₁W, c₂W) &&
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
  simp only [bb1WordSetup, bb1SetupWith, bb1SetupWords, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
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
  rw [hmsk₀, hg₁₀, hh₀] at hsk
  simp only [bb1WordKeyGen, bb1KeyGenWith, bb1KeyGenOk, bb1KeyGenWords, bb1DecMSK.decode_enc,
    hid, beq_self_eq_true, DecodablePairingGroupFamily.isElem₀_encode, Bool.and_self,
    ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hsk
  obtain ⟨r, _, rfl⟩ := hsk
  rw [he₁₂, hg₁₀, hg₁₁, hh₀, hh₁] at hct
  simp only [bb1WordEncrypt, bb1EncryptWith, bb1EncryptOk, bb1EncryptWords,
    bb1DecMPK.decode_enc, hid, isElemT_encode, beq_self_eq_true,
    DecodablePairingGroupFamily.isElem₀_encode, isElem₁_encode, Bool.and_self, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hct
  obtain ⟨s, _, rfl⟩ := hct
  rw [bb1WordDecrypt]
  simp only [bb1DecSK.decode_enc, bb1DecCT.decode_enc, beq_self_eq_true,
    P.G₀.smul_encode, P.G₀.add_encode, P.G₁.smul_encode, P.G₁.add_encode, P.GT.smul_encode,
    P.GT.add_encode, DecodablePairingGroupFamily.isElem₀_encode, isElem₁_encode, isElemT_encode,
    Bool.and_self, ↓reduceIte,
    P.pairEncoded_encode, ZMod.natCast_self_sub_one, neg_one_smul, ← sub_eq_add_neg,
    Option.some.injEq]
  congr 1
  exact P.toPairingGroupFamily.bb1_decrypt_cancel d α β δ r s (ofBits idW) m

/-! ### Efficiency certificates for word-level `BB1` algorithms -/

private theorem computableInPolyTime_bb1SetupWords {γ : Type} {enc : γ ↪ List Bool}
    {d : γ → P.G₀.Desc} {α β δ : γ → ℕ} (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hα : ComputableInPolyTime α enc encNat) (hβ : ComputableInPolyTime β enc encNat)
    (hδ : ComputableInPolyTime δ enc encNat) :
    ComputableInPolyTime (fun a => P.bb1SetupWords (d a) (α a) (β a) (δ a)) enc
      (encProd encBits encBits) := by
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
  have hg₁ := P.G₁.computableInPolyTime_encode_generator hd
  have hg₁₀ := P.G₀.computableInPolyTime_smul_comp hd hα hg₀
  have hg₁₁ := P.G₁.computableInPolyTime_smul.comp (hd.prod (hα.prod hg₁))
  have hh₀ := P.G₀.computableInPolyTime_smul_comp hd hδ hg₀
  have hh₁ := P.G₁.computableInPolyTime_smul.comp (hd.prod (hδ.prod hg₁))
  have he₁₂ := P.computableInPolyTime_pairEncoded.comp
    (hd.prod ((P.G₀.computableInPolyTime_smul_comp hd hβ hg₀).prod hg₁₁))
  have hmsk₀ := P.G₀.computableInPolyTime_smul_comp hd hβ hg₁₀
  have hmpk :=
    (hg₁₀.prod (hg₁₁.prod (hh₀.prod (hh₁.prod he₁₂)))).of_enc_eq fun _ => encBits_apply _
  have hmsk := (hmsk₀.prod (hg₁₀.prod hh₀)).of_enc_eq fun _ => encBits_apply _
  exact hmpk.prod hmsk

/-- `bb1WordSetup` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_bb1WordSetup :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits)
      (fun x => P.bb1WordSetup x.1 x.2) := by
  let hs {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {d : γ → P.G₀.Desc}
      (hn : ComputableInPolyTime n enc encUnary)
      (hd : ComputableInPolyTime d enc P.G₀.encDesc) := P.G₀.isPPTOn_sampleExp hn hd
  exact (hs (by fun_prop) (by fun_prop)).bind_with
    ((hs (by fun_prop) (by fun_prop)).bind_with
      ((hs (by fun_prop) (by fun_prop)).bind_with
        (P.computableInPolyTime_bb1SetupWords (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop)).isPPTOn))

private theorem computableInPolyTime_bb1KeyGenOk {γ : Type} {enc : γ ↪ List Bool}
    {d : γ → P.G₀.Desc} {mskW idW : γ → List Bool}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc) (hmsk : ComputableInPolyTime mskW enc encBits)
    (hid : ComputableInPolyTime idW enc encBits) :
    ComputableInPolyTime (fun a => P.bb1KeyGenOk (d a) (mskW a) (idW a)) enc encBool := by
  have hdec := bb1DecMSK.computableInPolyTime.comp hmsk
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (computableInPolyTime_bb1IsValidId P.toPairingGroupFamily hd hid)
      (hmsk.beq (hdec.of_enc_eq fun _ => encBits_apply _)))
      (P.computableInPolyTime_isElem₀_app hd hdec.fst'))
      (P.computableInPolyTime_isElem₀_app hd hdec.snd'.fst'))
      (P.computableInPolyTime_isElem₀_app hd hdec.snd'.snd')

private theorem computableInPolyTime_bb1KeyGenWords {γ : Type} {enc : γ ↪ List Bool}
    {d : γ → P.G₀.Desc} {mskW idW : γ → List Bool} {r : γ → ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc) (hmsk : ComputableInPolyTime mskW enc encBits)
    (hid : ComputableInPolyTime idW enc encBits) (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a => P.bb1KeyGenWords (d a) (mskW a) (idW a) (r a)) enc encBits := by
  have hdec := bb1DecMSK.computableInPolyTime.comp hmsk
  have hidN := Decoder.nat.computableInPolyTime.comp hid
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
  have hd₀ := P.G₀.computableInPolyTime_add_comp hd hdec.fst'
    (P.G₀.computableInPolyTime_smul_comp hd hr
      (P.G₀.computableInPolyTime_add_comp hd
        (P.G₀.computableInPolyTime_smul_comp hd hidN hdec.snd'.fst') hdec.snd'.snd'))
  have hd₁ := P.G₀.computableInPolyTime_smul_comp hd hr hg₀
  exact (hd₀.prod hd₁).of_enc_eq fun _ => encBits_apply _

/-- `bb1WordKeyGen` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_bb1WordKeyGen :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))) encBits
      (fun x => P.bb1WordKeyGen x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  IsPPTOn.cond (P.computableInPolyTime_bb1KeyGenOk (by fun_prop) (by fun_prop) (by fun_prop))
    ((P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).bind_with
      (P.computableInPolyTime_bb1KeyGenWords (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)).isPPTOn)
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn

private theorem computableInPolyTime_bb1EncryptOk {γ : Type} {enc : γ ↪ List Bool}
    {d : γ → P.G₀.Desc} {mpkW idW mW : γ → List Bool}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc) (hmpk : ComputableInPolyTime mpkW enc encBits)
    (hid : ComputableInPolyTime idW enc encBits) (hm : ComputableInPolyTime mW enc encBits) :
    ComputableInPolyTime (fun a => P.bb1EncryptOk (d a) (mpkW a) (idW a) (mW a)) enc encBool := by
  have hdec := bb1DecMPK.computableInPolyTime.comp hmpk
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (computableInPolyTime_bb1IsValidId P.toPairingGroupFamily hd hid)
      (P.computableInPolyTime_isElemT_app hd hm))
      (hmpk.beq (hdec.of_enc_eq fun _ => encBits_apply _)))
      (P.computableInPolyTime_isElem₀_app hd hdec.fst'))
      (P.computableInPolyTime_isElem₁_app hd hdec.snd'.fst'))
      (P.computableInPolyTime_isElem₀_app hd hdec.snd'.snd'.fst'))
      (P.computableInPolyTime_isElem₁_app hd hdec.snd'.snd'.snd'.fst'))
      (P.computableInPolyTime_isElemT_app hd hdec.snd'.snd'.snd'.snd')

private theorem computableInPolyTime_bb1EncryptWords {γ : Type} {enc : γ ↪ List Bool}
    {d : γ → P.G₀.Desc} {mpkW idW mW : γ → List Bool} {s : γ → ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc) (hmpk : ComputableInPolyTime mpkW enc encBits)
    (hid : ComputableInPolyTime idW enc encBits) (hm : ComputableInPolyTime mW enc encBits)
    (hs : ComputableInPolyTime s enc encNat) :
    ComputableInPolyTime (fun a => P.bb1EncryptWords (d a) (mpkW a) (idW a) (mW a) (s a)) enc
      encBits := by
  have hdec := bb1DecMPK.computableInPolyTime.comp hmpk
  have hidN := Decoder.nat.computableInPolyTime.comp hid
  have hg₁ := P.G₁.computableInPolyTime_encode_generator hd
  have hc₀ := P.GT.computableInPolyTime_add.comp (hd.prod (hm.prod
    (P.GT.computableInPolyTime_smul.comp (hd.prod (hs.prod hdec.snd'.snd'.snd'.snd')))))
  have hc₁ := P.G₁.computableInPolyTime_smul.comp (hd.prod (hs.prod hg₁))
  have hc₂ := P.G₁.computableInPolyTime_smul.comp (hd.prod (hs.prod
    (P.G₁.computableInPolyTime_add.comp (hd.prod
      ((P.G₁.computableInPolyTime_smul.comp (hd.prod (hidN.prod hdec.snd'.fst'))).prod
        hdec.snd'.snd'.snd'.fst')))))
  exact (hc₀.prod (hc₁.prod hc₂)).of_enc_eq fun _ => encBits_apply _

/-- `bb1WordEncrypt` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_bb1WordEncrypt :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      encBits
      (fun x => P.bb1WordEncrypt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  IsPPTOn.cond
    (P.computableInPolyTime_bb1EncryptOk (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    ((P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).bind_with
      (P.computableInPolyTime_bb1EncryptWords (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop)).isPPTOn)
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn

/-- `bb1WordDecrypt` is computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_bb1WordDecrypt :
    ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool =>
        P.bb1WordDecrypt x.1 x.2.1 x.2.2)
      (encProd P.G₀.encDesc (encProd encBits encBits)) (encSilentOption encBits) := by
  let E := encProd P.G₀.encDesc (encProd encBits encBits)
  have hd : ComputableInPolyTime (fun x : _ => x.1) E P.G₀.encDesc := by fun_prop
  have hskW : ComputableInPolyTime (fun x : _ => x.2.1) E encBits := by fun_prop
  have hctW : ComputableInPolyTime (fun x : _ => x.2.2) E encBits := by fun_prop
  have hsk := bb1DecSK.computableInPolyTime.comp hskW
  have hct := bb1DecCT.computableInPolyTime.comp hctW
  have hcond : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool =>
      x.2.1 == bb1EncSK (bb1DecSK.decode x.2.1) && x.2.2 == bb1EncCT (bb1DecCT.decode x.2.2) &&
        P.isElem₀ (x.1, (bb1DecSK.decode x.2.1).1) &&
        P.isElem₀ (x.1, (bb1DecSK.decode x.2.1).2) &&
        P.isElemT (x.1, (bb1DecCT.decode x.2.2).1) &&
        P.isElem₁ (x.1, (bb1DecCT.decode x.2.2).2.1) &&
        P.isElem₁ (x.1, (bb1DecCT.decode x.2.2).2.2)) E encBool :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
        (hskW.beq (hsk.of_enc_eq fun _ => encBits_apply _))
        (hctW.beq (hct.of_enc_eq fun _ => encBits_apply _)))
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
