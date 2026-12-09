/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Boneh–Boyen (`BB1`) Word-Level Selective-ID Identity-Based Encryption Scheme

This module formalizes, over words, the selective-ID identity-based encryption scheme of Boneh and
Boyen ([BonehBoyen2011], Section 4.1) at hierarchy depth `1`: the scheme `bb1WordIBE` (whose
master public key `BB1MPK` / `bb1EncMPK` omits the group description `d`). Completeness
`bb1WordScheme_correct` and uniform strict-PPT / polynomial-time certificates for all four scheme
algorithms are proved here. Selective-ID security ([BonehBoyen2011], Theorem 4.1, Section 4.2),
general-`ℓ` HIBE, and the hybrid `E_BB` construction ([BonehShoup2023], Section 15.6.3.4) remain
open in `#5293` and `#5739`.

The source uses an asymmetric pairing `e : G × Ĝ → Gt`. `Cslib.Crypto.PairingGroupFamily` provides
`e : G₀ × G₁ → GT` of prime order `q = G₀.order d`, and the scheme takes `G₀` for the source's `Ĝ`
and `G₁` for its `G`:

* The master public key `BB1MPK` stores `(g₁₀, g₁₁, h₀, h₁, e₁₂)` where `g₁₀ = α • g₀`,
  `g₁₁ = α • g₁`, `h₀ = δ • g₀`, `h₁ = δ • g₁`, and `e₁₂ = e(β • g₀, g₁₁) = (α * β) • gT`: both
  copies of the source's `g₁` and `h`, and its `v = e(g, ĝ)^{αβ}`.
* The master secret key `BB1MSK` stores `(msk₀, g₁₀, h₀) = ((α * β) • g₀, α • g₀, δ • g₀)`: the
  source's master key `ĝ^{αβ}`, followed by the two public elements that key extraction uses.
* Key extraction for `id : ZMod q` draws `r` and outputs
  `BB1SK = (d₀, d₁) = (msk₀ + r • (id • g₁₀ + h₀), r • g₀) ∈ G₀ × G₀`.
* Encryption of a target-group element `m ∈ GT` to `id : ZMod q` draws `s` and outputs
  `BB1CT = (c₀, c₁, c₂) = (m + s • e₁₂, s • g₁, s • (id • g₁₁ + h₁)) ∈ GT × G₁ × G₁`.
* Decryption computes `c₀ - e(d₀, c₁) + e(d₁, c₂) = m`.

For the word-level `WordIBE (List Bool)` scheme (`bb1WordIBE`), `FullDecodablePairingGroupFamily`
(defined in `CslibFrontier.Crypto.Computational.Pairing.Decodable`, extending
`BiDecodablePairingGroupFamily` with target-group decodability) provides canonical polynomial-time
decodability for `G₀`, `G₁`, and `GT`. Identities are canonical binary naturals `< q`, so two
distinct valid identity words never collide modulo `q`, and malformed identities, non-canonical
group encodings, or untagged tuples are rejected explicitly.

Each randomized algorithm is one function of its exponents (`bb1SetupWords`, `bb1KeyGenWords`,
`bb1EncryptWords`) run with exponents drawn by a sampler `samp` (`bb1SetupWith`, `bb1KeyGenWith`,
`bb1EncryptWith`). The scheme instantiates `samp` with `PrimeOrderGroupFamily.sampleExp`.

## Main definitions

* `Cslib.Crypto.FullDecodablePairingGroupFamily.BB1MPK`, `.bb1EncMPK`, `.bb1DecMPK`, `.BB1MSK`,
  `.bb1EncMSK`, `.bb1DecMSK`, `.BB1SK`, `.bb1EncSK`, `.bb1DecSK`, `.BB1CT`, `.bb1EncCT`,
  `.bb1DecCT`: named key/ciphertext records, `enc_structure` word encodings, and total decoders.
* `Cslib.Crypto.FullDecodablePairingGroupFamily.bb1SetupWith`, `.bb1KeyGenWith`,
  `.bb1EncryptWith`: the randomized algorithms parameterized by an exponent sampler.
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
  Oracles*][BonehBoyen2011], Section 4.1 (construction).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.6.3.4 (pp. 651–652; related hybrid construction).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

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
  realize_ppt

/-! ### Word-level records, `enc_structure` encodings, and decoders -/

/-- Word-level `BB1` master public key `(g₁₀, g₁₁, h₀, h₁, e₁₂)`: two `G₀` words, two `G₁` words,
and one `GT` word. -/
structure BB1MPK where
  /-- Encoded `g₁₀ = α • g₀ ∈ G₀`. -/
  g₁₀ : List Bool
  /-- Encoded `g₁₁ = α • g₁ ∈ G₁`. -/
  g₁₁ : List Bool
  /-- Encoded `h₀ = δ • g₀ ∈ G₀`. -/
  h₀ : List Bool
  /-- Encoded `h₁ = δ • g₁ ∈ G₁`. -/
  h₁ : List Bool
  /-- Encoded `e₁₂ = e(β • g₀, α • g₁) ∈ GT`. -/
  e₁₂ : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `BB1MPK` as `(g₁₀, g₁₁, h₀, h₁, e₁₂)`. -/
enc_structure bb1EncMPK : BB1MPK where
  g₁₀ : encBits, g₁₁ : encBits, h₀ : encBits, h₁ : encBits, e₁₂ : encBits

/-- Total polynomial-time decoder of `bb1EncMPK`. -/
@[expose] def bb1DecMPK : Decoder bb1EncMPK :=
  (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair
    (Decoder.bits.pair Decoder.bits)))).map
    (fun (g₁₀, g₁₁, h₀, h₁, e₁₂) => ⟨g₁₀, g₁₁, h₀, h₁, e₁₂⟩)
    (fun k => (k.g₁₀, k.g₁₁, k.h₀, k.h₁, k.e₁₂))
    (fun _ => rfl)
    (fun (g₁₀, g₁₁, h₀, h₁, e₁₂) => (bb1EncMPK_apply ⟨g₁₀, g₁₁, h₀, h₁, e₁₂⟩).symm)

/-- Word-level `BB1` master secret key `(msk₀, g₁₀, h₀)`: three `G₀` words. -/
structure BB1MSK where
  /-- Encoded `msk₀ = (α * β) • g₀ ∈ G₀`. -/
  msk₀ : List Bool
  /-- Encoded `g₁₀ = α • g₀ ∈ G₀`. -/
  g₁₀ : List Bool
  /-- Encoded `h₀ = δ • g₀ ∈ G₀`. -/
  h₀ : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `BB1MSK` as `(msk₀, g₁₀, h₀)`. -/
enc_structure bb1EncMSK : BB1MSK where
  msk₀ : encBits, g₁₀ : encBits, h₀ : encBits

/-- Total polynomial-time decoder of `bb1EncMSK`. -/
@[expose] def bb1DecMSK : Decoder bb1EncMSK :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).map
    (fun (msk₀, g₁₀, h₀) => ⟨msk₀, g₁₀, h₀⟩)
    (fun k => (k.msk₀, k.g₁₀, k.h₀))
    (fun _ => rfl)
    (fun (msk₀, g₁₀, h₀) => (bb1EncMSK_apply ⟨msk₀, g₁₀, h₀⟩).symm)

/-- Word-level `BB1` identity secret key `(d₀, d₁)`: two `G₀` words. -/
structure BB1SK where
  /-- Encoded `d₀ = msk₀ + r • (id • g₁₀ + h₀) ∈ G₀`. -/
  d₀ : List Bool
  /-- Encoded `d₁ = r • g₀ ∈ G₀`. -/
  d₁ : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `BB1SK` as `(d₀, d₁)`. -/
enc_structure bb1EncSK : BB1SK where
  d₀ : encBits, d₁ : encBits

/-- Total polynomial-time decoder of `bb1EncSK`. -/
@[expose] def bb1DecSK : Decoder bb1EncSK :=
  (Decoder.bits.pair Decoder.bits).map
    (fun (d₀, d₁) => ⟨d₀, d₁⟩)
    (fun k => (k.d₀, k.d₁))
    (fun _ => rfl)
    (fun (d₀, d₁) => (bb1EncSK_apply ⟨d₀, d₁⟩).symm)

/-- Word-level `BB1` ciphertext `(c₀, c₁, c₂)`: one `GT` word followed by two `G₁` words. -/
structure BB1CT where
  /-- Encoded `c₀ = m + s • e₁₂ ∈ GT`. -/
  c₀ : List Bool
  /-- Encoded `c₁ = s • g₁ ∈ G₁`. -/
  c₁ : List Bool
  /-- Encoded `c₂ = s • (id • g₁₁ + h₁) ∈ G₁`. -/
  c₂ : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `BB1CT` as `(c₀, c₁, c₂)`. -/
enc_structure bb1EncCT : BB1CT where
  c₀ : encBits, c₁ : encBits, c₂ : encBits

/-- Total polynomial-time decoder of `bb1EncCT`. -/
@[expose] def bb1DecCT : Decoder bb1EncCT :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).map
    (fun (c₀, c₁, c₂) => ⟨c₀, c₁, c₂⟩)
    (fun k => (k.c₀, k.c₁, k.c₂))
    (fun _ => rfl)
    (fun (c₀, c₁, c₂) => (bb1EncCT_apply ⟨c₀, c₁, c₂⟩).symm)

/-! ### Word-level Boneh–Boyen (`BB1`) scheme algorithms

Each randomized algorithm is written once, as a function of its exponents (`bb1SetupWords`,
`bb1KeyGenWords`, `bb1EncryptWords`) run with exponents drawn by a sampler `samp`
(`bb1SetupWith`, `bb1KeyGenWith`, `bb1EncryptWith`). The scheme draws them with `sampleExp`. -/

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
  (bb1EncMPK ⟨g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W⟩, bb1EncMSK ⟨msk₀W, g₁₀W, h₀W⟩)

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
  let msk := bb1DecMSK.decode mskW
  bb1IsValidId P.toPairingGroupFamily d idW && mskW == bb1EncMSK msk &&
    P.isElem₀ (d, msk.msk₀) && P.isElem₀ (d, msk.g₁₀) && P.isElem₀ (d, msk.h₀)

/-- The `BB1` identity key `(msk₀ + r • (id • g₁₀ + h₀), r • g₀)` of the identity word `idW` under
the master secret key word `mskW`, with exponent `r`. -/
@[expose] def bb1KeyGenWords (d : P.G₀.Desc) (mskW idW : List Bool) (r : ℕ) : List Bool :=
  let msk := bb1DecMSK.decode mskW
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let d₀W := P.G₀.add (d, msk.msk₀,
    P.G₀.smul (d, r, P.G₀.add (d, P.G₀.smul (d, ofBits idW, msk.g₁₀), msk.h₀)))
  let d₁W := P.G₀.smul (d, r, g₀W)
  bb1EncSK ⟨d₀W, d₁W⟩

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
  let mpk := bb1DecMPK.decode mpkW
  bb1IsValidId P.toPairingGroupFamily d idW && P.isElemT (d, mW) &&
    mpkW == bb1EncMPK mpk && P.isElem₀ (d, mpk.g₁₀) &&
    P.isElem₁ (d, mpk.g₁₁) && P.isElem₀ (d, mpk.h₀) && P.isElem₁ (d, mpk.h₁) &&
    P.isElemT (d, mpk.e₁₂)

/-- The `BB1` ciphertext `(m + s • e₁₂, s • g₁, s • (id • g₁₁ + h₁))` of the plaintext word `mW`
for the identity word `idW` under the master public key word `mpkW`, with exponent `s`. -/
@[expose] def bb1EncryptWords (d : P.G₀.Desc) (mpkW idW mW : List Bool) (s : ℕ) : List Bool :=
  let mpk := bb1DecMPK.decode mpkW
  let g₁W := P.G₁.encode d (P.G₁.generator d)
  let c₀W := P.GT.add (d, mW, P.GT.smul (d, s, mpk.e₁₂))
  let c₁W := P.G₁.smul (d, s, g₁W)
  let c₂W := P.G₁.smul (d, s, P.G₁.add (d, P.G₁.smul (d, ofBits idW, mpk.g₁₁), mpk.h₁))
  bb1EncCT ⟨c₀W, c₁W, c₂W⟩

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
  let sk := bb1DecSK.decode skW
  let ct := bb1DecCT.decode ctW
  if skW == bb1EncSK sk && ctW == bb1EncCT ct &&
      P.isElem₀ (d, sk.d₀) && P.isElem₀ (d, sk.d₁) &&
      P.isElemT (d, ct.c₀) && P.isElem₁ (d, ct.c₁) && P.isElem₁ (d, ct.c₂) then
    let e₀ := P.pairEncoded (d, sk.d₀, ct.c₁)
    let e₁ := P.pairEncoded (d, sk.d₁, ct.c₂)
    let negE₀ := P.GT.smul (d, P.G₀.order d - 1, e₀)
    some (P.GT.add (d, P.GT.add (d, ct.c₀, negE₀), e₁))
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
  simp only [bb1WordSetup, bb1SetupWith, bb1SetupWords] at hkeys
  supp_cases hkeys with ⟨α, _, β, _, δ, _, rfl, rfl⟩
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
    ↓reduceIte] at hsk
  supp_cases hsk with ⟨r, _, rfl⟩
  rw [he₁₂, hg₁₀, hg₁₁, hh₀, hh₁] at hct
  simp only [bb1WordEncrypt, bb1EncryptWith, bb1EncryptOk, bb1EncryptWords,
    bb1DecMPK.decode_enc, hid, isElemT_encode, beq_self_eq_true,
    DecodablePairingGroupFamily.isElem₀_encode, BiDecodablePairingGroupFamily.isElem₁_encode,
    Bool.and_self, ↓reduceIte] at hct
  supp_cases hct with ⟨s, _, rfl⟩
  rw [bb1WordDecrypt]
  simp only [bb1DecSK.decode_enc, bb1DecCT.decode_enc, beq_self_eq_true,
    P.G₀.smul_encode, P.G₀.add_encode, P.G₁.smul_encode, P.G₁.add_encode, P.GT.smul_encode,
    P.GT.add_encode, DecodablePairingGroupFamily.isElem₀_encode,
    BiDecodablePairingGroupFamily.isElem₁_encode, isElemT_encode, Bool.and_self, ↓reduceIte,
    P.pairEncoded_encode, ZMod.natCast_self_sub_one, neg_one_smul, ← sub_eq_add_neg,
    Option.some.injEq]
  congr 1
  exact P.toPairingGroupFamily.bb1_decrypt_cancel d α β δ r s (ofBits idW) m

/-! ### Efficiency certificates for word-level `BB1` algorithms -/

/-- `bb1WordSetup` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_bb1WordSetup :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits)
      (fun x => P.bb1WordSetup x.1 x.2) := by
  unfold bb1WordSetup bb1SetupWith bb1SetupWords
  realize_ppt

/-- `bb1WordKeyGen` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_bb1WordKeyGen :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))) encBits
      (fun x => P.bb1WordKeyGen x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have := bb1DecMSK.computableInPolyTime
  unfold bb1WordKeyGen bb1KeyGenWith bb1KeyGenOk bb1KeyGenWords
  realize_ppt

/-- `bb1WordEncrypt` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_bb1WordEncrypt :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      encBits
      (fun x => P.bb1WordEncrypt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have := bb1DecMPK.computableInPolyTime
  unfold bb1WordEncrypt bb1EncryptWith bb1EncryptOk bb1EncryptWords
  realize_ppt

/-- `bb1WordDecrypt` is computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_bb1WordDecrypt :
    ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool =>
        P.bb1WordDecrypt x.1 x.2.1 x.2.2)
      (encProd P.G₀.encDesc (encProd encBits encBits)) (encSilentOption encBits) := by
  have := bb1DecSK.computableInPolyTime
  have := bb1DecCT.computableInPolyTime
  unfold bb1WordDecrypt
  realize_ppt

end FullDecodablePairingGroupFamily

end Cslib.Crypto
