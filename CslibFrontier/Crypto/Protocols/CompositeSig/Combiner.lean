/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.HashAndSign
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Protocols.CompositeSig.Spec
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Hybrid Composite Signature Combiner and EUF-CMA Reductions (RFC 10073)

Formalizes the canonical word-level PQ/T composite signature combiner mirroring LAMPS Composite
ML-DSA ([RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), Sections 2.2, 3.1–3.3, and 9.2.1;
[RFC 10082](https://www.rfc-editor.org/rfc/rfc10082), Section 3) over two arbitrary
`Cslib.Crypto.WordSignatureScheme` components `S₁` (post-quantum) and `S₂` (traditional) and a
keyed polynomial-time pre-hash family `H`:

* **Domain-separated framing (`domainTagBits`, `framedRep`):** encodes the RFC 10073 fixed header
  `Prefix || Label || len(ctx) || ctx` as a big-endian bit string and forms
  `M' = tag ++ H hk msg`. `domainTagBits_append_digest_eq` bridges this bit representation directly
  to `Spec.messageRepresentativeFromDigest`, and `domainTagBits_append_inj` proves global
  cross-algorithm, cross-context injectivity on arbitrary digest bit strings.
* **Canonical `WordSignatureScheme` (`compositeScheme`):** independently generates component key
  pairs `(pk₁, sk₁) ← S₁.keyGen n`, `(pk₂, sk₂) ← S₂.keyGen n`, and a uniform `n`-bit hash key
  `hk ← {0, 1}^n`; signs `M'` with both components; and verifies canonical signature encoding
  together with both component verifications.
* **Hybrid EUF-CMA security (`eufCma_of_left`, `eufCma_of_right`, `eufCma_of_either`):**
  composite signing is `WordSignatureScheme.EUFCMA` if *either* `S₁.EUFCMA` *or* `S₂.EUFCMA` holds
  together with `CollisionResistant H` (RFC 10073, Section 9.2.1), via explicit uniform strict
  oracle-PPT reductions `leftForger` and `rightForger` and collision extractor `eufCollisionFinder`
  with tight loss factor `1`.
* **Typed ROM combiner bridge (`compositeROMScheme`, `compositeROMScheme_correct`):** pairs two
  `ROMSignature.Scheme` components (such as `SigmaProtocol.schnorrROMScheme`, [Schnorr1991]) over a
  shared random oracle with preserved completeness.

## Main definitions

* `Cslib.Crypto.CompositeSig.CompositePK`, `CompositeSK`, `CompositeSigVal` and their
  `dec_structure` codecs `encCompositePK`/`compositePKDecoder`,
  `encCompositeSK`/`compositeSKDecoder`, `encCompositeSig`/`compositeSigDecoder`.
* `Cslib.Crypto.CompositeSig.domainTagBits`, `Cslib.Crypto.CompositeSig.framedRep`: RFC 10073
  domain-tag bit framing and composite message representative.
* `Cslib.Crypto.CompositeSig.compositeKeyGen`, `compositeSign`, `compositeVerify`,
  `compositeScheme`: canonical `WordSignatureScheme` composite combiner.
* `Cslib.Crypto.CompositeSig.leftForger`, `rightForger`, `eufCollisionFinder`: explicit PPT
  reductions to `S₁`, `S₂`, and `H`.
* `Cslib.Crypto.CompositeSig.compositeROMScheme`: typed ROM signature combiner pairing two
  `ROMSignature.Scheme` components over a shared random oracle.

## Main results

* `Cslib.Crypto.CompositeSig.domainTagBits_append_digest_eq`,
  `Cslib.Crypto.CompositeSig.domainTagBits_append_inj`: bit-exact bridge to L1 RFC 10073 byte
  framing and cross-algorithm injectivity.
* `Cslib.Crypto.CompositeSig.succProbability_eufCmaGame_le_left`,
  `Cslib.Crypto.CompositeSig.succProbability_eufCmaGame_le_right`: tight loss-1 concrete EUF-CMA
  reduction bounds to both component schemes plus `H`.
* `Cslib.Crypto.CompositeSig.isOraclePPT_leftForger`, `isOraclePPT_rightForger`,
  `isPPT_eufCollisionFinder`: uniform strict (oracle-)PPT efficiency witnesses.
* `Cslib.Crypto.CompositeSig.eufCma_of_left`, `eufCma_of_right`, `eufCma_of_either`: hybrid
  asymptotic EUF-CMA security theorems (RFC 10073, Section 9.2.1).
* `Cslib.Crypto.CompositeSig.compositeROMScheme_correct`: completeness for typed ROM composites.

## References

* M. Ounsworth, J. Gray, M. Pala, J. Klaußner, S. Fluhrer,
  *Composite Module-Lattice-Based Digital Signature Algorithm (ML-DSA) for Use in X.509 Public Key
  Infrastructure*, [RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), November 2026,
  Sections 2.2, 3.1–3.3, and 9.2.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 13.1 (Attack Game 13.1 and Definition 13.2).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (hash-and-sign paradigm).
-/

@[expose] public section

namespace Cslib.Crypto.CompositeSig

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Domain records and polynomial-time codecs -/

/-- Composite public key bundling the post-quantum public key, traditional public key, and
pre-hash key (corresponding to `SerializePublicKey` plus the keyed pre-hash parameter). -/
structure CompositePK where
  /-- Post-quantum component public key (e.g., ML-DSA). -/
  pqPK : List Bool
  /-- Traditional component public key (e.g., Ed25519 or Schnorr). -/
  tradPK : List Bool
  /-- Uniform public key for the keyed pre-hash family `H`. -/
  hashKey : List Bool
  deriving DecidableEq, Repr

/-- Composite secret key bundling both component signing keys and the pre-hash key. -/
structure CompositeSK where
  /-- Post-quantum component secret key. -/
  pqSK : List Bool
  /-- Traditional component secret key. -/
  tradSK : List Bool
  /-- Uniform public key for the keyed pre-hash family `H`. -/
  hashKey : List Bool
  deriving DecidableEq, Repr

/-- Composite signature value pairing the post-quantum and traditional component signatures. -/
structure CompositeSigVal where
  /-- Post-quantum component signature. -/
  pqSig : List Bool
  /-- Traditional component signature. -/
  tradSig : List Bool
  deriving DecidableEq, Repr

/-- Encoding and total polynomial-time decoder for `CompositePK`. -/
dec_structure encCompositePK compositePKDecoder : CompositePK where
  pqPK : Decoder.bits,
  tradPK : Decoder.bits,
  hashKey : Decoder.bits

/-- Encoding and total polynomial-time decoder for `CompositeSK`. -/
dec_structure encCompositeSK compositeSKDecoder : CompositeSK where
  pqSK : Decoder.bits,
  tradSK : Decoder.bits,
  hashKey : Decoder.bits

/-- Encoding and total polynomial-time decoder for `CompositeSigVal`. -/
dec_structure encCompositeSig compositeSigDecoder : CompositeSigVal where
  pqSig : Decoder.bits,
  tradSig : Decoder.bits

/-! ### Bit-level RFC 10073 domain framing -/

/-- Big-endian bit encoding of the RFC 10073 message-representative header
`Prefix || Label || len(ctx) || ctx`. -/
def domainTagBits (alg : Algorithm) (ctx : List Byte) : List Bool :=
  bytesToBitsBE (compositePrefix ++ alg.label ++ [Fin.ofNat 256 ctx.length] ++ ctx)

/-- Appending the big-endian bit serialization of two byte lists matches serializing their
concatenation. -/
theorem bytesToBitsBE_append (xs ys : List Byte) :
    bytesToBitsBE (xs ++ ys) = bytesToBitsBE xs ++ bytesToBitsBE ys := by
  induction xs with
  | nil => rfl
  | cons x tl ih => simp [bytesToBitsBE, ih, List.append_assoc]

/-- Exact bit-level bridge between `domainTagBits` and the L1 RFC 10073 byte-level
`messageRepresentativeFromDigest`. -/
theorem domainTagBits_append_digest_eq {alg : Algorithm} {ctx digest m' : List Byte}
    (h : messageRepresentativeFromDigest alg ctx digest = some m') :
    domainTagBits alg ctx ++ bytesToBitsBE digest = bytesToBitsBE m' := by
  unfold messageRepresentativeFromDigest at h
  split_ifs at h with hctx
  · injection h with hm'
    subst hm'
    rw [domainTagBits, ← bytesToBitsBE_append]

/-- **Cross-algorithm bit-level domain-separation injectivity:** for any valid contexts
(`ctx₁.length ≤ 255`, `ctx₂.length ≤ 255`) and arbitrary digest bit strings `d₁, d₂`, equal
RFC 10073 framed bit representatives determine `(alg, ctx, d)` uniquely. -/
theorem domainTagBits_append_inj {alg₁ alg₂ : Algorithm} {ctx₁ ctx₂ : List Byte}
    {d₁ d₂ : List Bool} (hc₁ : ctx₁.length ≤ 255) (hc₂ : ctx₂.length ≤ 255)
    (h : domainTagBits alg₁ ctx₁ ++ d₁ = domainTagBits alg₂ ctx₂ ++ d₂) :
    alg₁ = alg₂ ∧ ctx₁ = ctx₂ ∧ d₁ = d₂ := by
  have hsplitTag (alg : Algorithm) (ctx : List Byte) (d : List Bool) :
      domainTagBits alg ctx ++ d =
        bytesToBitsBE compositePrefix ++
          (bytesToBitsBE alg.label ++
            (bytesToBitsBE [Fin.ofNat 256 ctx.length] ++ (bytesToBitsBE ctx ++ d))) := by
    simp only [domainTagBits, bytesToBitsBE_append, List.append_assoc]
  rw [hsplitTag, hsplitTag] at h
  have h1 : bytesToBitsBE alg₁.label ++
      (bytesToBitsBE [Fin.ofNat 256 ctx₁.length] ++ (bytesToBitsBE ctx₁ ++ d₁)) =
      bytesToBitsBE alg₂.label ++
      (bytesToBitsBE [Fin.ofNat 256 ctx₂.length] ++ (bytesToBitsBE ctx₂ ++ d₂)) :=
    List.append_cancel_left h
  have halg : alg₁ = alg₂ := by
    by_contra hne
    rcases le_total alg₁.label.length alg₂.label.length with hle | hle
    · have htake := congrArg (List.take (8 * alg₁.label.length)) h1
      have hL : (bytesToBitsBE alg₁.label).length = 8 * alg₁.label.length :=
        length_bytesToBitsBE _
      have htake₂ : List.take (8 * alg₁.label.length) (bytesToBitsBE alg₂.label) =
          bytesToBitsBE (alg₂.label.take alg₁.label.length) := by
        have hsplit : alg₂.label =
            alg₂.label.take alg₁.label.length ++ alg₂.label.drop alg₁.label.length :=
          (List.take_append_drop _ _).symm
        conv_lhs => rw [hsplit, bytesToBitsBE_append]
        rw [List.take_left' (by simp [Nat.min_eq_left hle])]
      rw [List.take_left' hL, List.take_append_of_le_length (by simp [hle]), htake₂] at htake
      have hlab : alg₁.label = alg₂.label.take alg₁.label.length :=
        bytesToBitsBE_injective htake
      exact Algorithm.label_not_prefix_of_ne hne (hlab ▸ List.take_prefix _ _)
    · have htake := congrArg (List.take (8 * alg₂.label.length)) h1.symm
      have hL : (bytesToBitsBE alg₂.label).length = 8 * alg₂.label.length :=
        length_bytesToBitsBE _
      have htake₁ : List.take (8 * alg₂.label.length) (bytesToBitsBE alg₁.label) =
          bytesToBitsBE (alg₁.label.take alg₂.label.length) := by
        have hsplit : alg₁.label =
            alg₁.label.take alg₂.label.length ++ alg₁.label.drop alg₂.label.length :=
          (List.take_append_drop _ _).symm
        conv_lhs => rw [hsplit, bytesToBitsBE_append]
        rw [List.take_left' (by simp [Nat.min_eq_left hle])]
      rw [List.take_left' hL, List.take_append_of_le_length (by simp [hle]), htake₁] at htake
      have hlab : alg₂.label = alg₁.label.take alg₂.label.length :=
        bytesToBitsBE_injective htake
      exact Algorithm.label_not_prefix_of_ne (Ne.symm hne) (hlab ▸ List.take_prefix _ _)
  subst halg
  have h2 : bytesToBitsBE [Fin.ofNat 256 ctx₁.length] ++ (bytesToBitsBE ctx₁ ++ d₁) =
      bytesToBitsBE [Fin.ofNat 256 ctx₂.length] ++ (bytesToBitsBE ctx₂ ++ d₂) :=
    List.append_cancel_left h1
  obtain ⟨hbyteBits, hrest⟩ := List.append_inj h2 (by simp)
  have hbyte : [Fin.ofNat 256 ctx₁.length] = [Fin.ofNat 256 ctx₂.length] :=
    bytesToBitsBE_injective hbyteBits
  have hlen : ctx₁.length = ctx₂.length := by
    have hv := congrArg Fin.val (List.cons.inj hbyte).1
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : ctx₁.length < 256),
      Nat.mod_eq_of_lt (by omega : ctx₂.length < 256)] at hv
    exact hv
  obtain ⟨hctxBits, hd⟩ := List.append_inj hrest (by simp [hlen])
  exact ⟨rfl, bytesToBitsBE_injective hctxBits, hd⟩

/-- Bit-level RFC 10073 framed message representative `tag ++ H hk msg`. -/
def framedRep (tag : List Bool) (H : List Bool → List Bool → List Bool)
    (hk msg : List Bool) : List Bool :=
  tag ++ H hk msg

/-- Equal `framedRep` outputs under the same `tag` yield equal hash digests `H hk m₁ = H hk m₂`. -/
@[simp, scoped grind =] theorem framedRep_eq_iff (tag : List Bool)
    (H : List Bool → List Bool → List Bool) (hk m₁ m₂ : List Bool) :
    framedRep tag H hk m₁ = framedRep tag H hk m₂ ↔ H hk m₁ = H hk m₂ := by
  simp [framedRep]

/-! ### Canonical composite `WordSignatureScheme` -/

section Scheme

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- Composite key generation (RFC 10073, Section 3.1): independently generate `(pk₁, sk₁)` for
`S₁`, `(pk₂, sk₂)` for `S₂`, and a uniform `n`-bit pre-hash key `hk`. -/
noncomputable def compositeKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let (pk₁, sk₁) ← S₁.keyGen n
  let (pk₂, sk₂) ← S₂.keyGen n
  let hk ← BitString.sampleList n
  return (encCompositePK ⟨pk₁, pk₂, hk⟩, encCompositeSK ⟨sk₁, sk₂, hk⟩)

/-- Composite signing (RFC 10073, Section 3.2): decode `(sk₁, sk₂, hk)`, compute
`m' = framedRep tag H hk msg`, independently sign `m'` under `S₁` and `S₂`, and serialize
`(σ₁, σ₂)`. -/
def compositeSign (sk msg : List Bool) : ProbComp (List Bool) := do
  let skRec := compositeSKDecoder.decode sk
  let m' := framedRep tag H skRec.hashKey msg
  let σ₁ ← S₁.sign skRec.pqSK m'
  let σ₂ ← S₂.sign skRec.tradSK m'
  return encCompositeSig ⟨σ₁, σ₂⟩

/-- Composite verification (RFC 10073, Section 3.3): decode `(pk₁, pk₂, hk)` and `(σ₁, σ₂)`, check
canonical signature serialization, and verify both `S₁` and `S₂` on
`m' = framedRep tag H hk msg`. -/
def compositeVerify (pk msg sig : List Bool) : Bool :=
  let pkRec := compositePKDecoder.decode pk
  let sigRec := compositeSigDecoder.decode sig
  let m' := framedRep tag H pkRec.hashKey msg
  (sig == encCompositeSig sigRec) && S₁.verify pkRec.pqPK m' sigRec.pqSig &&
    S₂.verify pkRec.tradPK m' sigRec.tradSig

@[scoped grind =] theorem compositeSign_enc (sk₁ sk₂ hk msg : List Bool) :
    compositeSign S₁ S₂ H tag (encCompositeSK ⟨sk₁, sk₂, hk⟩) msg = (do
      let σ₁ ← S₁.sign sk₁ (framedRep tag H hk msg)
      let σ₂ ← S₂.sign sk₂ (framedRep tag H hk msg)
      return encCompositeSig ⟨σ₁, σ₂⟩) := by
  unfold compositeSign
  rw [compositeSKDecoder.decode_enc]

@[scoped grind =] theorem compositeVerify_enc (pk₁ pk₂ hk msg sig : List Bool) :
    compositeVerify S₁ S₂ H tag (encCompositePK ⟨pk₁, pk₂, hk⟩) msg sig =
      let sigRec := compositeSigDecoder.decode sig
      let m' := framedRep tag H hk msg
      (sig == encCompositeSig sigRec) && S₁.verify pk₁ m' sigRec.pqSig &&
        S₂.verify pk₂ m' sigRec.tradSig := by
  unfold compositeVerify
  rw [compositePKDecoder.decode_enc]

@[scoped grind =] theorem compositeVerify_enc_sig (pk₁ pk₂ hk msg σ₁ σ₂ : List Bool) :
    compositeVerify S₁ S₂ H tag (encCompositePK ⟨pk₁, pk₂, hk⟩) msg
        (encCompositeSig ⟨σ₁, σ₂⟩) =
      (S₁.verify pk₁ (framedRep tag H hk msg) σ₁ &&
        S₂.verify pk₂ (framedRep tag H hk msg) σ₂) := by
  unfold compositeVerify
  rw [compositePKDecoder.decode_enc, compositeSigDecoder.decode_enc]
  simp

/-- Support characterization for `compositeKeyGen`. -/
theorem mem_support_compositeKeyGen {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (compositeKeyGen S₁ S₂ n)).support) :
    ∃ pk₁ sk₁ pk₂ sk₂ hk,
      (pk₁, sk₁) ∈ (ProbComp.eval (S₁.keyGen n)).support ∧
      (pk₂, sk₂) ∈ (ProbComp.eval (S₂.keyGen n)).support ∧
      hk.length = n ∧
      keys = (encCompositePK ⟨pk₁, pk₂, hk⟩, encCompositeSK ⟨sk₁, sk₂, hk⟩) := by
  supp_cases hkeys [compositeKeyGen, BitString.eval_sampleList] with
    ⟨⟨pk₁, sk₁⟩, h₁, ⟨pk₂, sk₂⟩, h₂, hk, hhk, rfl⟩
  exact ⟨pk₁, sk₁, pk₂, sk₂, hk, h₁, h₂,
    BitString.length_of_mem_support_uniformList hhk, rfl⟩

/-- Completeness of `compositeSign` / `compositeVerify` (RFC 10073, Sections 3.1–3.3). -/
theorem verify_sign_composite (n : ℕ) (pk sk : List Bool)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (compositeKeyGen S₁ S₂ n)).support)
    (msg sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (compositeSign S₁ S₂ H tag sk msg)).support) :
    compositeVerify S₁ S₂ H tag pk msg sig = true := by
  rcases mem_support_compositeKeyGen S₁ S₂ hkeys with
    ⟨pk₁, sk₁, pk₂, sk₂, hk, h₁, h₂, _, hpair⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  rw [compositeSign_enc] at hsig
  supp_cases hsig with ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
  rw [compositeVerify_enc_sig, S₁.verify_sign n pk₁ sk₁ h₁ _ σ₁ hσ₁,
    S₂.verify_sign n pk₂ sk₂ h₂ _ σ₂ hσ₂]
  rfl

@[program_certificate]
theorem isPPTOn_compositeKeyGen :
    IsPPTOn encUnary (encProd encBits encBits) (compositeKeyGen S₁ S₂) := by
  have _ := S₁.keyGen_ppt
  have _ := S₂.keyGen_ppt
  realize_ppt [compositeKeyGen]

@[program_certificate]
theorem isPPTOn_compositeSign
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn (encProd encBits encBits) encBits (fun p => compositeSign S₁ S₂ H tag p.1 p.2) := by
  have _ := S₁.sign_ppt
  have _ := S₂.sign_ppt
  realize_ppt [compositeSign, framedRep]

@[fun_prop]
theorem computableInPolyTime_compositeVerify
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun ⟨pk, msg, sig⟩ => compositeVerify S₁ S₂ H tag pk msg sig)
      (encProd encBits (encProd encBits encBits)) encBool := by
  have _ := S₁.verify_polyTime
  have _ := S₂.verify_polyTime
  realize_ppt [compositeVerify, framedRep]

/-- Canonical `WordSignatureScheme` for LAMPS-style PQ/T composite signatures with domain tag
`tag` and pre-hash `H`. -/
noncomputable def compositeScheme
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : WordSignatureScheme where
  keyGen := compositeKeyGen S₁ S₂
  sign := compositeSign S₁ S₂ H tag
  verify := compositeVerify S₁ S₂ H tag
  keyGen_ppt := isPPTOn_compositeKeyGen S₁ S₂
  sign_ppt := isPPTOn_compositeSign S₁ S₂ H tag hH
  verify_polyTime := computableInPolyTime_compositeVerify S₁ S₂ H tag hH
  verify_sign := verify_sign_composite S₁ S₂ H tag

/-! ### Explicit reductions for hybrid EUF-CMA (and SUF-CMA) security -/

/-- Caller context for simulating `S₂` locally while forwarding `S₁` signing queries externally. -/
private structure SimCaller where
  secParam : ℕ
  extPK : List Bool
  simPK : List Bool
  simSK : List Bool
  hashKey : List Bool

private dec_structure encSimCaller simCallerDecoder : SimCaller where
  secParam : Decoder.unary,
  extPK : Decoder.bits,
  simPK : Decoder.bits,
  simSK : Decoder.bits,
  hashKey : Decoder.bits

/-- Stateless oracle handler for `leftForger`: queries the external `S₁` signing oracle on
`m' = framedRep tag H hk msg` (truncating to `bound n m'.length`), signs `m'` locally under `sk₂`,
and returns `encCompositeSig ⟨σ₁, σ₂⟩`. -/
def leftSigningHandler (S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (tag sk₂ hk : List Bool) (n : ℕ) (bound : ℕ → ℕ → ℕ)
    (request : Unit × List Bool) : StateT Unit (FunctionOracleComp Unit) (List Bool) := fun _ => do
  let m' := framedRep tag H hk request.2
  let σ₁ ← List.take (bound n m'.length) <$> ProbOracleComp.query ((), m')
  let σ₂ ← ProbOracleComp.sample (S₂.sign sk₂ m')
  return (encCompositeSig ⟨σ₁, σ₂⟩, ())

/-- Stateless oracle handler for `rightForger`: signs `m' = framedRep tag H hk msg` locally under
`sk₁`, queries the external `S₂` signing oracle on `m'` (truncating to `bound n m'.length`), and
returns `encCompositeSig ⟨σ₁, σ₂⟩`. -/
def rightSigningHandler (S₁ : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (tag sk₁ hk : List Bool) (n : ℕ) (bound : ℕ → ℕ → ℕ)
    (request : Unit × List Bool) : StateT Unit (FunctionOracleComp Unit) (List Bool) := fun _ => do
  let m' := framedRep tag H hk request.2
  let σ₁ ← ProbOracleComp.sample (S₁.sign sk₁ m')
  let σ₂ ← List.take (bound n m'.length) <$> ProbOracleComp.query ((), m')
  return (encCompositeSig ⟨σ₁, σ₂⟩, ())

/-- Run an oracle program against `leftSigningHandler` starting from `()`. -/
def runLeftSim (S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (tag sk₂ hk : List Bool) (n : ℕ) (bound : ℕ → ℕ → ℕ)
    {α : Type} (program : FunctionOracleComp Unit α) : FunctionOracleComp Unit (α × Unit) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
      (leftSigningHandler S₂ H tag sk₂ hk n bound))
    program).run ()

/-- Run an oracle program against `rightSigningHandler` starting from `()`. -/
def runRightSim (S₁ : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (tag sk₁ hk : List Bool) (n : ℕ) (bound : ℕ → ℕ → ℕ)
    {α : Type} (program : FunctionOracleComp Unit α) : FunctionOracleComp Unit (α × Unit) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
      (rightSigningHandler S₁ H tag sk₁ hk n bound))
    program).run ()

/-- **Left-component reduction (`S₁`):** given `(n, pk₁)` and oracle access to `S₁.sign sk₁`,
generates fresh `(pk₂, sk₂) ← S₂.keyGen n` and `hk ← {0, 1}^n`, runs `adversary` against
`leftSigningHandler`, and outputs `(framedRep tag H hk mStar, σ₁*)`. Works for both EUF-CMA and
SUF-CMA reductions. -/
noncomputable def leftForger (S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (tag : List Bool) (bound : ℕ → ℕ → ℕ) (adversary : Forger) : Forger :=
  fun n pk₁ => do
    let (pk₂, sk₂) ← ProbOracleComp.sample (S₂.keyGen n)
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let ((mStar, compSig), _) ←
      runLeftSim S₂ H tag sk₂ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
    let sigRec := compositeSigDecoder.decode compSig
    return (framedRep tag H hk mStar, sigRec.pqSig)

/-- **Right-component reduction (`S₂`):** symmetric to `leftForger`, simulating `S₁` locally and
forwarding `S₂` signing queries externally. -/
noncomputable def rightForger (S₁ : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (tag : List Bool) (bound : ℕ → ℕ → ℕ) (adversary : Forger) : Forger :=
  fun n pk₂ => do
    let (pk₁, sk₁) ← ProbOracleComp.sample (S₁.keyGen n)
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let ((mStar, compSig), _) ←
      runRightSim S₁ H tag sk₁ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
    let sigRec := compositeSigDecoder.decode compSig
    return (framedRep tag H hk mStar, sigRec.tradSig)

/-- **Pre-hash collision-finding reduction:** given `(n, hk)`, generates fresh keys for both `S₁`
and `S₂`, runs `adversary` against the composite signing oracle, and extracts a colliding message
pair `(mStar, m)` via `HashAndSign.collisionOf`. -/
noncomputable def eufCollisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) : CollisionFinder :=
  fun n hk => do
    let (pk₁, sk₁) ← S₁.keyGen n
    let (pk₂, sk₂) ← S₂.keyGen n
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩)))
      (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))).run []
    return HashAndSign.collisionOf H hk out

/-! ### Uniform strict (oracle-)PPT efficiency witnesses -/

private theorem isOraclePPTOn_leftSigningHandler
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encSimCaller (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
      (encProd encBits (encFinEnum Unit))
      (fun ⟨c, req, st⟩ =>
        leftSigningHandler S₂ H tag c.simSK c.hashKey c.secParam bound req st) := by
  have _ := S₂.sign_ppt
  realize_ppt [leftSigningHandler, framedRep]

private theorem isOraclePPTOn_rightSigningHandler
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encSimCaller (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
      (encProd encBits (encFinEnum Unit))
      (fun ⟨c, req, st⟩ =>
        rightSigningHandler S₁ H tag c.simSK c.hashKey c.secParam bound req st) := by
  have _ := S₁.sign_ppt
  realize_ppt [rightSigningHandler, framedRep]

/-- Encoding for the caller tuple `((n, extPK), ((simPK, simSK), hk))` passed to `runLeftSim`
and `runRightSim`. -/
abbrev encSimRunInput :=
  encProd (encProd encUnary encBits) (encProd (encProd encBits encBits) encBits)

/-- `runLeftSim` preserves uniform strict oracle-PPT when applied to an oracle-PPT adversary. -/
theorem isOraclePPTOn_runLeftSim
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPTOn (Operation := Unit) encSimRunInput
      (encProd (encProd encBits encBits) (encFinEnum Unit))
      (fun ⟨⟨n, pk₁⟩, ⟨pk₂, sk₂⟩, hk⟩ =>
        runLeftSim S₂ H tag sk₂ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))) := by
  have hrun := hadversary.run_interpret_preprocess_open_of_finite
    (input := encSimCaller)
    (operationEncoding := encFinEnum Unit)
    (stateEncoding := encFinEnum Unit)
    (prepare := fun c : SimCaller => (c.secParam, encCompositePK ⟨c.extPK, c.simPK, c.hashKey⟩))
    (handler := fun c req st =>
      leftSigningHandler S₂ H tag c.simSK c.hashKey c.secParam bound req st)
    (initial := fun _ => ())
    (by realize_ppt) (isOraclePPTOn_leftSigningHandler S₂ H tag hH hbound) (.const ())
  exact hrun.preprocess
    (prepare := fun (⟨⟨n, pk₁⟩, ⟨pk₂, sk₂⟩, hk⟩ :
        (ℕ × List Bool) × ((List Bool × List Bool) × List Bool)) =>
      ⟨n, pk₁, pk₂, sk₂, hk⟩)
    (by realize_ppt)

/-- `runRightSim` preserves uniform strict oracle-PPT when applied to an oracle-PPT adversary. -/
theorem isOraclePPTOn_runRightSim
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPTOn (Operation := Unit) encSimRunInput
      (encProd (encProd encBits encBits) (encFinEnum Unit))
      (fun ⟨⟨n, pk₂⟩, ⟨pk₁, sk₁⟩, hk⟩ =>
        runRightSim S₁ H tag sk₁ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))) := by
  have hrun := hadversary.run_interpret_preprocess_open_of_finite
    (input := encSimCaller)
    (operationEncoding := encFinEnum Unit)
    (stateEncoding := encFinEnum Unit)
    (prepare := fun c : SimCaller => (c.secParam, encCompositePK ⟨c.simPK, c.extPK, c.hashKey⟩))
    (handler := fun c req st =>
      rightSigningHandler S₁ H tag c.simSK c.hashKey c.secParam bound req st)
    (initial := fun _ => ())
    (by realize_ppt) (isOraclePPTOn_rightSigningHandler S₁ H tag hH hbound) (.const ())
  exact hrun.preprocess
    (prepare := fun (⟨⟨n, pk₂⟩, ⟨pk₁, sk₁⟩, hk⟩ :
        (ℕ × List Bool) × ((List Bool × List Bool) × List Bool)) =>
      ⟨n, pk₂, pk₁, sk₁, hk⟩)
    (by realize_ppt)

/-- `leftForger` is uniformly strict oracle-PPT whenever `adversary` is oracle-PPT and `H`,
`bound` are polynomial-time. -/
theorem isOraclePPT_leftForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (leftForger S₂ H tag bound adversary) := by
  have _ := S₂.keyGen_ppt
  have _ := isOraclePPTOn_runLeftSim S₂ H tag hH hbound hadversary
  realize_ppt [leftForger, framedRep]

/-- `rightForger` is uniformly strict oracle-PPT whenever `adversary` is oracle-PPT and `H`,
`bound` are polynomial-time. -/
theorem isOraclePPT_rightForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (rightForger S₁ H tag bound adversary) := by
  have _ := S₁.keyGen_ppt
  have _ := isOraclePPTOn_runRightSim S₁ H tag hH hbound hadversary
  realize_ppt [rightForger, framedRep]

/-- `eufCollisionFinder` is uniformly strict PPT whenever `adversary` is oracle-PPT. -/
@[program_certificate]
theorem isPPT_eufCollisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT (encProd encBits encBits) (eufCollisionFinder S₁ S₂ H tag hH adversary) := by
  have _ := S₁.keyGen_ppt
  have _ := S₂.keyGen_ppt
  have hrun := (compositeScheme S₁ S₂ H tag hH).isPPTOn_run_signingOracle hadversary
  dsimp only [ProbOracleComp.runState] at hrun
  have _ := HashAndSign.computableInPolyTime_collisionOf H hH
  realize_ppt [eufCollisionFinder]

/-! ### Oracle simulation lemmas and tight EUF-CMA reduction bounds -/

/-- Interpreting `leftSigningHandler` against `S₁.signingOracle sk₁` has the exact same joint
distribution as running `compositeScheme.signingOracle` while mapping the logged messages along
`framedRep tag H hk`. -/
theorem eval_run_leftSigningHandler
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : ℕ} {sk₁ sk₂ hk : List Bool} {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S₁.sign sk₁ msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : FunctionOracleComp Unit α) :
    ProbOracleComp.runWith (fun q state => ProbComp.eval (S₁.signingOracle sk₁ q state))
      (runLeftSim S₂ H tag sk₂ hk n bound program) [] =
      (ProbComp.eval (ProbOracleComp.runState program
        ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩))
        [])).map (fun r => ((r.1, ()), r.2.map (framedRep tag H hk))) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, runLeftSim, ProbOracleComp.runState]
  change _ = PMF.map _ (ProbComp.eval (StateT.run (OracleComp.interpret _ _) []))
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : Unit × List Bool) (queried : List (List Bool)) => ProbComp.eval
      ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩) q queried))
    (oracle' := fun (q : Unit × List Bool) (state : Unit × List (List Bool)) =>
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
          (fun q state => ProbComp.eval (S₁.signingOracle sk₁ q state)))
        ((leftSigningHandler S₂ H tag sk₂ hk n bound q).run state.1)).run state.2).map
          (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)))
    (represent := fun queried => ((), queried.map (framedRep tag H hk)))
    (step := by
      rintro ⟨⟨⟩, msg⟩ queried
      change PMF.map (fun x => (x.1, (), List.map (framedRep tag H hk) x.2))
          (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).signingOracle
            (encCompositeSK ⟨sk₁, sk₂, hk⟩) ((), msg) queried)) =
        PMF.map (fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
              (fun q state => ProbComp.eval (S₁.signingOracle sk₁ q state)))
            (do
              let σ₁ ← List.take (bound n (framedRep tag H hk msg).length) <$>
                ProbOracleComp.query ((), framedRep tag H hk msg)
              let σ₂ ← ProbOracleComp.sample (S₂.sign sk₂ (framedRep tag H hk msg))
              return (encCompositeSig ⟨σ₁, σ₂⟩, ()))).run (queried.map (framedRep tag H hk)))
      simp only [OracleComp.interpret_bind, OracleComp.interpret_map,
        ProbOracleComp.interpret_query, OracleComp.interpret_pure,
        StateT.run_bind, StateT.run_map, StateT.run_pure, ProbOracleComp.run_interpret_sample]
      simp only [StateT.run, WordSignatureScheme.signingOracle,
        SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, compositeScheme,
        compositeSign_enc, ↓reduceIte, List.map_cons, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun σ₁ hσ₁ => ?_
      rw [List.take_of_length_le (hbound _ σ₁ hσ₁)])
    program []
  rw [show ((), ([] : List (List Bool)).map (framedRep tag H hk)) = ((), []) from rfl] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

/-- Symmetric simulation lemma for `rightSigningHandler` against `S₂.signingOracle sk₂`. -/
theorem eval_run_rightSigningHandler
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : ℕ} {sk₁ sk₂ hk : List Bool} {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S₂.sign sk₂ msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : FunctionOracleComp Unit α) :
    ProbOracleComp.runWith (fun q state => ProbComp.eval (S₂.signingOracle sk₂ q state))
      (runRightSim S₁ H tag sk₁ hk n bound program) [] =
      (ProbComp.eval (ProbOracleComp.runState program
        ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩))
        [])).map (fun r => ((r.1, ()), r.2.map (framedRep tag H hk))) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, runRightSim, ProbOracleComp.runState]
  change _ = PMF.map _ (ProbComp.eval (StateT.run (OracleComp.interpret _ _) []))
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : Unit × List Bool) (queried : List (List Bool)) => ProbComp.eval
      ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩) q queried))
    (oracle' := fun (q : Unit × List Bool) (state : Unit × List (List Bool)) =>
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
          (fun q state => ProbComp.eval (S₂.signingOracle sk₂ q state)))
        ((rightSigningHandler S₁ H tag sk₁ hk n bound q).run state.1)).run state.2).map
          (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)))
    (represent := fun queried => ((), queried.map (framedRep tag H hk)))
    (step := by
      rintro ⟨⟨⟩, msg⟩ queried
      change PMF.map (fun x => (x.1, (), List.map (framedRep tag H hk) x.2))
          (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).signingOracle
            (encCompositeSK ⟨sk₁, sk₂, hk⟩) ((), msg) queried)) =
        PMF.map (fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
              (fun q state => ProbComp.eval (S₂.signingOracle sk₂ q state)))
            (do
              let σ₁ ← ProbOracleComp.sample (S₁.sign sk₁ (framedRep tag H hk msg))
              let σ₂ ← List.take (bound n (framedRep tag H hk msg).length) <$>
                ProbOracleComp.query ((), framedRep tag H hk msg)
              return (encCompositeSig ⟨σ₁, σ₂⟩, ()))).run (queried.map (framedRep tag H hk)))
      simp only [OracleComp.interpret_bind, OracleComp.interpret_map,
        ProbOracleComp.interpret_query, OracleComp.interpret_pure,
        StateT.run_bind, StateT.run_map, StateT.run_pure, ProbOracleComp.run_interpret_sample]
      simp only [StateT.run, WordSignatureScheme.signingOracle,
        SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, compositeScheme,
        compositeSign_enc, ↓reduceIte, List.map_cons, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun σ₁ _ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun σ₂ hσ₂ => ?_
      rw [List.take_of_length_le (hbound _ σ₂ hσ₂)])
    program []
  rw [show ((), ([] : List (List Bool)).map (framedRep tag H hk)) = ((), []) from rfl] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

/-- Pointwise case-split helper shared by the left and right EUF-CMA reduction bounds. -/
private theorem euf_pointwise_le (ver₁ ver₂ : Bool) {n : ℕ} {hk mStar sig : List Bool}
    {queried : List (List Bool)} :
    Game.succProbability (PMF.pure (!queried.contains mStar && (ver₁ && ver₂))) ≤
      Game.succProbability (PMF.pure
        (!(queried.map (framedRep tag H hk)).contains (framedRep tag H hk mStar) && ver₁)) +
      Game.succProbability (PMF.pure (isCollision H (fun _ _ => true) n hk
        (HashAndSign.collisionOf H hk ((mStar, sig), queried)).1
        (HashAndSign.collisionOf H hk ((mStar, sig), queried)).2)) := by
  cases hwin : (!queried.contains mStar && (ver₁ && ver₂))
  · simp [Game.succProbability]
  · obtain ⟨hfresh, hver⟩ := Bool.and_eq_true_iff.mp hwin
    obtain ⟨hv₁, _⟩ := Bool.and_eq_true_iff.mp hver
    cases hfind : (queried.find? fun m => H hk m == H hk mStar).isSome
    · have hnotmem : (queried.map (framedRep tag H hk)).contains
          (framedRep tag H hk mStar) = false :=
        Bool.eq_false_iff.mpr fun hmem => by
          obtain ⟨m, hm, hcoll⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
          have hH : H hk m = H hk mStar := (framedRep_eq_iff tag H hk m mStar).mp hcoll
          exact Bool.false_ne_true
            (hfind.symm.trans (List.find?_isSome.mpr ⟨m, hm, beq_iff_eq.mpr hH⟩))
      simp only [hnotmem, hv₁, Bool.not_false, Bool.and_self]
      exact le_add_right le_rfl
    · rw [HashAndSign.isCollision_collisionOf_of_isSome H hfresh hfind]
      exact le_add_left le_rfl

/-- **Concrete EUF-CMA reduction to `S₁` (left/PQ component):** forging against `compositeScheme`
succeeds at most as often as `leftForger` forging against `S₁` plus `eufCollisionFinder` finding a
collision in `H` (RFC 10073, Section 9.2.1). -/
theorem succProbability_eufCmaGame_le_left
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S₁.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₁.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length) :
    Game.succProbability (ProbComp.eval
        ((compositeScheme S₁ S₂ H tag hH).eufCmaGame adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (S₁.eufCmaGame (leftForger S₂ H tag bound adversary) n)) +
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true)
          (eufCollisionFinder S₁ S₂ H tag hH adversary) n)) := by
  let runDist (k₁ k₂ : List Bool × List Bool) (hk : List Bool) :=
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩)))
      (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))).run [])
  have hleft : ProbComp.eval (S₁.eufCmaGame (leftForger S₂ H tag bound adversary) n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (runDist k₁ k₂ hk).bind fun ⟨⟨mStar, sig⟩, queried⟩ =>
              PMF.pure (!(queried.map (framedRep tag H hk)).contains (framedRep tag H hk mStar) &&
                S₁.verify k₁.1 (framedRep tag H hk mStar)
                  (compositeSigDecoder.decode sig).pqSig) := by
    simp only [WordSignatureScheme.eufCmaGame, leftForger, runLeftSim,
      ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
      ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure,
      BitString.eval_sampleList, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun k₁ hk₁ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun k₂ _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
    have hsim := eval_run_leftSigningHandler S₁ S₂ H tag hH (sk₂ := k₂.2) (hk := hk)
      (hbound k₁ hk₁) (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
    rw [ProbOracleComp.runWith_eq_run_interpret, runLeftSim, ProbOracleComp.runState] at hsim
    rw [hsim, PMF.bind_map]
    rfl
  have hcol : ProbComp.eval (collisionGame H (fun _ _ => true)
        (eufCollisionFinder S₁ S₂ H tag hH adversary) n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (runDist k₁ k₂ hk).bind fun out =>
              PMF.pure (isCollision H (fun _ _ => true) n hk
                (HashAndSign.collisionOf H hk out).1 (HashAndSign.collisionOf H hk out).2) := by
    simp only [collisionGame, eufCollisionFinder, BitString.eval_sampleList, pmf_norm]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun k₁ _ => ?_
    rw [PMF.bind_comm]
  have hgame : ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).eufCmaGame adversary n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (runDist k₁ k₂ hk).bind fun ⟨⟨mStar, sig⟩, queried⟩ =>
              PMF.pure (!queried.contains mStar &&
                (S₁.verify k₁.1 (framedRep tag H hk mStar)
                    (compositeSigDecoder.decode sig).pqSig &&
                  ((sig == encCompositeSig (compositeSigDecoder.decode sig)) &&
                    S₂.verify k₂.1 (framedRep tag H hk mStar)
                      (compositeSigDecoder.decode sig).tradSig))) := by
    simp only [WordSignatureScheme.eufCmaGame, compositeScheme, compositeKeyGen,
      compositeVerify_enc, BitString.eval_sampleList, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun k₁ _ =>
      PMF.bind_congr_on_support _ _ _ fun k₂ _ =>
        PMF.bind_congr_on_support _ _ _ fun hk _ =>
          PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sig⟩, queried⟩ _ => ?_
    congr 1
    cases sig == encCompositeSig (compositeSigDecoder.decode sig) <;>
      cases S₁.verify k₁.1 (framedRep tag H hk mStar)
        (compositeSigDecoder.decode sig).pqSig <;>
      cases S₂.verify k₂.1 (framedRep tag H hk mStar)
        (compositeSigDecoder.decode sig).tradSig <;>
      simp
  rw [hgame, hleft, hcol]
  refine Game.succProbability_bind_le_add_on_support _ fun k₁ _ =>
    Game.succProbability_bind_le_add_on_support _ fun k₂ _ =>
      Game.succProbability_bind_le_add_on_support _ fun hk _ =>
        Game.succProbability_bind_le_add_on_support _ fun ⟨⟨mStar, sig⟩, queried⟩ _ =>
          euf_pointwise_le H tag _ _

/-- **Concrete EUF-CMA reduction to `S₂` (right/traditional component):** symmetric to
`succProbability_eufCmaGame_le_left`. -/
theorem succProbability_eufCmaGame_le_right
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S₂.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₂.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length) :
    Game.succProbability (ProbComp.eval
        ((compositeScheme S₁ S₂ H tag hH).eufCmaGame adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (S₂.eufCmaGame (rightForger S₁ H tag bound adversary) n)) +
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true)
          (eufCollisionFinder S₁ S₂ H tag hH adversary) n)) := by
  let runDist (k₁ k₂ : List Bool × List Bool) (hk : List Bool) :=
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩)))
      (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))).run [])
  have hright : ProbComp.eval (S₂.eufCmaGame (rightForger S₁ H tag bound adversary) n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (runDist k₁ k₂ hk).bind fun ⟨⟨mStar, sig⟩, queried⟩ =>
              PMF.pure (!(queried.map (framedRep tag H hk)).contains (framedRep tag H hk mStar) &&
                S₂.verify k₂.1 (framedRep tag H hk mStar)
                  (compositeSigDecoder.decode sig).tradSig) := by
    simp only [WordSignatureScheme.eufCmaGame, rightForger, runRightSim,
      ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
      ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure,
      BitString.eval_sampleList, pmf_norm]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun k₁ _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun k₂ hk₂ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
    have hsim := eval_run_rightSigningHandler S₁ S₂ H tag hH (sk₁ := k₁.2) (hk := hk)
      (hbound k₂ hk₂) (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
    rw [ProbOracleComp.runWith_eq_run_interpret, runRightSim, ProbOracleComp.runState] at hsim
    rw [hsim, PMF.bind_map]
    rfl
  have hcol : ProbComp.eval (collisionGame H (fun _ _ => true)
        (eufCollisionFinder S₁ S₂ H tag hH adversary) n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (runDist k₁ k₂ hk).bind fun out =>
              PMF.pure (isCollision H (fun _ _ => true) n hk
                (HashAndSign.collisionOf H hk out).1 (HashAndSign.collisionOf H hk out).2) := by
    simp only [collisionGame, eufCollisionFinder, BitString.eval_sampleList, pmf_norm]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun k₁ _ => ?_
    rw [PMF.bind_comm]
  have hgame : ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).eufCmaGame adversary n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (runDist k₁ k₂ hk).bind fun ⟨⟨mStar, sig⟩, queried⟩ =>
              PMF.pure (!queried.contains mStar &&
                (S₂.verify k₂.1 (framedRep tag H hk mStar)
                    (compositeSigDecoder.decode sig).tradSig &&
                  ((sig == encCompositeSig (compositeSigDecoder.decode sig)) &&
                    S₁.verify k₁.1 (framedRep tag H hk mStar)
                      (compositeSigDecoder.decode sig).pqSig))) := by
    simp only [WordSignatureScheme.eufCmaGame, compositeScheme, compositeKeyGen,
      compositeVerify_enc, BitString.eval_sampleList, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun k₁ _ =>
      PMF.bind_congr_on_support _ _ _ fun k₂ _ =>
        PMF.bind_congr_on_support _ _ _ fun hk _ =>
          PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sig⟩, queried⟩ _ => ?_
    congr 1
    cases sig == encCompositeSig (compositeSigDecoder.decode sig) <;>
      cases S₁.verify k₁.1 (framedRep tag H hk mStar)
        (compositeSigDecoder.decode sig).pqSig <;>
      cases S₂.verify k₂.1 (framedRep tag H hk mStar)
        (compositeSigDecoder.decode sig).tradSig <;>
      simp
  rw [hgame, hright, hcol]
  refine Game.succProbability_bind_le_add_on_support _ fun k₁ _ =>
    Game.succProbability_bind_le_add_on_support _ fun k₂ _ =>
      Game.succProbability_bind_le_add_on_support _ fun hk _ =>
        Game.succProbability_bind_le_add_on_support _ fun ⟨⟨mStar, sig⟩, queried⟩ _ =>
          euf_pointwise_le H tag _ _

/-! ### Asymptotic hybrid EUF-CMA security theorems (RFC 10073 Section 9.2.1) -/

/-- **Hybrid EUF-CMA from the PQ/left component** (RFC 10073, Section 9.2.1): if `S₁` is `EUFCMA`
and `H` is collision-resistant, then `compositeScheme S₁ S₂ H tag hH` is `EUFCMA` regardless of
whether `S₂` is broken. -/
theorem eufCma_of_left
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₁ : S₁.EUFCMA) (hCR : CollisionResistant H) :
    (compositeScheme S₁ S₂ H tag hH).EUFCMA := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₁.toSignatureScheme.exists_sign_length_bound
  apply WordSignatureScheme.EUFCMA.of_negligible
  intro adversary hadversary
  have h₁ := hS₁.negligible (leftForger S₂ H tag bound adversary)
    (isOraclePPT_leftForger S₂ H tag hH hboundPoly hadversary)
  have hcol := hCR.negligible (eufCollisionFinder S₁ S₂ H tag hH adversary)
    (isPPT_eufCollisionFinder S₁ S₂ H tag hH hadversary)
  negligible using fun n =>
    succProbability_eufCmaGame_le_left S₁ S₂ H tag hH adversary n (hbound n)

/-- **Hybrid EUF-CMA from the traditional/right component** (RFC 10073, Section 9.2.1): if `S₂` is
`EUFCMA` and `H` is collision-resistant, then `compositeScheme S₁ S₂ H tag hH` is `EUFCMA`
regardless of whether `S₁` is broken. -/
theorem eufCma_of_right
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₂ : S₂.EUFCMA) (hCR : CollisionResistant H) :
    (compositeScheme S₁ S₂ H tag hH).EUFCMA := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₂.toSignatureScheme.exists_sign_length_bound
  apply WordSignatureScheme.EUFCMA.of_negligible
  intro adversary hadversary
  have h₂ := hS₂.negligible (rightForger S₁ H tag bound adversary)
    (isOraclePPT_rightForger S₁ H tag hH hboundPoly hadversary)
  have hcol := hCR.negligible (eufCollisionFinder S₁ S₂ H tag hH adversary)
    (isPPT_eufCollisionFinder S₁ S₂ H tag hH hadversary)
  negligible using fun n =>
    succProbability_eufCmaGame_le_right S₁ S₂ H tag hH adversary n (hbound n)

/-- **Hybrid EUF-CMA OR-combiner theorem** (RFC 10073, Section 9.2.1): `compositeScheme` is
`EUFCMA` if *either* `S₁` *or* `S₂` is `EUFCMA` and `H` is collision-resistant. -/
theorem eufCma_of_either
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hEither : S₁.EUFCMA ∨ S₂.EUFCMA) (hCR : CollisionResistant H) :
    (compositeScheme S₁ S₂ H tag hH).EUFCMA :=
  hEither.elim (fun h₁ => eufCma_of_left S₁ S₂ H tag hH h₁ hCR)
    (fun h₂ => eufCma_of_right S₁ S₂ H tag hH h₂ hCR)

end Scheme

/-! ### Typed ROM signature combiner bridge (compatible with `SchnorrSignature`) -/

section ROMBridge

open Cslib.Crypto.Protocols

/-- Combine two typed random-oracle signature schemes (for example, pairing a PQ ROM scheme with
`SigmaProtocol.schnorrROMScheme`) over a domain-separated sum oracle `Query₁ ⊕ Query₂ → Digest`
and framing map `frame : M → M'`. -/
noncomputable def compositeROMScheme
    {PK₁ SK₁ PK₂ SK₂ M M' Sig₁ Sig₂ Query₁ Query₂ Digest : Type}
    (frame : M → M')
    (S₁ : ROMSignature.Scheme PK₁ SK₁ M' Sig₁ Query₁ Digest)
    (S₂ : ROMSignature.Scheme PK₂ SK₂ M' Sig₂ Query₂ Digest) :
    ROMSignature.Scheme (PK₁ × PK₂) (SK₁ × SK₂) M (Sig₁ × Sig₂) (Query₁ ⊕ Query₂) Digest where
  keyGen := do
    let (pk₁, sk₁) ← S₁.keyGen
    let (pk₂, sk₂) ← S₂.keyGen
    return ((pk₁, pk₂), (sk₁, sk₂))
  SignCoins := S₁.SignCoins × S₂.SignCoins
  signCoins sk m := do
    let c₁ ← S₁.signCoins sk.1 (frame m)
    let c₂ ← S₂.signCoins sk.2 (frame m)
    return (c₁, c₂)
  sign sk m coins := do
    let σ₁ ← OracleComp.interpret
      (fun q => OracleComp.query (spec := fun _ : Query₁ ⊕ Query₂ => Digest) (Sum.inl q))
      (S₁.sign sk.1 (frame m) coins.1)
    let σ₂ ← OracleComp.interpret
      (fun q => OracleComp.query (spec := fun _ : Query₁ ⊕ Query₂ => Digest) (Sum.inr q))
      (S₂.sign sk.2 (frame m) coins.2)
    return (σ₁, σ₂)
  verify pk m sig := do
    let b₁ ← OracleComp.interpret
      (fun q => OracleComp.query (spec := fun _ : Query₁ ⊕ Query₂ => Digest) (Sum.inl q))
      (S₁.verify pk.1 (frame m) sig.1)
    let b₂ ← OracleComp.interpret
      (fun q => OracleComp.query (spec := fun _ : Query₁ ⊕ Query₂ => Digest) (Sum.inr q))
      (S₂.verify pk.2 (frame m) sig.2)
    return (b₁ && b₂)

/-- Project a sum-oracle cache onto the left channel `Query₁`. -/
private def projLeftCache {Q₁ Q₂ D : Type} : List ((Q₁ ⊕ Q₂) × D) → List (Q₁ × D)
  | [] => []
  | (Sum.inl q, d) :: tl => (q, d) :: projLeftCache tl
  | (Sum.inr _, _) :: tl => projLeftCache tl

/-- Project a sum-oracle cache onto the right channel `Query₂`. -/
private def projRightCache {Q₁ Q₂ D : Type} : List ((Q₁ ⊕ Q₂) × D) → List (Q₂ × D)
  | [] => []
  | (Sum.inl _, _) :: tl => projRightCache tl
  | (Sum.inr q, d) :: tl => (q, d) :: projRightCache tl

private theorem lookup_projLeftCache {Q₁ Q₂ D : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (cache : List ((Q₁ ⊕ Q₂) × D)) (q : Q₁) :
    (projLeftCache cache).lookup q =
      @List.lookup (Q₁ ⊕ Q₂) D instBEqOfDecidableEq (Sum.inl q) cache := by
  induction cache with
  | nil => rfl
  | cons entry tl ih =>
    rcases entry with ⟨q' | q', d⟩
    · simp only [projLeftCache, List.lookup]
      by_cases h : q = q'
      · subst h; simp [BEq.beq, decide_true]
      · have hne : (Sum.inl q : Q₁ ⊕ Q₂) ≠ Sum.inl q' := fun heq => h (Sum.inl.inj heq)
        simp [BEq.beq, h, hne, ih]
    · have hne : (Sum.inl q : Q₁ ⊕ Q₂) ≠ Sum.inr q' := Sum.inl_ne_inr
      simp [projLeftCache, List.lookup, BEq.beq, hne, ih]

private theorem lookup_projRightCache {Q₁ Q₂ D : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (cache : List ((Q₁ ⊕ Q₂) × D)) (q : Q₂) :
    (projRightCache cache).lookup q =
      @List.lookup (Q₁ ⊕ Q₂) D instBEqOfDecidableEq (Sum.inr q) cache := by
  induction cache with
  | nil => rfl
  | cons entry tl ih =>
    rcases entry with ⟨q' | q', d⟩
    · have hne : (Sum.inr q : Q₁ ⊕ Q₂) ≠ Sum.inl q' := Sum.inr_ne_inl
      simp [projRightCache, List.lookup, BEq.beq, hne, ih]
    · simp only [projRightCache, List.lookup]
      by_cases h : q = q'
      · subst h; simp [BEq.beq, decide_true]
      · have hne : (Sum.inr q : Q₁ ⊕ Q₂) ≠ Sum.inr q' := fun heq => h (Sum.inr.inj heq)
        simp [BEq.beq, h, hne, ih]

private theorem mem_support_mapOracleQuery_inl {Q₁ Q₂ D α : Type}
    [DecidableEq Q₁] [DecidableEq Q₂] [Fintype D] [Nonempty D]
    (prog : OracleComp (fun _ : Q₁ => D) α) :
    ∀ cache res, res ∈ ((OracleComp.interpret (ROMSignature.oracle D)
      (OracleComp.interpret
        (fun q => OracleComp.query (spec := fun _ : Q₁ ⊕ Q₂ => D) (Sum.inl q)) prog)).run
        cache).support →
      (res.1, projLeftCache res.2) ∈
        ((OracleComp.interpret (ROMSignature.oracle D) prog).run (projLeftCache cache)).support ∧
      projRightCache res.2 = projRightCache cache := by
  induction prog with
  | pure a =>
    intro cache res hres
    change res ∈ ((OracleComp.interpret (ROMSignature.oracle D)
      (OracleComp.interpret
        (fun q => OracleComp.query (spec := fun _ : Q₁ ⊕ Q₂ => D) (Sum.inl q))
        (pure a))).run cache).support at hres
    change (res.1, projLeftCache res.2) ∈
      ((OracleComp.interpret (ROMSignature.oracle D) (pure a)).run (projLeftCache cache)).support ∧
      projRightCache res.2 = projRightCache cache
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hres ⊢
    subst hres
    exact ⟨rfl, rfl⟩
  | liftBind q cont ih =>
    intro cache res hres
    have heq : PFunctor.FreeM.liftBind q cont =
        OracleComp.query (spec := fun _ : Q₁ => D) q >>= cont := rfl
    rw [heq] at hres ⊢
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hres ⊢
    obtain ⟨⟨d, cache₁⟩, hq, hcont⟩ := hres
    simp only [ROMSignature.oracle, StateT.run,
      Cslib.RandomOracle.mem_support_memoize_iff] at hq
    have hstep : (d, projLeftCache cache₁) ∈
        (ROMSignature.oracle D q (projLeftCache cache)).support ∧
        projRightCache cache₁ = projRightCache cache := by
      simp only [ROMSignature.oracle, Cslib.RandomOracle.mem_support_memoize_iff,
        lookup_projLeftCache]
      rcases hq with ⟨hlook, rfl⟩ | ⟨hlook, hd, rfl⟩
      · exact ⟨Or.inl ⟨hlook, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨hlook, hd, rfl⟩, rfl⟩
    obtain ⟨hcont', hright⟩ := ih d cache₁ res hcont
    exact ⟨⟨(d, projLeftCache cache₁), hstep.1, hcont'⟩, hright.trans hstep.2⟩

private theorem mem_support_mapOracleQuery_inr {Q₁ Q₂ D α : Type}
    [DecidableEq Q₁] [DecidableEq Q₂] [Fintype D] [Nonempty D]
    (prog : OracleComp (fun _ : Q₂ => D) α) :
    ∀ cache res, res ∈ ((OracleComp.interpret (ROMSignature.oracle D)
      (OracleComp.interpret
        (fun q => OracleComp.query (spec := fun _ : Q₁ ⊕ Q₂ => D) (Sum.inr q)) prog)).run
        cache).support →
      (res.1, projRightCache res.2) ∈
        ((OracleComp.interpret (ROMSignature.oracle D) prog).run (projRightCache cache)).support ∧
      projLeftCache res.2 = projLeftCache cache := by
  induction prog with
  | pure a =>
    intro cache res hres
    change res ∈ ((OracleComp.interpret (ROMSignature.oracle D)
      (OracleComp.interpret
        (fun q => OracleComp.query (spec := fun _ : Q₁ ⊕ Q₂ => D) (Sum.inr q))
        (pure a))).run cache).support at hres
    change (res.1, projRightCache res.2) ∈
      ((OracleComp.interpret (ROMSignature.oracle D) (pure a)).run (projRightCache cache)).support ∧
      projLeftCache res.2 = projLeftCache cache
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hres ⊢
    subst hres
    exact ⟨rfl, rfl⟩
  | liftBind q cont ih =>
    intro cache res hres
    have heq : PFunctor.FreeM.liftBind q cont =
        OracleComp.query (spec := fun _ : Q₂ => D) q >>= cont := rfl
    rw [heq] at hres ⊢
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hres ⊢
    obtain ⟨⟨d, cache₁⟩, hq, hcont⟩ := hres
    simp only [ROMSignature.oracle, StateT.run,
      Cslib.RandomOracle.mem_support_memoize_iff] at hq
    have hstep : (d, projRightCache cache₁) ∈
        (ROMSignature.oracle D q (projRightCache cache)).support ∧
        projLeftCache cache₁ = projLeftCache cache := by
      simp only [ROMSignature.oracle, Cslib.RandomOracle.mem_support_memoize_iff,
        lookup_projRightCache]
      rcases hq with ⟨hlook, rfl⟩ | ⟨hlook, hd, rfl⟩
      · exact ⟨Or.inl ⟨hlook, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨hlook, hd, rfl⟩, rfl⟩
    obtain ⟨hcont', hleft⟩ := ih d cache₁ res hcont
    exact ⟨⟨(d, projRightCache cache₁), hstep.1, hcont'⟩, hleft.trans hstep.2⟩

/-- Completeness of `compositeROMScheme`: if both component ROM schemes are correct, every honest
composite ROM signature verifies under the domain-separated sum random oracle. -/
theorem compositeROMScheme_correct
    {PK₁ SK₁ PK₂ SK₂ M M' Sig₁ Sig₂ Query₁ Query₂ Digest : Type}
    [DecidableEq Query₁] [DecidableEq Query₂] [Fintype Digest] [Nonempty Digest]
    (frame : M → M')
    {S₁ : ROMSignature.Scheme PK₁ SK₁ M' Sig₁ Query₁ Digest}
    {S₂ : ROMSignature.Scheme PK₂ SK₂ M' Sig₂ Query₂ Digest}
    (h₁ : S₁.Correct) (h₂ : S₂.Correct) :
    (compositeROMScheme frame S₁ S₂).Correct := by
  intro keys hkeys m coins hcoins cache signed hsigned verified hverified
  simp only [compositeROMScheme, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hkeys
  rw [PMF.mem_support_bind_iff] at hkeys
  obtain ⟨⟨pk₁, sk₁⟩, hk₁, hkeys⟩ := hkeys
  rw [PMF.mem_support_bind_iff] at hkeys
  obtain ⟨⟨pk₂, sk₂⟩, hk₂, hkeys⟩ := hkeys
  rw [PMF.mem_support_pure_iff] at hkeys
  subst hkeys
  rcases coins with ⟨c₁, c₂⟩
  change (c₁, c₂) ∈ ((S₁.signCoins sk₁ (frame m)).bind fun c₁₀ =>
    (S₂.signCoins sk₂ (frame m)).bind fun c₂₀ => PMF.pure (c₁₀, c₂₀)).support at hcoins
  rw [PMF.mem_support_bind_iff] at hcoins
  obtain ⟨c₁₀, hc₁, hcoins⟩ := hcoins
  rw [PMF.mem_support_bind_iff] at hcoins
  obtain ⟨c₂₀, hc₂, hcoins⟩ := hcoins
  rw [PMF.mem_support_pure_iff] at hcoins
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcoins
  simp only [compositeROMScheme, OracleComp.interpret_bind, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsigned hverified
  obtain ⟨⟨σ₁, cache₁⟩, hs₁, ⟨σ₂, cache₂⟩, hs₂, rfl⟩ := hsigned
  obtain ⟨⟨b₁, cache₃⟩, hv₁, ⟨b₂, cache₄⟩, hv₂, rfl⟩ := hverified
  obtain ⟨hs₁L, _⟩ := mem_support_mapOracleQuery_inl _ cache _ hs₁
  obtain ⟨hs₂R, hcache₂L⟩ := mem_support_mapOracleQuery_inr _ cache₁ _ hs₂
  obtain ⟨hv₁L, hcache₃R⟩ := mem_support_mapOracleQuery_inl _ cache₂ _ hv₁
  obtain ⟨hv₂R, _⟩ := mem_support_mapOracleQuery_inr _ cache₃ _ hv₂
  rw [hcache₂L] at hv₁L
  rw [hcache₃R] at hv₂R
  have hb₁ : b₁ = true := h₁ (pk₁, sk₁) hk₁ (frame m) c₁ hc₁ (projLeftCache cache)
    (σ₁, projLeftCache cache₁) hs₁L (b₁, projLeftCache cache₃) hv₁L
  have hb₂ : b₂ = true := h₂ (pk₂, sk₂) hk₂ (frame m) c₂ hc₂ (projRightCache cache₁)
    (σ₂, projRightCache cache₂) hs₂R (b₂, projRightCache cache₄) hv₂R
  simp [hb₁, hb₂]

end ROMBridge

end Cslib.Crypto.CompositeSig
