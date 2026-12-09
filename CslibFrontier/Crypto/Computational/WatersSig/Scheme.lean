/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.HashAndSign
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Computational.Signature
public import CslibFrontier.Crypto.Computational.WordSignature
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Waters (2005) Standard-Model Signatures: Scheme and Algebraic Properties

This module formalizes the algorithms, strict polynomial-time certificates, completeness, and
canonical CDH-extraction identity of Brent Waters' standard-model signature scheme (Waters,
EUROCRYPT 2005) over a symmetric `DecodablePairingGroupFamily` `P` (`P.G₁ = P.G₀.self`) and a
polynomial-time group-description family `description : ℕ → P.G₀.Desc`.

Groups are written additively (`ZMod q`-modules), so `a • g` denotes $g^a$:
* At security parameter `n`, key generation draws `a, b, α', α₀, …, α_{n-1}` via `P.G₀.sampleExp`
  and publishes `pk = (n, g₁ = a • g, g₂ = b • g, u' = α' • g, u = [α_i • g])` alongside secret
  key `sk = (n, (a * b) • g, u', u)`.
* Waters' programmable hash on an `n`-bit message `M` is `H_W(M) = u' + ∑_{M[i]=true} u_i`,
  computed word-by-word via `watersHashWord` with `watersSanitizeElem` so that polynomial-time
  accumulator length bounds hold unconditionally on all inputs.
* Signing draws `r ← P.G₀.sampleExp n d` and outputs `σ = (sk + r • H_W(M), r • g)`.
* Verification decodes canonical encodings, checks `P.isElem₀` on all key and signature group
  elements and `msg.length == pk.uWords.length`, and checks the pairing identity
  `e(σ₁, g) = e(g₁, g₂) + e(H_W(M), σ₂)` in `P.GT`.

Because `SignatureScheme` fixes the message length at `n` for parameter `n`, `watersSignatureScheme`
is directly a `SignatureScheme`. Wrapping it with any collision-resistant `HashFamily H` via
`HashAndSign.scheme` yields `watersWordScheme : WordSignatureScheme` on unrestricted `List Bool`
messages. In `CslibFrontier/Crypto/Computational/WatersSig/Security.lean`, `SignatureScheme.EUFCMA`
for `watersSignatureScheme` is proved under `P.G₀.CDH` (or `P.G₀.CoCDH P.G₁`) alone (no random
oracle or auxiliary hardness assumptions), whereas `WordSignatureScheme.EUFCMA` for
`watersWordScheme` additionally requires a polynomial-time collision-resistant `hH : HashFamily H`.

## Main definitions

* `Cslib.Crypto.Waters.WatersPK`, `Cslib.Crypto.Waters.WatersSK`,
  `Cslib.Crypto.Waters.WatersSig`: structured public keys, secret keys, and signatures with
  encodings `encWatersPK`, `encWatersSK`, `encWatersSig` and decoders `watersPKDecoder`,
  `watersSKDecoder`, `watersSigDecoder`.
* `Cslib.Crypto.Waters.watersHashElem`, `Cslib.Crypto.Waters.watersHashWord`: typed and
  word-level Waters programmable hash functions.
* `Cslib.Crypto.Waters.watersKeyGen`, `Cslib.Crypto.Waters.watersSign`,
  `Cslib.Crypto.Waters.watersVerify`: uniform strict-PPT key generation and signing and
  polynomial-time canonical verification.
* `Cslib.Crypto.Waters.watersSignatureScheme`, `Cslib.Crypto.Waters.watersWordScheme`:
  bundled `SignatureScheme` on `n`-bit messages and `HashAndSign` `WordSignatureScheme` on
  arbitrary `List Bool` messages.

## Main results

* `Cslib.Crypto.Waters.watersHashWord_encode_eq`: the word-level Waters hash agrees with
  `P.G₀.encode d (watersHashElem ...)`.
* `Cslib.Crypto.Waters.isPPTOn_watersKeyGen`, `Cslib.Crypto.Waters.isPPTOn_watersSign`,
  `Cslib.Crypto.Waters.computableInPolyTime_watersVerify`: strict-PPT and polynomial-time
  certificates for key generation, signing, and verification.
* `Cslib.Crypto.Waters.watersVerify_sign`: perfect completeness on `n`-bit messages.
* `Cslib.Crypto.Waters.watersVerify_eq_true_iff`,
  `Cslib.Crypto.Waters.cdhExtract_of_watersVerify`: verification characterization and CDH
  extraction `σ₁ - J • σ₂ = (α * β) • g` whenever the Waters exponent vanishes.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, Advances in
  Cryptology — EUROCRYPT 2005, LNCS 3494, pp. 114–127, Springer, 2005.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (hash-and-sign composition).
-/

public section

namespace Cslib.Crypto.Waters

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Key and signature wire structures, encodings, and decoders -/

/-- Public verification key for Waters (2005) signatures, storing the unary parameter `secParam`,
group generators `g1Word = a • g`, `g2Word = b • g`, `uPrimeWord = α' • g`, and message-bit bases
`uWords = [u₀, …, u_{n-1}]` as `P.G₀` word encodings. -/
structure WatersPK where
  /-- Security parameter (matching `uWords.length` for honest keys). -/
  secParam : ℕ
  /-- First DH challenge base `a • g`. -/
  g1Word : List Bool
  /-- Second DH challenge base `b • g`. -/
  g2Word : List Bool
  /-- Constant Waters hash base `u'`. -/
  uPrimeWord : List Bool
  /-- Bit-indexed Waters hash bases `[u₀, …, u_{n-1}]`. -/
  uWords : List (List Bool)
  deriving DecidableEq, Repr

/-- Secret signing key for Waters (2005) signatures. -/
structure WatersSK where
  /-- Security parameter used for `sampleExp`. -/
  secParam : ℕ
  /-- Secret base element `(a * b) • g`. -/
  skElemWord : List Bool
  /-- Constant Waters hash base `u'`. -/
  uPrimeWord : List Bool
  /-- Bit-indexed Waters hash bases `[u₀, …, u_{n-1}]`. -/
  uWords : List (List Bool)
  deriving DecidableEq, Repr

/-- Signature pair `(σ₁, σ₂)` for Waters (2005) signatures. -/
structure WatersSig where
  /-- First group element `sk + r • H_W(M)`. -/
  sig1Word : List Bool
  /-- Randomization element `r • g`. -/
  sig2Word : List Bool
  deriving DecidableEq, Repr

/-- Encoding of `WatersPK` as a framed tuple `(secParam, g1Word, g2Word, uPrimeWord, uWords)`. -/
enc_structure encWatersPK : WatersPK where
  secParam : encUnary,
  g1Word : encBits,
  g2Word : encBits,
  uPrimeWord : encBits,
  uWords : (encList encBits)

/-- Encoding of `WatersSK` as a framed tuple `(secParam, skElemWord, uPrimeWord, uWords)`. -/
enc_structure encWatersSK : WatersSK where
  secParam : encUnary,
  skElemWord : encBits,
  uPrimeWord : encBits,
  uWords : (encList encBits)

/-- Encoding of `WatersSig` as a framed pair `(sig1Word, sig2Word)`. -/
enc_structure encWatersSig : WatersSig where
  sig1Word : encBits,
  sig2Word : encBits

/-- Total polynomial-time decoder for `encWatersPK`. -/
@[expose] def watersPKDecoder : Decoder encWatersPK :=
  (Decoder.unary.pair
    (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair (Decoder.list Decoder.bits))))).map
    (fun (secParam, g1Word, g2Word, uPrimeWord, uWords) =>
      ⟨secParam, g1Word, g2Word, uPrimeWord, uWords⟩)
    (fun pk => (pk.secParam, pk.g1Word, pk.g2Word, pk.uPrimeWord, pk.uWords))
    (fun _ => rfl)
    (fun _ => by simp only [encWatersPK_apply])

/-- Total polynomial-time decoder for `encWatersSK`. -/
@[expose] def watersSKDecoder : Decoder encWatersSK :=
  (Decoder.unary.pair
    (Decoder.bits.pair (Decoder.bits.pair (Decoder.list Decoder.bits)))).map
    (fun (secParam, skElemWord, uPrimeWord, uWords) =>
      ⟨secParam, skElemWord, uPrimeWord, uWords⟩)
    (fun sk => (sk.secParam, sk.skElemWord, sk.uPrimeWord, sk.uWords))
    (fun _ => rfl)
    (fun _ => by simp only [encWatersSK_apply])

/-- Total polynomial-time decoder for `encWatersSig`. -/
@[expose] def watersSigDecoder : Decoder encWatersSig :=
  (Decoder.bits.pair Decoder.bits).map
    (fun t => ⟨t.1, t.2⟩)
    (fun s => (s.sig1Word, s.sig2Word))
    (fun _ => rfl)
    (fun _ => by simp only [encWatersSig_apply])

@[fun_prop] theorem computableInPolyTime_watersPKDecode :
    ComputableInPolyTime watersPKDecoder.decode encBits encWatersPK :=
  watersPKDecoder.computableInPolyTime

@[fun_prop] theorem computableInPolyTime_watersSKDecode :
    ComputableInPolyTime watersSKDecoder.decode encBits encWatersSK :=
  watersSKDecoder.computableInPolyTime

@[fun_prop] theorem computableInPolyTime_watersSigDecode :
    ComputableInPolyTime watersSigDecoder.decode encBits encWatersSig :=
  watersSigDecoder.computableInPolyTime

/-! ### Typed and word-level Waters programmable hash -/

section Hash

variable (P : DecodablePairingGroupFamily)

/-- Typed Waters hash `H_W(M) = u' + ∑_{M[i]=true} u_i` computed by folding over `msg.zip us`. -/
@[expose] def watersHashElem (d : P.G₀.Desc) (u' : P.G₀.Carrier d)
    (us : List (P.G₀.Carrier d)) (msg : List Bool) : P.G₀.Carrier d :=
  (msg.zip us).foldl (fun acc p => if p.1 then acc + p.2 else acc) u'

/-- Algebraic linearity of `watersHashElem`: shifting the initial accumulator shifts the output
additively. -/
private theorem foldl_watersHashElem_shift (d : P.G₀.Desc) (u'₀ u' : P.G₀.Carrier d)
    (us : List (P.G₀.Carrier d)) (msg : List Bool) :
    (msg.zip us).foldl (fun acc p => if p.1 then acc + p.2 else acc) (u'₀ + u') =
      u'₀ + (msg.zip us).foldl (fun acc p => if p.1 then acc + p.2 else acc) u' := by
  induction msg generalizing u' us with
  | nil => simp
  | cons b msg ih =>
    cases us with
    | nil => simp
    | cons u us =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      cases b with
      | false => exact ih u' us
      | true =>
        simp only [↓reduceIte]
        rw [add_assoc, ih (u' + u) us]

/-- Shifting the constant base `u'` in `watersHashElem` shifts the hash output additively. -/
theorem watersHashElem_add_left (d : P.G₀.Desc) (u'₀ u' : P.G₀.Carrier d)
    (us : List (P.G₀.Carrier d)) (msg : List Bool) :
    watersHashElem P d (u'₀ + u') us msg = u'₀ + watersHashElem P d u' us msg :=
  foldl_watersHashElem_shift P d u'₀ u' us msg

/-- Sanitize an untrusted word into a canonical `P.G₀.encode d` element word with fallback `0`. -/
@[expose] def watersSanitizeElem (d : P.G₀.Desc) (w : List Bool) : List Bool :=
  if P.isElem₀ (d, w) then w else P.G₀.encode d 0

@[simp] theorem isElem₀_encode (d : P.G₀.Desc) (x : P.G₀.Carrier d) :
    P.isElem₀ (d, P.G₀.encode d x) = true :=
  P.toDecodableG₀.isElem_encode d x

theorem watersSanitizeElem_mem_range (d : P.G₀.Desc) (w : List Bool) :
    watersSanitizeElem P d w ∈ Set.range (P.G₀.encode d) := by
  unfold watersSanitizeElem
  split_ifs with h
  · exact (P.toDecodableG₀.isElem_eq_true_iff d w).mp h
  · exact ⟨0, rfl⟩

@[simp] theorem watersSanitizeElem_encode (d : P.G₀.Desc) (x : P.G₀.Carrier d) :
    watersSanitizeElem P d (P.G₀.encode d x) = P.G₀.encode d x := by
  simp only [watersSanitizeElem, isElem₀_encode, ↓reduceIte]

@[fun_prop] theorem computableInPolyTime_watersSanitizeElem {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {w : α → List Bool} (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => watersSanitizeElem P (d a) (w a)) enc encBits := by
  unfold watersSanitizeElem
  exact (P.computableInPolyTime_isElem₀_app hd hw).ite hw
    (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd)

/-- One word-level Waters fold step adding a sanitized base word when the message bit is `true`. -/
@[expose] def watersHashStep (d : P.G₀.Desc) (acc : List Bool) (bitElem : Bool × List Bool) :
    List Bool :=
  if bitElem.1 then P.G₀.add (d, acc, watersSanitizeElem P d bitElem.2) else acc

/-- Word-level Waters hash using sanitized group element words so length invariants hold
unconditionally. -/
@[expose] def watersHashWord (d : P.G₀.Desc) (uPrimeWord : List Bool)
    (uWords : List (List Bool)) (msg : List Bool) : List Bool :=
  (msg.zip uWords).foldl (watersHashStep P d) (watersSanitizeElem P d uPrimeWord)

private theorem watersHashWord_aux (d : P.G₀.Desc) (u' : P.G₀.Carrier d)
    (us : List (P.G₀.Carrier d)) (msg : List Bool) :
    (msg.zip (us.map (P.G₀.encode d))).foldl (watersHashStep P d) (P.G₀.encode d u') =
      P.G₀.encode d (watersHashElem P d u' us msg) := by
  induction msg generalizing u' us with
  | nil => simp [watersHashElem]
  | cons b msg ih =>
    cases us with
    | nil => simp [watersHashElem]
    | cons u us =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, watersHashStep,
        watersHashElem]
      cases b with
      | false => exact ih u' us
      | true =>
        simp only [↓reduceIte, watersSanitizeElem_encode, P.G₀.add_encode]
        exact ih (u' + u) us

/-- On encoded group elements, `watersHashWord` agrees with `P.G₀.encode d (watersHashElem ...)`. -/
theorem watersHashWord_encode_eq (d : P.G₀.Desc) (u' : P.G₀.Carrier d)
    (us : List (P.G₀.Carrier d)) (msg : List Bool) :
    watersHashWord P d (P.G₀.encode d u') (us.map (P.G₀.encode d)) msg =
      P.G₀.encode d (watersHashElem P d u' us msg) := by
  simp only [watersHashWord, watersSanitizeElem_encode]
  exact watersHashWord_aux P d u' us msg

@[fun_prop] theorem computableInPolyTime_watersHashWord {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {uPrimeWord : α → List Bool}
    {uWords : α → List (List Bool)} {msg : α → List Bool}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hu' : ComputableInPolyTime uPrimeWord enc encBits)
    (hus : ComputableInPolyTime uWords enc (encList encBits))
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => watersHashWord P (d a) (uPrimeWord a) (uWords a) (msg a))
      enc encBits := by
  obtain ⟨c, k, hlen⟩ := P.G₀.exists_length_encode_le
  have hstep : ComputableInPolyTime
      (fun p : (P.G₀.Desc × List Bool) × (Bool × List Bool) =>
        watersHashStep P p.1.1 p.1.2 p.2)
      (encProd (encProd P.G₀.encDesc encBits) (encProd encBool encBits)) encBits := by
    unfold watersHashStep
    have hp := ComputableInPolyTime.id'
      (encIn := encProd (encProd P.G₀.encDesc encBits) (encProd encBool encBits))
    exact hp.snd'.fst'.ite
      (P.G₀.computableInPolyTime_add.comp
        (hp.fst'.fst'.prod (hp.fst'.snd'.prod
          (computableInPolyTime_watersSanitizeElem P hp.fst'.fst' hp.snd'.snd'))))
      hp.fst'.snd'
  have hzip : ComputableInPolyTime (fun a => (msg a).zip (uWords a))
      enc (encList (encProd encBool encBits)) :=
    (ComputableInPolyTime.zip encBool encBits).comp
      ((ComputableInPolyTime.bitsToList.comp hmsg).prod hus)
  refine ComputableInPolyTime.foldlWith_inv (par := d)
    (list := fun a => (msg a).zip (uWords a))
    (init := fun a => watersSanitizeElem P (d a) (uPrimeWord a))
    (step := watersHashStep P) hd hzip (computableInPolyTime_watersSanitizeElem P hd hu') hstep
    (inv := fun a acc => acc ∈ Set.range (P.G₀.encode (d a)))
    (fun a => watersSanitizeElem_mem_range P (d a) (uPrimeWord a)) ?_
    (size := fun a => c * ((P.G₀.encDesc (d a)).length + 1) ^ k)
    ((PolyBounded.const c).mul ((hd.polyBounded_length.add (.const 1)).pow k)) ?_
  · rintro a acc ⟨b, w⟩ _ ⟨x, rfl⟩
    dsimp only [watersHashStep]
    cases b
    · exact ⟨x, rfl⟩
    · obtain ⟨y, hy⟩ := watersSanitizeElem_mem_range P (d a) w
      exact ⟨x + y, by simp only [↓reduceIte, ← hy, P.G₀.add_encode]⟩
  · rintro a acc ⟨x, rfl⟩
    simpa only [encBits_apply] using hlen (d a) x

end Hash

/-! ### Key generation, signing, verification, and bundled schemes -/

section SchemeDefs

variable (P : DecodablePairingGroupFamily)

/-- Deterministically construct encoded Waters `(pk, sk)` pair from sampled natural exponents. -/
@[expose] def watersKeyPairOfExps (n : ℕ) (d : P.G₀.Desc) (a b α' : ℕ) (αs : List ℕ) :
    List Bool × List Bool :=
  let gWord := P.G₀.encode d (P.G₀.generator d)
  let g1Word := P.G₀.smul (d, a, gWord)
  let g2Word := P.G₀.smul (d, b, gWord)
  let uPrimeWord := P.G₀.smul (d, α', gWord)
  let uWords := αs.map fun αi => P.G₀.smul (d, αi, gWord)
  let skElemWord := P.G₀.smul (d, a * b, gWord)
  (encWatersPK ⟨n, g1Word, g2Word, uPrimeWord, uWords⟩,
   encWatersSK ⟨n, skElemWord, uPrimeWord, uWords⟩)

/-- Input tuple type for `watersKeyPairOfExps`. -/
abbrev KeyExpInput (P : DecodablePairingGroupFamily) :=
  ℕ × P.G₀.Desc × ℕ × ℕ × ℕ × List ℕ

/-- Framed encoding for `KeyExpInput P`. -/
abbrev encKeyExpInput (P : DecodablePairingGroupFamily) :
    KeyExpInput P ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc
    (encProd encNat (encProd encNat (encProd encNat (encList encNat)))))

@[fun_prop] theorem computableInPolyTime_watersKeyPairOfExps :
    ComputableInPolyTime
      (fun p : KeyExpInput P =>
        watersKeyPairOfExps P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encKeyExpInput P) (encProd encBits encBits) := by
  unfold watersKeyPairOfExps
  have hp := ComputableInPolyTime.id' (encIn := encKeyExpInput P)
  have hn := hp.fst'
  have hd := hp.snd'.fst'
  have ha := hp.snd'.snd'.fst'
  have hb := hp.snd'.snd'.snd'.fst'
  have hα' := hp.snd'.snd'.snd'.snd'.fst'
  have hαs := hp.snd'.snd'.snd'.snd'.snd'
  have hg := P.G₀.computableInPolyTime_encode_generator hd
  have hg1 : ComputableInPolyTime (fun p : KeyExpInput P =>
      P.G₀.smul (p.2.1, p.2.2.1, P.G₀.encode p.2.1 (P.G₀.generator p.2.1)))
      (encKeyExpInput P) encBits :=
    P.G₀.computableInPolyTime_smul.comp (hd.prod (ha.prod hg))
  have hg2 : ComputableInPolyTime (fun p : KeyExpInput P =>
      P.G₀.smul (p.2.1, p.2.2.2.1, P.G₀.encode p.2.1 (P.G₀.generator p.2.1)))
      (encKeyExpInput P) encBits :=
    P.G₀.computableInPolyTime_smul.comp (hd.prod (hb.prod hg))
  have hu' : ComputableInPolyTime (fun p : KeyExpInput P =>
      P.G₀.smul (p.2.1, p.2.2.2.2.1, P.G₀.encode p.2.1 (P.G₀.generator p.2.1)))
      (encKeyExpInput P) encBits :=
    P.G₀.computableInPolyTime_smul.comp (hd.prod (hα'.prod hg))
  have hsk : ComputableInPolyTime (fun p : KeyExpInput P =>
      P.G₀.smul (p.2.1, p.2.2.1 * p.2.2.2.1, P.G₀.encode p.2.1 (P.G₀.generator p.2.1)))
      (encKeyExpInput P) encBits :=
    P.G₀.computableInPolyTime_smul.comp (hd.prod ((ha.binary_mul' hb).prod hg))
  have hus : ComputableInPolyTime (fun p : KeyExpInput P =>
      p.2.2.2.2.2.map fun αi => P.G₀.smul (p.2.1, αi,
        P.G₀.encode p.2.1 (P.G₀.generator p.2.1))) (encKeyExpInput P) (encList encBits) :=
    ComputableInPolyTime.mapWith
      (P.G₀.computableInPolyTime_smul.comp
        ((ComputableInPolyTime.fst P.G₀.encDesc encNat).prod
          ((ComputableInPolyTime.snd P.G₀.encDesc encNat).prod
            (P.G₀.computableInPolyTime_encode_generator
              (ComputableInPolyTime.fst P.G₀.encDesc encNat)))))
      hd hαs
  exact ((encWatersPK_mk_polyTime hn hg1 hg2 hu' hus).encoding_comp).prod
    ((encWatersSK_mk_polyTime hn hsk hu' hus).encoding_comp)

/-- Deterministic word-level Waters signature from explicit exponent `r`. -/
@[expose] def watersSignWithNonce (d : P.G₀.Desc) (sk : WatersSK) (msg : List Bool) (r : ℕ) :
    List Bool :=
  let hWord := watersHashWord P d sk.uPrimeWord sk.uWords msg
  let skElem := watersSanitizeElem P d sk.skElemWord
  let gWord := P.G₀.encode d (P.G₀.generator d)
  let sig1Word := P.G₀.add (d, skElem, P.G₀.smul (d, r, hWord))
  let sig2Word := P.G₀.smul (d, r, gWord)
  encWatersSig ⟨sig1Word, sig2Word⟩

@[fun_prop] theorem computableInPolyTime_watersSignWithNonce {description : ℕ → P.G₀.Desc}
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ =>
        watersSignWithNonce P (description (watersSKDecoder.decode q.1.1).secParam)
          (watersSKDecoder.decode q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encBits) encNat) encBits := by
  unfold watersSignWithNonce
  have hq := ComputableInPolyTime.id' (encIn := encProd (encProd encBits encBits) encNat)
  have hsk : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ =>
      watersSKDecoder.decode q.1.1) (encProd (encProd encBits encBits) encNat) encWatersSK :=
    computableInPolyTime_watersSKDecode.comp hq.fst'.fst'
  have hd : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ =>
      description (watersSKDecoder.decode q.1.1).secParam)
      (encProd (encProd encBits encBits) encNat) P.G₀.encDesc :=
    hDesc.comp (encWatersSK_secParam_polyTime hsk)
  have hh := computableInPolyTime_watersHashWord P hd (encWatersSK_uPrimeWord_polyTime hsk)
    (encWatersSK_uWords_polyTime hsk) hq.fst'.snd'
  have hske := computableInPolyTime_watersSanitizeElem P hd (encWatersSK_skElemWord_polyTime hsk)
  have hg := P.G₀.computableInPolyTime_encode_generator hd
  have hs1 := P.G₀.computableInPolyTime_add.comp
    (hd.prod (hske.prod (P.G₀.computableInPolyTime_smul.comp (hd.prod (hq.snd'.prod hh)))))
  have hs2 := P.G₀.computableInPolyTime_smul.comp (hd.prod (hq.snd'.prod hg))
  exact (encWatersSig_mk_polyTime hs1 hs2).encoding_comp

/-- Waters key generation at security parameter `n` for group description `description n`. -/
@[expose] noncomputable def watersKeyGen (description : ℕ → P.G₀.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d := description n
  let a ← P.G₀.sampleExp n d
  let b ← P.G₀.sampleExp n d
  let α' ← P.G₀.sampleExp n d
  let αs ← (P.G₀.sampleExp n d).replicate n
  return watersKeyPairOfExps P n d a b α' αs

/-- Waters signing algorithm taking encoded secret key `skWord` and message `msg`. -/
@[expose] noncomputable def watersSign (description : ℕ → P.G₀.Desc) (skWord msg : List Bool) :
    ProbComp (List Bool) :=
  let sk := watersSKDecoder.decode skWord
  if skWord == encWatersSK sk then do
    let r ← P.G₀.sampleExp sk.secParam (description sk.secParam)
    return watersSignWithNonce P (description sk.secParam) sk msg r
  else
    return []

/-- Canonical pairing-based Waters verification on `(pkWord, msg, sigWord)`. -/
@[expose] def watersVerify (description : ℕ → P.G₀.Desc) (pkWord msg sigWord : List Bool) : Bool :=
  let pk := watersPKDecoder.decode pkWord
  let sig := watersSigDecoder.decode sigWord
  let d := description pk.secParam
  (pkWord == encWatersPK pk) &&
  (sigWord == encWatersSig sig) &&
  (msg.length == pk.uWords.length) &&
  P.isElem₀ (d, pk.g1Word) &&
  P.isElem₀ (d, pk.g2Word) &&
  P.isElem₀ (d, pk.uPrimeWord) &&
  pk.uWords.all (fun w => P.isElem₀ (d, w)) &&
  P.isElem₀ (d, sig.sig1Word) &&
  P.isElem₀ (d, sig.sig2Word) &&
  let gWord := P.G₀.encode d (P.G₀.generator d)
  let hWord := watersHashWord P d pk.uPrimeWord pk.uWords msg
  let lhs := P.pairEncoded (d, sig.sig1Word, gWord)
  let rhs := P.GT.add (d, P.pairEncoded (d, pk.g1Word, pk.g2Word),
    P.pairEncoded (d, hWord, sig.sig2Word))
  lhs == rhs

/-! ### Efficiency certificates -/

theorem isPPTOn_watersKeyGen {description : ℕ → P.G₀.Desc}
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (watersKeyGen P description) := by
  have hs := P.G₀.isPPTOn_sampleExp ComputableInPolyTime.id' hDesc
  have hs1 : IsPPTOn (encProd encUnary encNat) encNat
      (fun a => P.G₀.sampleExp a.1 (description a.1)) :=
    hs.preprocess (ComputableInPolyTime.fst encUnary encNat)
  have hs2 : IsPPTOn (encProd (encProd encUnary encNat) encNat) encNat
      (fun a => P.G₀.sampleExp a.1.1 (description a.1.1)) :=
    hs.preprocess (ComputableInPolyTime.fst (encProd encUnary encNat) encNat).fst'
  have hrep : IsPPTOn encUnary (encList encNat)
      (fun n => (P.G₀.sampleExp n (description n)).replicate n) :=
    hs.replicate ComputableInPolyTime.id'
  have hrep3 : IsPPTOn (encProd (encProd (encProd encUnary encNat) encNat) encNat)
      (encList encNat)
      (fun a => (P.G₀.sampleExp a.1.1.1 (description a.1.1.1)).replicate a.1.1.1) :=
    hrep.preprocess
      (ComputableInPolyTime.fst (encProd (encProd encUnary encNat) encNat) encNat).fst'.fst'
  have hfin : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × List ℕ =>
        watersKeyPairOfExps P p.1.1.1.1 (description p.1.1.1.1)
          p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd encUnary encNat) encNat) encNat) (encList encNat))
      (encProd encBits encBits) := by
    have hp := ComputableInPolyTime.id' (encIn :=
      encProd (encProd (encProd (encProd encUnary encNat) encNat) encNat) (encList encNat))
    have hn := hp.fst'.fst'.fst'.fst'
    exact (computableInPolyTime_watersKeyPairOfExps P).comp
      (hn.prod ((hDesc.comp hn).prod
        (hp.fst'.fst'.fst'.snd'.prod (hp.fst'.fst'.snd'.prod (hp.fst'.snd'.prod hp.snd')))))
  exact (hs.bind_with (hs1.bind_with (hs2.bind_with (hrep3.bind_with hfin.isPPTOn))))

theorem isPPTOn_watersSign {description : ℕ → P.G₀.Desc}
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    IsPPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool => watersSign P description p.1 p.2) := by
  have hp := ComputableInPolyTime.id' (encIn := encProd encBits encBits)
  have hsk : ComputableInPolyTime (fun p : List Bool × List Bool => watersSKDecoder.decode p.1)
      (encProd encBits encBits) encWatersSK := by fun_prop
  have hcond : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.1 == encWatersSK (watersSKDecoder.decode p.1))
      (encProd encBits encBits) encBool :=
    hp.fst'.beq hsk.encoding_comp
  have hn : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (watersSKDecoder.decode p.1).secParam) (encProd encBits encBits) encUnary :=
    encWatersSK_secParam_polyTime hsk
  have hd : ComputableInPolyTime (fun p : List Bool × List Bool =>
      description (watersSKDecoder.decode p.1).secParam)
      (encProd encBits encBits) P.G₀.encDesc :=
    hDesc.comp hn
  have hsample := P.G₀.isPPTOn_sampleExp hn hd
  have hbranch : IsPPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool => do
        let sk := watersSKDecoder.decode p.1
        let r ← P.G₀.sampleExp sk.secParam (description sk.secParam)
        return watersSignWithNonce P (description sk.secParam) sk p.2 r) :=
    hsample.bind_with (computableInPolyTime_watersSignWithNonce P hDesc).isPPTOn
  exact hbranch.cond hcond ((ComputableInPolyTime.const ([] : List Bool)).isPPTOn)

@[fun_prop] theorem computableInPolyTime_watersVerify {description : ℕ → P.G₀.Desc}
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => watersVerify P description p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encBool := by
  unfold watersVerify
  have hp := ComputableInPolyTime.id' (encIn := encProd encBits (encProd encBits encBits))
  have hpk : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => watersPKDecoder.decode p.1)
      (encProd encBits (encProd encBits encBits)) encWatersPK := by fun_prop
  have hsig : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => watersSigDecoder.decode p.2.2)
      (encProd encBits (encProd encBits encBits)) encWatersSig := by fun_prop
  have hd : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool =>
        description (watersPKDecoder.decode p.1).secParam)
      (encProd encBits (encProd encBits encBits)) P.G₀.encDesc :=
    hDesc.comp (encWatersPK_secParam_polyTime hpk)
  have hus := encWatersPK_uWords_polyTime hpk
  have hall : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool =>
        (watersPKDecoder.decode p.1).uWords.all
          (fun w => P.isElem₀ (description (watersPKDecoder.decode p.1).secParam, w)))
      (encProd encBits (encProd encBits encBits)) encBool :=
    ComputableInPolyTime.allWith
      (P.computableInPolyTime_isElem₀_app (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _))
      hd hus
  have hg := P.G₀.computableInPolyTime_encode_generator hd
  have hh := computableInPolyTime_watersHashWord P hd (encWatersPK_uPrimeWord_polyTime hpk)
    hus hp.snd'.fst'
  have hlhs := P.computableInPolyTime_pairEncoded.comp
    (hd.prod ((encWatersSig_sig1Word_polyTime hsig).prod hg))
  have hrhs := P.GT.computableInPolyTime_add.comp
    (hd.prod
      ((P.computableInPolyTime_pairEncoded.comp
        (hd.prod ((encWatersPK_g1Word_polyTime hpk).prod (encWatersPK_g2Word_polyTime hpk)))).prod
      (P.computableInPolyTime_pairEncoded.comp
        (hd.prod (hh.prod (encWatersSig_sig2Word_polyTime hsig))))))
  exact (((((((((hp.fst'.beq hpk.encoding_comp).bool_and'
    (hp.snd'.snd'.beq hsig.encoding_comp)).bool_and'
    ((ComputableInPolyTime.length_bits.comp hp.snd'.fst').beq
      (ComputableInPolyTime.length_list' hus))).bool_and'
    (P.computableInPolyTime_isElem₀_app hd (encWatersPK_g1Word_polyTime hpk))).bool_and'
    (P.computableInPolyTime_isElem₀_app hd (encWatersPK_g2Word_polyTime hpk))).bool_and'
    (P.computableInPolyTime_isElem₀_app hd (encWatersPK_uPrimeWord_polyTime hpk))).bool_and'
    hall).bool_and'
    (P.computableInPolyTime_isElem₀_app hd (encWatersSig_sig1Word_polyTime hsig))).bool_and'
    (P.computableInPolyTime_isElem₀_app hd (encWatersSig_sig2Word_polyTime hsig))).bool_and'
    (hlhs.beq hrhs)

/-! ### Completeness and algebraic CDH extraction -/

private theorem encode_smul_companion_of_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (b : ZMod (F.order d)) :
    ∀ (C : F.Companion), C = F.self →
      F.encode d (b • F.generator d) = C.encode d (b • C.generator d) := by
  intro C hC
  subst hC
  rfl

private theorem pairing_smul_eq_of_sym (hSym : P.G₁ = P.G₀.self) (d : P.G₀.Desc)
    (a b : ZMod (P.G₀.order d)) :
    P.pairEncoded (d, P.G₀.encode d (a • P.G₀.generator d), P.G₀.encode d (b • P.G₀.generator d)) =
      P.GT.encode d ((a * b) • P.GT.generator d) := by
  rw [encode_smul_companion_of_eq P.G₀ d b P.G₁ hSym, P.pairEncoded_encode,
    P.pair_smul_generator_smul_generator]

/-- Verification equivalence on canonical public keys: `watersVerify` succeeds iff `sigWord`
decodes cleanly to `encWatersSig ⟨encode σ₁, encode σ₂⟩` with `msg.length = us.length` and the
bilinear equation holds in `P.GT`. -/
theorem watersVerify_eq_true_iff (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (n : ℕ) (g₁ g₂ u' : P.G₀.Carrier (description n))
    (us : List (P.G₀.Carrier (description n))) (msg sigWord : List Bool) :
    let pkWord := encWatersPK ⟨n, P.G₀.encode (description n) g₁,
      P.G₀.encode (description n) g₂, P.G₀.encode (description n) u',
      us.map (P.G₀.encode (description n))⟩
    watersVerify P description pkWord msg sigWord = true ↔
      msg.length = us.length ∧
      ∃ σ₁ σ₂ : P.G₀.Carrier (description n),
        sigWord = encWatersSig ⟨P.G₀.encode (description n) σ₁,
          P.G₀.encode (description n) σ₂⟩ ∧
        ∃ sg₁ sg₂ sg₀ : ZMod (P.G₀.order (description n)),
          g₁ = sg₁ • P.G₀.generator (description n) ∧
          g₂ = sg₂ • P.G₀.generator (description n) ∧
          watersHashElem P (description n) u' us msg = sg₀ • P.G₀.generator (description n) ∧
          ∃ s₁ s₂ : ZMod (P.G₀.order (description n)),
            σ₁ = s₁ • P.G₀.generator (description n) ∧
            σ₂ = s₂ • P.G₀.generator (description n) ∧
            s₁ = sg₁ * sg₂ + sg₀ * s₂ := by
  intro pkWord
  have hall : (us.map (P.G₀.encode (description n))).all
      (fun w => P.isElem₀ (description n, w)) = true :=
    List.all_eq_true.mpr (by simp only [List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, isElem₀_encode, implies_true])
  constructor
  · intro hv
    dsimp only [pkWord, watersVerify] at hv
    rw [watersPKDecoder.decode_enc] at hv
    simp only [beq_self_eq_true, Bool.true_and, List.length_map, isElem₀_encode, hall,
      Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨hsigCan, hlen⟩, he1⟩, he2⟩, hpair⟩
    obtain ⟨σ₁', _, hσ₁⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem he1
    obtain ⟨σ₂', _, hσ₂⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem he2
    let σ₁ : P.G₀.Carrier (description n) := σ₁'
    let σ₂ : P.G₀.Carrier (description n) := σ₂'
    change P.G₀.encode (description n) σ₁ = _ at hσ₁
    change P.G₀.encode (description n) σ₂ = _ at hσ₂
    have hsig_eq : sigWord = encWatersSig ⟨P.G₀.encode (description n) σ₁,
        P.G₀.encode (description n) σ₂⟩ := by
      rw [hsigCan, hσ₁, hσ₂]
    obtain ⟨sg₁, hsg₁⟩ := P.G₀.smul_generator_surjective (description n) g₁
    obtain ⟨sg₂, hsg₂⟩ := P.G₀.smul_generator_surjective (description n) g₂
    obtain ⟨sg₀, hsg₀⟩ := P.G₀.smul_generator_surjective (description n)
      (watersHashElem P (description n) u' us msg)
    obtain ⟨s₁, hs₁⟩ := P.G₀.smul_generator_surjective (description n) σ₁
    obtain ⟨s₂, hs₂⟩ := P.G₀.smul_generator_surjective (description n) σ₂
    dsimp only at hsg₁ hsg₂ hsg₀ hs₁ hs₂
    refine ⟨hlen, σ₁, σ₂, hsig_eq, sg₁, sg₂, sg₀, hsg₁.symm, hsg₂.symm, hsg₀.symm,
      s₁, s₂, hs₁.symm, hs₂.symm, ?_⟩
    rw [← hσ₁, ← hσ₂, watersHashWord_encode_eq, ← hsg₀, ← hsg₁, ← hsg₂, ← hs₁, ← hs₂,
      show P.G₀.encode (description n) (P.G₀.generator (description n)) =
        P.G₀.encode (description n)
          ((1 : ZMod (P.G₀.order (description n))) • P.G₀.generator (description n)) by simp,
      pairing_smul_eq_of_sym P hSym, pairing_smul_eq_of_sym P hSym, pairing_smul_eq_of_sym P hSym,
      P.GT.add_encode, (P.GT.encode_injective (description n)).eq_iff, ← add_smul] at hpair
    have hinj := P.GT.toFamily.smul_generator_injective (description n) hpair
    simpa only [mul_one] using hinj
  · rintro ⟨hlen, σ₁, σ₂, rfl, sg₁, sg₂, sg₀, rfl, rfl, hh, s₁, s₂, rfl, rfl, heq⟩
    dsimp only [pkWord, watersVerify]
    rw [watersPKDecoder.decode_enc, watersSigDecoder.decode_enc]
    simp only [beq_self_eq_true, Bool.true_and, List.length_map, hlen, isElem₀_encode, hall,
      Bool.and_self]
    rw [watersHashWord_encode_eq, hh,
      show P.G₀.encode (description n) (P.G₀.generator (description n)) =
        P.G₀.encode (description n)
          ((1 : ZMod (P.G₀.order (description n))) • P.G₀.generator (description n)) by simp,
      pairing_smul_eq_of_sym P hSym, pairing_smul_eq_of_sym P hSym, pairing_smul_eq_of_sym P hSym,
      P.GT.add_encode, beq_iff_eq, (P.GT.encode_injective (description n)).eq_iff, ← add_smul, heq,
      mul_one]

/-- Perfect completeness of Waters signatures on `n`-bit messages under symmetric pairings. -/
theorem watersVerify_sign (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (watersKeyGen P description n)).support)
    (msg : List Bool) (hmsg : msg.length = n)
    (sigWord : List Bool)
    (hsig : sigWord ∈ (ProbComp.eval (watersSign P description keys.2 msg)).support) :
    watersVerify P description keys.1 msg sigWord = true := by
  simp only [watersKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hkeys
  rcases hkeys with ⟨a, _, b, _, α', _, αs, hαs, rfl⟩
  have hlen_αs : αs.length = n := ((ProbComp.mem_support_replicate_iff n _ αs).mp hαs).1
  dsimp only [watersKeyPairOfExps] at hsig ⊢
  let d := description n
  let g := P.G₀.generator d
  let α : ZMod (P.G₀.order d) := (a : ZMod (P.G₀.order d))
  let β : ZMod (P.G₀.order d) := (b : ZMod (P.G₀.order d))
  let u' : P.G₀.Carrier d := (α' : ZMod (P.G₀.order d)) • g
  let us : List (P.G₀.Carrier d) := αs.map fun (αi : ℕ) => (αi : ZMod (P.G₀.order d)) • g
  have hus_enc : (αs.map fun (αi : ℕ) => P.G₀.smul (d, αi, P.G₀.encode d g)) =
      us.map (P.G₀.encode d) := by
    simp only [us, List.map_map]
    exact List.map_congr_left fun αi _ => P.G₀.smul_encode d αi g
  have hpk_eq :
      encWatersPK ⟨n, P.G₀.smul (d, a, P.G₀.encode d g), P.G₀.smul (d, b, P.G₀.encode d g),
        P.G₀.smul (d, α', P.G₀.encode d g),
        αs.map fun αi => P.G₀.smul (d, αi, P.G₀.encode d g)⟩ =
        encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g), P.G₀.encode d u',
          us.map (P.G₀.encode d)⟩ := by
    rw [P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.smul_encode, hus_enc]
  have hsk_eq :
      encWatersSK ⟨n, P.G₀.smul (d, a * b, P.G₀.encode d g),
        P.G₀.smul (d, α', P.G₀.encode d g),
        αs.map fun αi => P.G₀.smul (d, αi, P.G₀.encode d g)⟩ =
        encWatersSK ⟨n, P.G₀.encode d ((α * β) • g), P.G₀.encode d u',
          us.map (P.G₀.encode d)⟩ := by
    rw [P.G₀.smul_encode, Nat.cast_mul, P.G₀.smul_encode, hus_enc]
  rw [hsk_eq] at hsig
  dsimp only [watersSign] at hsig
  rw [watersSKDecoder.decode_enc] at hsig
  simp only [beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, watersSignWithNonce] at hsig
  rcases hsig with ⟨r, _, rfl⟩
  obtain ⟨ξ, hξ⟩ := P.G₀.smul_generator_surjective d (watersHashElem P d u' us msg)
  dsimp only at hξ
  let ρ : ZMod (P.G₀.order d) := (r : ZMod (P.G₀.order d))
  have hsig_eq :
      encWatersSig
          ⟨P.G₀.add (d, watersSanitizeElem P d (P.G₀.encode d ((α * β) • g)),
            P.G₀.smul (d, r, watersHashWord P d (P.G₀.encode d u') (us.map (P.G₀.encode d)) msg)),
            P.G₀.smul (d, r, P.G₀.encode d g)⟩ =
        encWatersSig
          ⟨P.G₀.encode d ((α * β + ρ * ξ) • g), P.G₀.encode d (ρ • g)⟩ := by
    rw [watersHashWord_encode_eq, watersSanitizeElem_encode, P.G₀.smul_encode, P.G₀.add_encode,
      P.G₀.smul_encode, ← hξ, smul_smul, ← add_smul]
  rw [hpk_eq, hsig_eq]
  exact (watersVerify_eq_true_iff P hSym description n (α • g) (β • g) u' us msg
    (encWatersSig ⟨P.G₀.encode d ((α * β + ρ * ξ) • g), P.G₀.encode d (ρ • g)⟩)).mpr
    ⟨hmsg.trans (by simp [us, hlen_αs]), (α * β + ρ * ξ) • g, ρ • g, rfl, α, β, ξ, rfl, rfl,
      hξ.symm, α * β + ρ * ξ, ρ, rfl, rfl, by ring⟩

/-- Algebraic CDH extraction from a verifying Waters forgery when the Waters coefficient
`F(M*) = 0` in `ZMod p` (so `H_W(M*) = J * g`). -/
theorem cdhExtract_of_watersVerify (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (n : ℕ) (α β J : ZMod (P.G₀.order (description n)))
    (u' : P.G₀.Carrier (description n)) (us : List (P.G₀.Carrier (description n)))
    (msg sigWord : List Bool)
    (hHash : watersHashElem P (description n) u' us msg = J • P.G₀.generator (description n))
    (hver : watersVerify P description
      (encWatersPK ⟨n, P.G₀.encode (description n) (α • P.G₀.generator (description n)),
        P.G₀.encode (description n) (β • P.G₀.generator (description n)),
        P.G₀.encode (description n) u', us.map (P.G₀.encode (description n))⟩)
      msg sigWord = true) :
    let d := description n
    let sig := watersSigDecoder.decode sigWord
    ∃ σ₁ σ₂ : P.G₀.Carrier d,
      sig = ⟨P.G₀.encode d σ₁, P.G₀.encode d σ₂⟩ ∧
      σ₁ - J • σ₂ = (α * β) • P.G₀.generator d := by
  have heq := (watersVerify_eq_true_iff P hSym description n _ _ u' us msg sigWord).mp hver
  rcases heq with ⟨-, σ₁, σ₂, rfl, sg₁, sg₂, sg₀, hsg₁, hsg₂, hh, s₁, s₂, hs₁, hs₂, heqn⟩
  refine ⟨σ₁, σ₂, watersSigDecoder.decode_enc _, ?_⟩
  have h1 : sg₁ = α := P.G₀.smul_generator_injective _ hsg₁.symm
  have h2 : sg₂ = β := P.G₀.smul_generator_injective _ hsg₂.symm
  have h0 : sg₀ = J := P.G₀.smul_generator_injective _ (hh.symm.trans hHash)
  rw [hs₁, hs₂, smul_smul, ← sub_smul, heqn, h1, h2, h0, add_sub_cancel_right]

/-! ### Bundled `SignatureScheme` and `WordSignatureScheme` -/

/-- Waters (2005) signature scheme packaged as a uniform `SignatureScheme` on `n`-bit messages
at security parameter `n`. -/
@[expose] noncomputable def watersSignatureScheme (hSym : P.G₁ = P.G₀.self)
    (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) : SignatureScheme where
  keyGen := watersKeyGen P description
  sign := watersSign P description
  verify := watersVerify P description
  keyGen_ppt := isPPTOn_watersKeyGen P hDesc
  sign_ppt := isPPTOn_watersSign P hDesc
  verify_polyTime := computableInPolyTime_watersVerify P hDesc
  verify_sign n keys hkeys msg hmsg sig hsig :=
    watersVerify_sign P hSym description n keys hkeys msg hmsg sig hsig

/-- Arbitrary-length `WordSignatureScheme` extension of `watersSignatureScheme` via
`HashAndSign.scheme` and any length-preserving collision-resistant `HashFamily H`. -/
@[expose] noncomputable def watersWordScheme (hSym : P.G₁ = P.G₀.self)
    (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length) : WordSignatureScheme :=
  HashAndSign.scheme (watersSignatureScheme P hSym description hDesc) H hH hlen

end SchemeDefs

end Cslib.Crypto.Waters
