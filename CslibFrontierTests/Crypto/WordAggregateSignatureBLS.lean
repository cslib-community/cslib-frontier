/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.WordAggregateSignature.BLS
public import CslibFrontierTests.Crypto.Pairing
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Tests for naive BLS aggregate signatures and the rogue-key attack

Exercises `Cslib.Crypto.WordAggregateSignatureScheme.naiveBLS` and
`Cslib.Crypto.WordAggregateSignatureScheme.rogueKeyForger` against a concrete decodable pairing
group family `decodablePrimePairing` wrapping `CslibFrontierTests.Crypto.Pairing.primePairing`:

1. Canonical decoding and membership boundary checks modulo `7` (`d7`).
2. Honest single-signature and two-signer aggregate verification (`ZMod 7`, `n = 1`), alongside
   negative boundary witnesses rejecting non-canonical signatures, malformed public keys, mismatched
   parameter tags, and mismatched key/message lengths.
3. A concrete rogue-key forgery witness (`skAdv = 2`, challenge `pk₁` with `sk₁ = 3`, fresh
   message `[false, true]`) passing `aggregateVerify` and `asigFresh` while failing individual
   `base.verify` under both `pk₁` and `pk₂`.
4. Full asymptotic completeness together with `¬ S.ASIG` on
   `(decodablePrimePairing, d7Schedule, ofBitsHash)`.
-/

public section

namespace CslibFrontierTests.Crypto.WordAggregateSignatureBLS

open Cslib Cslib.Crypto Cslib.Crypto.AggregateSignature Cslib.Crypto.WordAggregateSignatureScheme
  Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing

/-- Canonical membership predicate on `ZMod p.val` bit-string encodings: canonical little-endian
binary word strictly below `p.val`. -/
@[expose] def primeZModIsElem (p : PrimeDesc) (w : List Bool) : Bool :=
  (encNat (ofBits w) == w) && decide (ofBits w < p.val)

/-- Canonical decoder for `ZMod p.val` bit-string encodings modulo a `PrimeDesc`. -/
@[expose] def primeZModDecode (p : PrimeDesc) (w : List Bool) : Option (ZMod p.val) :=
  if primeZModIsElem p w then some (ofBits w : ZMod p.val) else none

/-- Decoding any canonical `ZMod p.val` encoding recovers the group element. -/
theorem primeZModDecode_encode (p : PrimeDesc) (x : ZMod p.val) :
    primeZModDecode p (primeFields.encode p x) = some x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  simp only [primeZModDecode, primeZModIsElem, ofBits_bits, encNat_apply, beq_self_eq_true,
    ZMod.val_lt, decide_true, Bool.and_self, ↓reduceIte, ZMod.natCast_zmod_val]

/-- Non-canonical `ZMod p.val` encodings are rejected by `primeZModDecode`. -/
theorem encode_eq_of_primeZModDecode_eq_some {p : PrimeDesc} {w : List Bool}
    {x : ZMod p.val} (h : primeZModDecode p w = some x) : w = primeFields.encode p x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  by_cases he : primeZModIsElem p w = true
  · simp only [primeZModDecode, he, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [primeZModIsElem, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
    simp only [ZMod.val_natCast_of_lt he.right, ← encNat_apply, he.left]
  · simp only [primeZModDecode, he, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

/-- Membership in `ZMod p.val` is computable in polynomial time. -/
theorem computableInPolyTime_primeZModIsElem :
    ComputableInPolyTime (fun p : PrimeDesc × List Bool => (primeZModDecode p.fst p.snd).isSome)
      (encProd encPrime encBits) encBool := by
  have his : (fun p : PrimeDesc × List Bool => (primeZModDecode p.fst p.snd).isSome) =
      fun p => primeZModIsElem p.fst p.snd := by
    funext p
    cases h : primeZModIsElem p.fst p.snd <;> simp [primeZModDecode, h]
  rw [his]
  have hp := ComputableInPolyTime.id' (encIn := encProd encPrime encBits)
  have hnat := ComputableInPolyTime.bitsToNat.comp hp.snd'
  have hcanon := ComputableInPolyTime.beq (ComputableInPolyTime.encoding_comp hnat) hp.snd'
  have hlt := ComputableInPolyTime.binary_lt' hnat (computableInPolyTime_val.comp hp.fst')
  exact hcanon.bool_and' hlt

/-- `CslibFrontierTests.Crypto.Pairing.primePairing` equipped with canonical polynomial-time
decoders for both source groups `G₀` and `G₁`. -/
abbrev decodablePrimePairing : BiDecodablePairingGroupFamily where
  toPairingGroupFamily := primePairing
  decode₀ := primeZModDecode
  decode₀_encode := primeZModDecode_encode
  encode₀_eq_of_decode₀_eq_some := encode_eq_of_primeZModDecode_eq_some
  computableInPolyTime_isElem₀ := computableInPolyTime_primeZModIsElem
  decode₁ := primeZModDecode
  decode₁_encode := primeZModDecode_encode
  encode₁_eq_of_decode₁_eq_some := encode_eq_of_primeZModDecode_eq_some
  computableInPolyTime_isElem₁ := computableInPolyTime_primeZModIsElem

/-- Constant group-parameter schedule selecting `ZMod 7`. -/
abbrev d7Schedule : ℕ → PrimeDesc := fun _ => d7

/-- `d7Schedule` is computable in polynomial time. -/
theorem computableInPolyTime_d7Schedule :
    ComputableInPolyTime d7Schedule encUnary encPrime :=
  ComputableInPolyTime.const d7

/-- Deterministic polynomial-time hash mapping message bits to `ZMod p.val` via `ofBits`. -/
@[expose] def ofBitsHash (p : PrimeDesc) (m : List Bool) : ZMod p.val :=
  (ofBits m : ZMod p.val)

/-- `ofBitsHash` produces encoded `primeFields` elements in polynomial time. -/
theorem computableInPolyTime_ofBitsHash :
    ComputableInPolyTime
      (fun p : PrimeDesc × List Bool => primeFields.encode p.fst (ofBitsHash p.fst p.snd))
      (encProd encPrime encBits) encBits := by
  have heq :
      (fun p : PrimeDesc × List Bool => primeFields.encode p.fst (ofBitsHash p.fst p.snd)) =
        fun p => encNat (ofBits p.snd % p.fst.val) := by
    funext p
    have : NeZero p.fst.val := ⟨p.fst.property.ne_zero⟩
    simp only [ofBitsHash, ZMod.val_natCast]
    rfl
  rw [heq]
  have hp := ComputableInPolyTime.id' (encIn := encProd encPrime encBits)
  exact ComputableInPolyTime.encoding_comp
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.bitsToNat.comp hp.snd')
      (computableInPolyTime_val.comp hp.fst'))

/-! ### Canonical decoding boundary checks (`d7`) -/

example : primeZModIsElem d7 [] = true := by decide
example : primeZModIsElem d7 [true] = true := by decide
example : primeZModIsElem d7 (6 : ℕ).bits = true := by decide
example : primeZModIsElem d7 [false] = false := by decide
example : primeZModIsElem d7 ((2 : ℕ).bits ++ [false]) = false := by decide
example : primeZModIsElem d7 (7 : ℕ).bits = false := by decide

/-! ### Concrete honest aggregation and rogue-key forgery witnesses (`n = 1`, `ZMod 7`) -/

/-- Test system parameter for `n = 1` over `ZMod 7`. -/
@[expose] def testParam : List Bool := encProd encUnary encPrime (1, d7)

/-- Target key word (`pk₁ = 3 • 1 mod 7`). -/
@[expose] def pk₁Word : List Bool := (3 : ℕ).bits

/-- Target public key (`n = 1`, `sk₁ = 3`). -/
@[expose] def pk₁ : List Bool := encProd encUnary encBits (1, pk₁Word)

/-- Second honest public key word (`pk₂ = 5 • 1 mod 7`). -/
@[expose] def pk₂Word : List Bool := (5 : ℕ).bits

/-- Second honest public key (`n = 1`, `sk₂ = 5`). -/
@[expose] def pk₂ : List Bool := encProd encUnary encBits (1, pk₂Word)

/-- First test message (`1`). -/
@[expose] def msg₁ : List Bool := [true]

/-- Second test message (`2`). -/
@[expose] def msg₂ : List Bool := [false, true]

/-- Signature of `msg₁` under `sk₁ = 3`. -/
@[expose] def sig₁ : List Bool := (3 : ℕ).bits

/-- Signature of `msg₂` under `sk₂ = 5` (`5 * 2 = 3 mod 7`). -/
@[expose] def sig₂ : List Bool := (3 : ℕ).bits

/-- Rogue key word `2 • 1 + 6 • pk₁` (`(2 - 3) mod 7 = 6`). -/
@[expose] def rogueWord : List Bool :=
  primeFields.add (d7, primeFields.smul (d7, 2, (1 : ℕ).bits),
    primeFields.smul (d7, 6, pk₁Word))

/-- Rogue public key (`n = 1`, `rogueWord`). -/
@[expose] def pkRogue : List Bool := encProd encUnary encBits (1, rogueWord)

/-- Forged aggregate signature `2 • H(msg₂)` (`4 mod 7`). -/
@[expose] def sigForge : List Bool := (4 : ℕ).bits

private theorem aggStep_prime7 (a s : ZMod d7.val) :
    blsAggregateStep decodablePrimePairing d7Schedule 1
      (some (primeFields.encode d7 a)) (primeFields.encode d7 s) =
      some (primeFields.encode d7 (a + s)) := by
  have his : decodablePrimePairing.G₀Dec.isElem (d7, primeFields.encode d7 s) = true :=
    decodablePrimePairing.G₀Dec.isElem_encode d7 s
  simp only [blsAggregateStep, d7Schedule, Option.elim_some, his, ↓reduceIte]
  exact congrArg some (primeFields.add_encode d7 a s)

private theorem verifyStep_prime7 (a : ZMod d7.val) (pkW : List Bool)
    (hpkW : primeZModIsElem d7 pkW = true) (m : List Bool) (pVal : ZMod d7.val)
    (hp : decodablePrimePairing.pairEncoded
      (d7, primeFields.encode d7 (ofBitsHash d7 m), pkW) = primeFields.encode d7 pVal) :
    blsAggregateVerifyStep decodablePrimePairing d7Schedule ofBitsHash 1
      (some (primeFields.encode d7 a)) (encProd encUnary encBits (1, pkW), m) =
      some (primeFields.encode d7 (a + pVal)) := by
  have hdrop : ((Decoder.bits.pair Decoder.bits).decode
      (encProd encUnary encBits (1, pkW))).snd = pkW := by
    simp only [Decoder.pair, encProd_apply, dropDelimited_delimit_append, Decoder.bits]
    rfl
  have his : decodablePrimePairing.G₁Dec.isElem (d7, pkW) = true := by
    have hsome : (primeZModDecode d7 pkW).isSome = true := by
      cases h : primeZModIsElem d7 pkW <;> simp [primeZModDecode, h] at hpkW ⊢
    exact hsome
  simp only [blsAggregateVerifyStep, d7Schedule, Option.elim_some, hdrop, beq_self_eq_true,
    his, Bool.and_self, ↓reduceIte]
  change some (primeFields.add (d7, primeFields.encode d7 a,
    decodablePrimePairing.pairEncoded (d7, primeFields.encode d7 (ofBitsHash d7 m), pkW))) = _
  rw [hp]
  exact congrArg some (primeFields.add_encode d7 a pVal)

private theorem rogueWord_eq : rogueWord = (6 : ℕ).bits := by
  have h1 : (1 : ℕ).bits = primeFields.encode d7 (1 : ZMod d7.val) := by decide
  have h3 : pk₁Word = primeFields.encode d7 (3 : ZMod d7.val) := by decide
  have h6 : (6 : ℕ).bits = primeFields.encode d7 (6 : ZMod d7.val) := by decide
  have hsum : ((2 : ℕ) : ZMod d7.val) • (1 : ZMod d7.val) +
      ((6 : ℕ) : ZMod d7.val) • (3 : ZMod d7.val) = 6 := by decide
  rw [rogueWord, h1, h3, primeFields.smul_encode, primeFields.smul_encode, primeFields.add_encode,
    hsum, ← h6]

private theorem aggSig12_eq :
    naiveBLSAggregateWord decodablePrimePairing d7Schedule testParam [sig₁, sig₂] =
      (6 : ℕ).bits := by
  have hidx : blsParamIdx testParam = 1 := by decide
  have h0 : (ZMod.val (0 : ZMod d7.val)).bits = primeFields.encode d7 (0 : ZMod d7.val) := rfl
  have h3 : sig₁ = primeFields.encode d7 (3 : ZMod d7.val) := by decide
  have h3' : sig₂ = primeFields.encode d7 (3 : ZMod d7.val) := by decide
  have h6 : primeFields.encode d7 ((0 : ZMod d7.val) + 3 + 3) = (6 : ℕ).bits := by decide
  simp only [naiveBLSAggregateWord, hidx, d7Schedule, List.foldl_cons, List.foldl_nil]
  rw [h0, h3, aggStep_prime7, h3', aggStep_prime7, Option.getD_some, h6]

/-- Concrete check (`ZMod 7`, `n = 1`): both individual signatures verify and their naive BLS
aggregate signature `(6 : ℕ).bits` verifies via `aggregateVerify`. -/
theorem honest_single_and_aggregate_decide :
    (blsBase decodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
        ofBitsHash computableInPolyTime_ofBitsHash).verify pk₁ msg₁ sig₁ = true ∧
      (blsBase decodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
          ofBitsHash computableInPolyTime_ofBitsHash).verify pk₂ msg₂ sig₂ = true ∧
      (naiveBLS decodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
          ofBitsHash computableInPolyTime_ofBitsHash).aggregateVerify testParam [pk₁, pk₂]
          [msg₁, msg₂]
          (naiveBLSAggregateWord decodablePrimePairing d7Schedule testParam [sig₁, sig₂]) =
        true := by
  have hb1 : blsBaseVerify decodablePrimePairing d7Schedule ofBitsHash pk₁ msg₁ sig₁ = true := by
    decide
  have hb2 : blsBaseVerify decodablePrimePairing d7Schedule ofBitsHash pk₂ msg₂ sig₂ = true := by
    decide
  have hidx : blsParamIdx testParam = 1 := by decide
  have h0 : (ZMod.val (0 : ZMod d7.val)).bits = primeFields.encode d7 (0 : ZMod d7.val) := rfl
  have hp1 : decodablePrimePairing.pairEncoded
      (d7, primeFields.encode d7 (ofBitsHash d7 msg₁), pk₁Word) =
      primeFields.encode d7 (3 : ZMod d7.val) := by
    decide
  have hp2 : decodablePrimePairing.pairEncoded
      (d7, primeFields.encode d7 (ofBitsHash d7 msg₂), pk₂Word) =
      primeFields.encode d7 (3 : ZMod d7.val) := by
    decide
  have hag : naiveBLSAggregateVerify decodablePrimePairing d7Schedule ofBitsHash testParam
      [pk₁, pk₂] [msg₁, msg₂] (6 : ℕ).bits = true := by
    simp only [naiveBLSAggregateVerify, hidx, d7Schedule, List.zip_cons_cons, List.zip_nil_right,
      List.foldl_cons, List.foldl_nil, pk₁, pk₂]
    rw [h0, verifyStep_prime7 0 pk₁Word (by decide) msg₁ 3 hp1,
      verifyStep_prime7 (0 + 3) pk₂Word (by decide) msg₂ 3 hp2]
    decide
  rw [blsBase_verify_eq, naiveBLS_aggregateVerify_eq, aggSig12_eq]
  exact ⟨hb1, hb2, hag⟩

/-- Concrete rogue-key forgery witness (`ZMod 7`, `n = 1`): `pkRogue` with aggregate signature
`sigForge` passes `aggregateVerify` and `asigFresh`, while failing individual `base.verify` under
both `pk₁` and `pkRogue`. -/
theorem concrete_rogue_key_forgery_witness :
    (naiveBLS decodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
        ofBitsHash computableInPolyTime_ofBitsHash).aggregateVerify testParam [pk₁, pkRogue]
        [msg₂, msg₂] sigForge = true ∧
      asigFresh pk₁ [pk₁, pkRogue] [msg₂, msg₂] [] = true ∧
      (blsBase decodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
          ofBitsHash computableInPolyTime_ofBitsHash).verify pk₁ msg₂ sigForge = false ∧
      (blsBase decodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
          ofBitsHash computableInPolyTime_ofBitsHash).verify pkRogue msg₂ sigForge = false := by
  have hidx : blsParamIdx testParam = 1 := by decide
  have h0 : (ZMod.val (0 : ZMod d7.val)).bits = primeFields.encode d7 (0 : ZMod d7.val) := rfl
  have hp1 : decodablePrimePairing.pairEncoded
      (d7, primeFields.encode d7 (ofBitsHash d7 msg₂), pk₁Word) =
      primeFields.encode d7 (6 : ZMod d7.val) := by
    decide
  have hp2 : decodablePrimePairing.pairEncoded
      (d7, primeFields.encode d7 (ofBitsHash d7 msg₂), (6 : ℕ).bits) =
      primeFields.encode d7 (5 : ZMod d7.val) := by
    decide
  have hag : naiveBLSAggregateVerify decodablePrimePairing d7Schedule ofBitsHash testParam
      [pk₁, pkRogue] [msg₂, msg₂] sigForge = true := by
    simp only [naiveBLSAggregateVerify, hidx, d7Schedule, List.zip_cons_cons, List.zip_nil_right,
      List.foldl_cons, List.foldl_nil, pk₁, pkRogue, rogueWord_eq]
    rw [h0, verifyStep_prime7 0 pk₁Word (by decide) msg₂ 6 hp1,
      verifyStep_prime7 (0 + 6) (6 : ℕ).bits (by decide) msg₂ 5 hp2]
    decide
  have hfresh : asigFresh pk₁ [pk₁, pkRogue] [msg₂, msg₂] [] = true := by
    simp only [pkRogue, rogueWord_eq]
    decide
  have hb1 : blsBaseVerify decodablePrimePairing d7Schedule ofBitsHash pk₁ msg₂ sigForge = false :=
    by decide
  have hb2 :
      blsBaseVerify decodablePrimePairing d7Schedule ofBitsHash pkRogue msg₂ sigForge = false := by
    simp only [pkRogue, rogueWord_eq]
    decide
  rw [blsBase_verify_eq, naiveBLS_aggregateVerify_eq]
  exact ⟨hag, hfresh, hb1, hb2⟩

/-- Boundary witnesses rejecting malformed signatures, bad tags, length mismatches, and params. -/
theorem negative_boundary_witnesses :
    naiveBLSAggregateVerify decodablePrimePairing d7Schedule ofBitsHash testParam [pk₁] [msg₁]
        [false] = false ∧
      naiveBLSAggregateVerify decodablePrimePairing d7Schedule ofBitsHash testParam [pk₁] [msg₁]
          ((7 : ℕ).bits) = false ∧
      naiveBLSAggregateVerify decodablePrimePairing d7Schedule ofBitsHash testParam
          [encProd encUnary encBits (1, [false])] [msg₁] sig₁ = false ∧
      naiveBLSAggregateVerify decodablePrimePairing d7Schedule ofBitsHash testParam
          [encProd encUnary encBits (2, pk₁Word)] [msg₁] sig₁ = false ∧
      naiveBLSAggregateVerify decodablePrimePairing d7Schedule ofBitsHash testParam [pk₁, pk₂]
          [msg₁] sig₁ = false ∧
      naiveBLSAggregateVerify decodablePrimePairing d7Schedule ofBitsHash
          (encProd encUnary encPrime (2, d7)) [pk₁] [msg₁] sig₁ = false := by
  decide

/-- On `(decodablePrimePairing, d7Schedule, ofBitsHash)`, `naiveBLS` satisfies aggregate
completeness for matching parameter tags while failing `WordAggregateSignatureScheme.ASIG`. -/
theorem decodablePrimePairing_complete_and_not_asig :
    (∀ {n : ℕ} {param : List Bool}
        (_ : param ∈
          (ProbComp.eval
            ((naiveBLS decodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
                computableInPolyTime_ofBitsHash).setup n)).support)
        {pks ms sigs : List (List Bool)},
        pks.length = ms.length → ms.length = sigs.length →
        (∀ pk ∈ pks, blsParamIdx pk = n) →
        (∀ (i : ℕ) (hi₁ : i < pks.length) (hi₂ : i < ms.length) (hi₃ : i < sigs.length),
          (naiveBLS decodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
            computableInPolyTime_ofBitsHash).base.verify pks[i] ms[i] sigs[i] = true) →
        ∀ {sigAg : List Bool},
          sigAg ∈
            (ProbComp.eval
              ((naiveBLS decodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
                  computableInPolyTime_ofBitsHash).aggregate param pks ms sigs)).support →
          (naiveBLS decodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
            computableInPolyTime_ofBitsHash).aggregateVerify param pks ms sigAg = true) ∧
      ¬ (naiveBLS decodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
          computableInPolyTime_ofBitsHash).ASIG :=
  ⟨fun hparam _ _ _ h₁ h₂ hpks hver _ hsig =>
      aggregateVerify_aggregate_naiveBLS decodablePrimePairing d7Schedule
        computableInPolyTime_d7Schedule ofBitsHash computableInPolyTime_ofBitsHash
        hparam h₁ h₂ hpks hver hsig,
    not_asig_naiveBLS decodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
      computableInPolyTime_ofBitsHash⟩

end CslibFrontierTests.Crypto.WordAggregateSignatureBLS
