/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.Pairing.BLS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.Bits

/-! Shared fixture: the additive groups `ZMod p` of prime order `p` as a `PrimeOrderGroupFamily`,
exported for ordinary module clients. A discrete logarithm in these groups is read off the
encoding, since `α • 1` is encoded by the residue of `α`, so no hardness assumption holds for
them: they show only that the structure is inhabited and that its encodings compute. The same
groups with their canonical decoder (`primeDecodableFields`) and with multiplication as a pairing
(`primeDecodablePairing`) are the fixture of the pairing-based tests. -/

public section

namespace CslibFrontierTests.Crypto.PrimeFieldGroups

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-- Primes, as public group parameters. -/
abbrev PrimeDesc : Type := {p : ℕ // p.Prime}

/-- A prime is encoded by its binary digits. -/
abbrev encPrime : PrimeDesc ↪ List Bool :=
  (Function.Embedding.subtype _).trans encNat

theorem computableInPolyTime_val :
    ComputableInPolyTime (Subtype.val : PrimeDesc → ℕ) encPrime encNat :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Addition modulo `p` of binary residues. -/
def primeAdd : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x + ofBits y) % p.val).bits

/-- Multiplication modulo `p` of a binary residue by a natural number. -/
def primeSMul : PrimeDesc × ℕ × List Bool → List Bool
  | (p, a, x) => (a * ofBits x % p.val).bits

/-- The additive groups `ZMod p` of prime order `p`, with generator `1` and residues encoded in
binary. -/
abbrev primeFields : PrimeOrderGroupFamily where
  Desc := PrimeDesc
  encDesc := encPrime
  order p := p.val
  prime_order p := p.property
  Carrier p := ZMod p.val
  generator _ := 1
  card_carrier p := Nat.card_zmod p.val
  generator_ne_zero p := by
    have := Fact.mk p.property
    exact one_ne_zero
  encode _ x := x.val.bits
  encode_injective p x y h := by
    have : NeZero p.val := ⟨p.property.ne_zero⟩
    exact ZMod.val_injective _ (encNat.injective h)
  add := primeAdd
  add_encode p x y := by
    have : NeZero p.val := ⟨p.property.ne_zero⟩
    simp only [primeAdd, ofBits_bits, ZMod.val_add]
  smul := primeSMul
  smul_encode p a x := by
    have : NeZero p.val := ⟨p.property.ne_zero⟩
    simp only [primeSMul, ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast,
      Nat.mod_mul_mod]
  computableInPolyTime_order := computableInPolyTime_val
  computableInPolyTime_generator := by
    simp only [ZMod.val_one_eq_one_mod]
    exact (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1)
      computableInPolyTime_val).encoding_comp
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (computableInPolyTime_val.comp hp.fst')).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encPrime (encProd encNat encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (computableInPolyTime_val.comp hp.fst')).encoding_comp

/-! ### Decodable pairing fixture over `primeFields` -/

section DecodablePairing

open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.PairingGroupFamily
open Cslib.Crypto.DecodablePairingGroupFamily

/-- Canonical decoder for `primeFields`: accepts `w` iff it equals the canonical binary encoding of
its reduced residue modulo `p.1`. -/
@[expose] def primeDecode (p : PrimeDesc) (w : List Bool) : Option (ZMod p.val) :=
  if w == ((ofBits w % p.val).bits) then some (ofBits w : ZMod p.val) else none

theorem primeDecode_encode (p : PrimeDesc) (x : ZMod p.val) :
    primeDecode p (primeFields.encode p x) = some x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  have hxlt : x.val < p.val := ZMod.val_lt x
  simp only [primeDecode, ofBits_bits, Nat.mod_eq_of_lt hxlt, beq_self_eq_true,
    ↓reduceIte, ZMod.natCast_zmod_val]

theorem primeEncode_eq_of_decode_eq_some {p : PrimeDesc} {w : List Bool} {x : ZMod p.val}
    (h : primeDecode p w = some x) : w = primeFields.encode p x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  simp only [primeDecode] at h
  split at h
  · rename_i heq
    rw [Option.some.injEq] at h
    have hw : w = (ofBits w % p.val).bits := beq_iff_eq.mp heq
    have hval : x.val = ofBits w % p.val := by
      rw [← h, ZMod.val_natCast]
    simpa only [primeFields, hval] using hw
  · cases h

theorem computableInPolyTime_primeIsElem :
    ComputableInPolyTime (fun p : PrimeDesc × List Bool => (primeDecode p.1 p.2).isSome)
      (encProd encPrime encBits) encBool := by
  have h1 : ComputableInPolyTime (fun p : PrimeDesc × List Bool => p.1)
      (encProd encPrime encBits) encPrime := by fun_prop
  have h2 : ComputableInPolyTime (fun p : PrimeDesc × List Bool => p.2)
      (encProd encPrime encBits) encBits := by fun_prop
  have hmodBits :
      ComputableInPolyTime (fun p : PrimeDesc × List Bool => ((ofBits p.2 % p.1.val).bits))
        (encProd encPrime encBits) encBits :=
    ((Decoder.nat.computableInPolyTime.comp h2).binary_mod'
      (computableInPolyTime_val.comp h1)).encoding_comp
  refine (h2.beq hmodBits).of_enc_eq fun p => ?_
  dsimp only [primeDecode]
  cases hbeq : p.2 == ((ofBits p.2 % p.1.val).bits) <;> simp

/-- `primeFields` equipped with its canonical bit-string decoder and polynomial-time membership
test. -/
abbrev primeDecodableFields : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := primeFields
  decode := primeDecode
  decode_encode := primeDecode_encode
  encode_eq_of_decode_eq_some := primeEncode_eq_of_decode_eq_some
  computableInPolyTime_isElem := computableInPolyTime_primeIsElem

/-- Multiplication modulo `p` of two binary residues: the encoded pairing of
`primeDecodablePairing`. -/
@[expose] def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Symmetric decodable pairing family over `ZMod p` (`G₀ = G₁ = GT = ZMod p` with generator `1`
and pairing `(u, v) ↦ u * v`). -/
abbrev primeDecodablePairing : DecodablePairingGroupFamily :=
  DecodablePairingGroupFamily.ofDecodable primeDecodableFields primeFields.self primeFields.self
    (fun d => LinearMap.mul (ZMod d.val) (ZMod d.val))
    (fun _ => by simp [primeDecodableFields, primeFields, self])
    primePairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp [primePairEncoded, primeFields, self, primeDecodableFields, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

end DecodablePairing

end CslibFrontierTests.Crypto.PrimeFieldGroups
