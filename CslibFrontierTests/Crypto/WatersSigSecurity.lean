/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.WatersSig
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Tactic.NormNum.Prime

/-!
# Waters (2005) Standard-Model Signatures: Clients and Boundary Tests

An ordinary `module` client of `CslibFrontier.Crypto.Computational.WatersSig`:

1. **Decodable pairing fixture:** constructs `primeDecodableFields` and
   `primeDecodablePairing` (`DecodablePairingGroupFamily`) over the prime-order additive groups
   `ZMod p` from `CslibFrontierTests.Crypto.PrimeFieldGroups`, with `G₁ = G₀.self`.
2. **Encodings, execution, and rejection boundaries:** verifies decoder round-trips
   (`watersPKDecoder`, `watersSKDecoder`, `watersSigDecoder`), concrete `ZMod 7` signing and
   `watersVerify` acceptance, rejection of wrong messages, wrong lengths, tampered signatures,
   non-canonical bitstrings, and out-of-range residues, plus `watersVerify_sign`.
3. **Waters counting bounds:** checks concrete `watersF`, `watersJMod`,
   `watersF_intCast_eq_zero_iff`, and `inv_le_prob_watersGood`.
4. **Adaptive forger and asymptotic endpoints:** certifies an adaptive `IsOraclePPT` forger and
   instantiates `CDH.eufCma_watersSignatureScheme`, `CoCDH.eufCma_watersSignatureScheme`, and
   `CDH.eufCma_watersWordScheme`.
5. **Axiom guards:** locks the axiom footprint of headline theorems to
   `[propext, Classical.choice, Quot.sound]`.
-/

set_option linter.privateModule false

noncomputable section

namespace CslibFrontierTests.Crypto.WatersSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DecodablePairingGroupFamily
open Cslib.Crypto.Waters Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-! ### Decodable symmetric pairing fixture over `primeFields` -/

/-- Canonical decoder for `primeFields`: accepts `w` iff it equals the canonical binary encoding of
its reduced residue modulo `p.val`. -/
private def primeDecode (p : PrimeDesc) (w : List Bool) : Option (ZMod p.val) :=
  if w == ((ofBits w % p.val).bits) then some (ofBits w : ZMod p.val) else none

private theorem primeDecode_encode (p : PrimeDesc) (x : ZMod p.val) :
    primeDecode p (primeFields.encode p x) = some x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  have hxlt : x.val < p.val := ZMod.val_lt x
  simp only [primeDecode, ofBits_bits, Nat.mod_eq_of_lt hxlt, beq_self_eq_true,
    ↓reduceIte, ZMod.natCast_zmod_val]

private theorem primeEncode_eq_of_decode_eq_some {p : PrimeDesc} {w : List Bool} {x : ZMod p.val}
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

private theorem computableInPolyTime_primeIsElem :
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

private abbrev primeDecodableFields : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := primeFields
  decode := primeDecode
  decode_encode := primeDecode_encode
  encode_eq_of_decode_eq_some := primeEncode_eq_of_decode_eq_some
  computableInPolyTime_isElem := computableInPolyTime_primeIsElem

private def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

private abbrev primeDecodablePairing : DecodablePairingGroupFamily :=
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

private theorem primeDecodablePairing_sym :
    primeDecodablePairing.G₁ = primeDecodablePairing.G₀.self := rfl

private abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

private abbrev constD7 : ℕ → primeDecodablePairing.G₀.Desc := fun _ => d7

private theorem constD7_polyTime :
    ComputableInPolyTime constD7 encUnary primeDecodablePairing.G₀.encDesc :=
  ComputableInPolyTime.const _

/-! ### Wire decoders, concrete `ZMod 7` verification, and boundary checks -/

example (pk : WatersPK) : watersPKDecoder.decode (encWatersPK pk) = pk :=
  watersPKDecoder.decode_enc pk

example (sk : WatersSK) : watersSKDecoder.decode (encWatersSK sk) = sk :=
  watersSKDecoder.decode_enc sk

example (sig : WatersSig) : watersSigDecoder.decode (encWatersSig sig) = sig :=
  watersSigDecoder.decode_enc sig

-- Concrete Waters parameters over `ZMod 7`:
-- `n = 2`, `a = 2`, `b = 3` (`sk = 6`), `α' = 1`, `αs = [2, 4]`.
-- On `msg = [true, false]`, `H_W(msg) = 1 + 2 = 3`; with `r = 5`, `σ = (0, 5)` satisfies
-- `e(σ₁, 1) = 0 = 2 * 3 + 3 * 5 = e(g₁, g₂) + e(H_W(msg), σ₂)` modulo `7`.
private def pkD7 : List Bool :=
  (watersKeyPairOfExps primeDecodablePairing 2 d7 2 3 1 [2, 4]).1

private theorem pkD7_eq :
    pkD7 = encWatersPK ⟨2,
      primeDecodablePairing.G₀.encode d7 (2 : ZMod 7),
      primeDecodablePairing.G₀.encode d7 (3 : ZMod 7),
      primeDecodablePairing.G₀.encode d7 (1 : ZMod 7),
      [(2 : ZMod 7), (4 : ZMod 7)].map (primeDecodablePairing.G₀.encode d7)⟩ := by
  have hs (k : ℕ) : primeSMul (d7, k, (ZMod.val (1 : ZMod 7)).bits) =
      ((k : ZMod 7).val).bits := by
    have h := primeDecodablePairing.G₀.smul_encode d7 k (1 : ZMod 7)
    change primeSMul (d7, k, (ZMod.val (1 : ZMod 7)).bits) =
      (((k : ZMod 7) * (1 : ZMod 7)).val).bits at h
    simpa only [mul_one] using h
  change encWatersPK ⟨2,
      primeSMul (d7, 2, (ZMod.val (1 : ZMod 7)).bits),
      primeSMul (d7, 3, (ZMod.val (1 : ZMod 7)).bits),
      primeSMul (d7, 1, (ZMod.val (1 : ZMod 7)).bits),
      [primeSMul (d7, 2, (ZMod.val (1 : ZMod 7)).bits),
       primeSMul (d7, 4, (ZMod.val (1 : ZMod 7)).bits)]⟩ = _
  rw [hs 2, hs 3, hs 1, hs 4]
  rfl

private def sigD7Valid : List Bool :=
  encWatersSig ⟨primeDecodablePairing.G₀.encode d7 (0 : ZMod 7),
    primeDecodablePairing.G₀.encode d7 (5 : ZMod 7)⟩

example : watersHashWord primeDecodablePairing d7
    (primeDecodablePairing.G₀.encode d7 (1 : ZMod 7))
    ([(2 : ZMod 7), (4 : ZMod 7)].map (primeDecodablePairing.G₀.encode d7))
    [true, false] = primeDecodablePairing.G₀.encode d7 (3 : ZMod 7) := by
  rw [watersHashWord_encode_eq]
  congr 1

example : watersVerify primeDecodablePairing constD7 pkD7 [true, false] sigD7Valid = true := by
  rw [pkD7_eq]
  refine (watersVerify_eq_true_iff primeDecodablePairing primeDecodablePairing_sym constD7 2
    (2 : ZMod 7) (3 : ZMod 7) (1 : ZMod 7) [(2 : ZMod 7), (4 : ZMod 7)]
    [true, false] sigD7Valid).mpr ?_
  refine ⟨rfl, 0, 5, rfl, 2, 3, 3, by decide, by decide, by decide, 0, 5, by decide, by decide,
    by decide⟩

private theorem pkD7_verify_iff (msg sigWord : List Bool) :
    watersVerify primeDecodablePairing constD7 pkD7 msg sigWord = true ↔
      msg.length = 2 ∧
      ∃ σ₁ σ₂ : ZMod 7,
        sigWord = encWatersSig ⟨primeDecodablePairing.G₀.encode d7 σ₁,
          primeDecodablePairing.G₀.encode d7 σ₂⟩ ∧
        σ₁ = (2 : ZMod 7) * 3 +
          watersHashElem primeDecodablePairing d7 (1 : ZMod 7) [(2 : ZMod 7), (4 : ZMod 7)] msg *
            σ₂ := by
  have hv : watersVerify primeDecodablePairing constD7 (encWatersPK ⟨2,
      primeDecodablePairing.G₀.encode d7 (2 : ZMod 7),
      primeDecodablePairing.G₀.encode d7 (3 : ZMod 7),
      primeDecodablePairing.G₀.encode d7 (1 : ZMod 7),
      [(2 : ZMod 7), (4 : ZMod 7)].map (primeDecodablePairing.G₀.encode d7)⟩) msg sigWord = true ↔
      msg.length = [(2 : ZMod 7), 4].length ∧
      ∃ σ₁ σ₂ : ZMod 7,
        sigWord = encWatersSig ⟨primeDecodablePairing.G₀.encode d7 σ₁,
          primeDecodablePairing.G₀.encode d7 σ₂⟩ ∧
        ∃ sg₁ sg₂ sg₀ : ZMod 7,
          (2 : ZMod 7) = sg₁ • (1 : ZMod 7) ∧
          (3 : ZMod 7) = sg₂ • (1 : ZMod 7) ∧
          watersHashElem primeDecodablePairing d7 (1 : ZMod 7)
            [(2 : ZMod 7), (4 : ZMod 7)] msg = sg₀ • (1 : ZMod 7) ∧
          ∃ s₁ s₂ : ZMod 7,
            σ₁ = s₁ • (1 : ZMod 7) ∧
            σ₂ = s₂ • (1 : ZMod 7) ∧
            s₁ = sg₁ * sg₂ + sg₀ * s₂ :=
    watersVerify_eq_true_iff primeDecodablePairing primeDecodablePairing_sym constD7 2
      (2 : ZMod 7) (3 : ZMod 7) (1 : ZMod 7) [(2 : ZMod 7), (4 : ZMod 7)] msg sigWord
  rw [pkD7_eq, hv]
  constructor
  · rintro ⟨hlen, σ₁, σ₂, hsig, sg₁, sg₂, sg₀, hg₁, hg₂, hh, s₁, s₂, hs₁, hs₂, heq⟩
    refine ⟨hlen, σ₁, σ₂, hsig, ?_⟩
    rw [smul_eq_mul, mul_one] at hg₁ hg₂ hh hs₁ hs₂
    subst hg₁ hg₂ hs₁ hs₂
    rw [← hh] at heq
    exact heq
  · rintro ⟨hlen, σ₁, σ₂, hsig, heq⟩
    exact ⟨hlen, σ₁, σ₂, hsig, 2, 3,
      watersHashElem primeDecodablePairing d7 1 [2, 4] msg,
      by decide, by decide, by simp only [smul_eq_mul, mul_one],
      σ₁, σ₂, by simp only [smul_eq_mul, mul_one], by simp only [smul_eq_mul, mul_one], heq⟩

-- Negative boundary checks: wrong message, wrong message length, tampered signature,
-- non-canonical bitstring `[true, false]` (= 1), out-of-range residue `Nat.bits 8`, and unframed
-- signature word `[]` are all rejected.
example : watersVerify primeDecodablePairing constD7 pkD7 [false, true] sigD7Valid = false := by
  rw [Bool.eq_false_iff, ne_eq, pkD7_verify_iff]
  rintro ⟨_, σ₁, σ₂, hsig, heq⟩
  rcases WatersSig.mk.inj (encWatersSig.injective hsig) with ⟨h1, h2⟩
  have hσ₁ := primeDecodablePairing.G₀.encode_injective d7 h1
  have hσ₂ := primeDecodablePairing.G₀.encode_injective d7 h2
  subst hσ₁ hσ₂
  revert heq
  decide

example : watersVerify primeDecodablePairing constD7 pkD7 [true] sigD7Valid = false := by
  rw [Bool.eq_false_iff, ne_eq, pkD7_verify_iff]
  rintro ⟨hlen, _⟩
  contradiction

example : watersVerify primeDecodablePairing constD7 pkD7 [true, false]
    (encWatersSig ⟨primeDecodablePairing.G₀.encode d7 (1 : ZMod 7),
      primeDecodablePairing.G₀.encode d7 (5 : ZMod 7)⟩) = false := by
  rw [Bool.eq_false_iff, ne_eq, pkD7_verify_iff]
  rintro ⟨_, σ₁, σ₂, hsig, heq⟩
  rcases WatersSig.mk.inj (encWatersSig.injective hsig) with ⟨h1, h2⟩
  have hσ₁ := primeDecodablePairing.G₀.encode_injective d7 h1
  have hσ₂ := primeDecodablePairing.G₀.encode_injective d7 h2
  subst hσ₁ hσ₂
  revert heq
  decide

example : watersVerify primeDecodablePairing constD7 pkD7 [true, false]
    (encWatersSig ⟨Nat.bits 0, [true, false]⟩) = false := by
  rw [Bool.eq_false_iff, ne_eq, pkD7_verify_iff]
  rintro ⟨_, σ₁, σ₂, hsig, _⟩
  have hsig2 : [true, false] = (σ₂.val).bits :=
    congrArg WatersSig.sig2Word (encWatersSig.injective hsig)
  have hbits := congrArg ofBits hsig2
  rw [ofBits_bits] at hbits
  have hval : σ₂.val = 1 := by simpa [ofBits] using hbits.symm
  rw [hval] at hsig2
  contradiction

example : watersVerify primeDecodablePairing constD7 pkD7 [true, false]
    (encWatersSig ⟨Nat.bits 8, Nat.bits 5⟩) = false := by
  rw [Bool.eq_false_iff, ne_eq, pkD7_verify_iff]
  rintro ⟨_, σ₁, σ₂, hsig, _⟩
  have hsig1 : Nat.bits 8 = (σ₁.val).bits :=
    congrArg WatersSig.sig1Word (encWatersSig.injective hsig)
  have hbits := congrArg ofBits hsig1
  rw [ofBits_bits, ofBits_bits] at hbits
  have hlt : σ₁.val < 7 := ZMod.val_lt σ₁
  omega

example : watersVerify primeDecodablePairing constD7 pkD7 [true, false] [] = false := by
  rw [Bool.eq_false_iff, ne_eq, pkD7_verify_iff]
  rintro ⟨_, σ₁, σ₂, hsig, _⟩
  have hlen : (encWatersSig ⟨primeDecodablePairing.G₀.encode d7 σ₁,
      primeDecodablePairing.G₀.encode d7 σ₂⟩).length = 0 := by
    rw [← hsig]
    rfl
  simp only [encWatersSig_apply, length_encProd, encBits_apply] at hlen
  omega

-- Perfect completeness instantiation on `primeDecodablePairing` with `constD7`.
example (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (watersKeyGen primeDecodablePairing constD7 n)).support)
    (msg : List Bool) (hmsg : msg.length = n) (sigWord : List Bool)
    (hsig : sigWord ∈
      (ProbComp.eval (watersSign primeDecodablePairing constD7 keys.2 msg)).support) :
    watersVerify primeDecodablePairing constD7 keys.1 msg sigWord = true :=
  watersVerify_sign primeDecodablePairing primeDecodablePairing_sym constD7 n keys hkeys msg hmsg
    sigWord hsig

-- Algebraic CDH consequence of `watersVerify_eq_true_iff` on a canonical `d7` instance when the
-- Waters exponent sum evaluates to `0`.
example (a b r : ZMod 7) :
    let pkWord := encWatersPK ⟨2, primeDecodablePairing.G₀.encode d7 (a • (1 : ZMod 7)),
      primeDecodablePairing.G₀.encode d7 (b • (1 : ZMod 7)),
      primeDecodablePairing.G₀.encode d7 ((0 : ZMod 7) • (1 : ZMod 7)),
      [(0 : ZMod 7) • (1 : ZMod 7), (1 : ZMod 7) • (1 : ZMod 7)].map
        (primeDecodablePairing.G₀.encode d7)⟩
    let sigWord := encWatersSig ⟨primeDecodablePairing.G₀.encode d7 (a * b),
      primeDecodablePairing.G₀.encode d7 r⟩
    watersVerify primeDecodablePairing constD7 pkWord [true, false] sigWord = true := by
  intro pkWord sigWord
  refine (watersVerify_eq_true_iff primeDecodablePairing primeDecodablePairing_sym constD7 2
    (a • (1 : ZMod 7)) (b • (1 : ZMod 7)) ((0 : ZMod 7) • (1 : ZMod 7))
    [(0 : ZMod 7) • (1 : ZMod 7), (1 : ZMod 7) • (1 : ZMod 7)] [true, false] sigWord).mpr ?_
  refine ⟨rfl, a * b, r, rfl, a, b, 0, rfl, rfl, ?_, a * b, r, ?_, ?_, by ring⟩
  · simp only [watersHashElem, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
      List.foldl_nil, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_one, add_zero]
  · change a * b = (a * b) * 1
    ring
  · change r = r * 1
    ring

/-! ### Waters counting and modular equivalence bounds -/

example : watersF 4 1 1 [1, 2] [true, true] = 0 := by decide

example : watersF 4 2 1 [1, 3] [true, true] = -3 := by decide

example : watersJMod 3 [2, 4] 7 [true, false] = 5 := by decide

example : (watersF 4 1 1 [1, 2] [true, true] : ZMod 17) = 0 ↔
    watersF 4 1 1 [1, 2] [true, true] = 0 :=
  watersF_intCast_eq_zero_iff (p := 17) (n := 2) (K := 4) (m := 4) (k := 1) (x' := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) [1, 2] (by decide)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · decide
      · rw [List.mem_singleton.mp hx']
        decide)
    [true, true]

example :
    ((1 : ℝ) / (2 * 4 * 4)) ≤
      Pr[(PMF.uniformOfFintype (Fin 4)).bind fun k =>
        (PMF.uniformOfFintype (Fin 4)).bind fun x' =>
          (PMF.uniformOfFintype (Fin 2 → Fin 4)).bind fun x =>
            PMF.pure (decide (watersF 4 k.val x'.val (List.ofFn fun i => (x i).val)
                [true, false] = 0 ∧
              ∀ M ∈ [[false, false], [false, true]],
                watersF 4 k.val x'.val (List.ofFn fun i => (x i).val) M ≠ 0))] :=
  inv_le_prob_watersGood (n := 2) (K := 4) (m := 4) (by decide) (by decide)
    (Mstar := [true, false]) (by decide) (queried := [[false, false], [false, true]])
    (fun M hM => by
      rcases List.mem_cons.mp hM with rfl | hM'
      · decide
      · rw [List.mem_singleton.mp hM']
        decide)
    (by decide) (by decide)

/-! ### Adaptive `IsOraclePPT` forger and asymptotic security endpoints -/

/-- Adaptive 1-query forger: requests a 1-bit-truncated signature on `0ⁿ` and outputs `(1ⁿ, sig)`.
-/
private def watersAdaptiveForger (n : ℕ) (_pk : List Bool) :
    WordOracleComp Unit (List Bool × List Bool) := do
  let sig ← List.take 1 <$> ProbOracleComp.query ((), List.replicate n false)
  return (List.replicate n true, sig)

private theorem isOraclePPT_watersAdaptiveForger :
    IsOraclePPT (encProd encBits encBits) watersAdaptiveForger := by
  unfold IsOraclePPT watersAdaptiveForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  · fun_prop

-- Conditional instantiation of `CDH.eufCma_watersSignatureScheme` on `primeDecodablePairing`
-- (noting that CDH fails for fixed `constD7`) and general `DecodablePairingGroupFamily` endpoints.
example
    (hCDH : primeDecodablePairing.G₀.CDH fun n => PMF.pure (constD7 n)) :
    (watersSignatureScheme primeDecodablePairing primeDecodablePairing_sym constD7
      constD7_polyTime).EUFCMA ∧
    Negligible fun n => Game.succProbability (ProbComp.eval
      ((watersSignatureScheme primeDecodablePairing primeDecodablePairing_sym constD7
        constD7_polyTime).eufCmaGame watersAdaptiveForger n)) := by
  have heuf := CDH.eufCma_watersSignatureScheme primeDecodablePairing primeDecodablePairing_sym
    constD7 constD7_polyTime hCDH
  exact ⟨heuf, heuf.negligible watersAdaptiveForger isOraclePPT_watersAdaptiveForger⟩

example (P : DecodablePairingGroupFamily) (hSym : P.G₁ = P.G₀.self)
    (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (hCDH : P.G₀.CDH fun n => PMF.pure (description n))
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    (watersSignatureScheme P hSym description hDesc).EUFCMA ∧
    (watersSignatureScheme P hSym description hDesc).EUFCMA ∧
    (watersWordScheme P hSym description hDesc H hH.polyTime hH.length_eq).EUFCMA :=
  ⟨CDH.eufCma_watersSignatureScheme P hSym description hDesc hCDH,
   CoCDH.eufCma_watersSignatureScheme P hSym description hDesc hCoCDH,
   CDH.eufCma_watersWordScheme P hSym description hDesc hCDH hH⟩

/-! ### Axiom guards for headline results -/

/--
info: 'Cslib.Crypto.Waters.watersVerify_sign' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Waters.watersVerify_sign

/--
info: 'Cslib.Crypto.Waters.inv_le_prob_watersGood' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Waters.inv_le_prob_watersGood

/--
info: 'Cslib.Crypto.Waters.CDH.eufCma_watersSignatureScheme' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Waters.CDH.eufCma_watersSignatureScheme

/--
info: 'Cslib.Crypto.Waters.CoCDH.eufCma_watersSignatureScheme' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Waters.CoCDH.eufCma_watersSignatureScheme

/--
info: 'Cslib.Crypto.Waters.CDH.eufCma_watersWordScheme' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Waters.CDH.eufCma_watersWordScheme

end CslibFrontierTests.Crypto.WatersSigSecurity
