/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.HessIBS.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Tactic.NormNum.Prime

/-!
# Word-level Hess IBS and asymptotic EUF-ID-CMA security clients

An ordinary `module` client of `CslibFrontier.Crypto.Protocols.HessIBS.Scheme` and
`CslibFrontier.Crypto.Protocols.HessIBS.Security`:

1. **Decodable pairing fixture:** constructs `primeDecodableFields` and `primeDecodablePairing`
   over the additive prime-order groups `ZMod p` from `CslibFrontierTests.Crypto.PrimeFieldGroups`.
2. **Concrete word-level Hess IBS execution and encoding boundaries on `ZMod 7`:** exercises
   `encodeSig` / `decodeSig` round-trips, rejection of non-canonical bit encodings
   (`[true, false]`) and out-of-range residues (`Nat.bits 8` modulo `7`), signing and verification
   correctness (`hessVerifyCheckWord_hessSignCoreWord`), wrong-challenge / tampered-signature
   rejection, and word-level fork key extraction (`hessExtractKeyWord_of_fork`).
3. **Asymptotic `CoCDH.hessIBSEufIdCma` instantiation:** instantiates `CoCDH.hessIBSEufIdCma`
   both generically for any polynomial-time computable description sequence and concretely on
   `fun _ => d7`.
4. **Unconditional fixed-group nonvacuity witness:** constructs a zero-query `IsOraclePPTOn`
   forger `zeroSigForger` that outputs `([], [], encodeSig P d ⟨0, 0⟩)`, proves its exact winning
   probability in `hessIBSEufIdCmaGame` is `(P.G₀.order d : ℝ≥0)⁻¹` for every security parameter
   `n`, and derives `not_hessIBSEufIdCma_const : ¬ HessIBSEufIdCma P (fun _ => d)`.
5. **Axiom hygiene guards:** verifies via `#guard_msgs` + `#print axioms` that all main public
   word-level scheme, efficiency, reduction, and security theorems depend solely on Lean's standard
   axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option linter.privateModule false

noncomputable section

namespace CslibFrontierTests.Crypto.HessIBSSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DecodablePairingGroupFamily
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.HessIBS Cslib.Crypto.Protocols.ROMSignature
open Turing.MultiTapeTM CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-! ### Decodable pairing fixture over `primeFields` -/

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
    have hval : x.val = ofBits w % p.val := by rw [← h, ZMod.val_natCast]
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

private abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

private instance instFintypePrimeCarrier (p : PrimeDesc) :
    Fintype (primeDecodablePairing.G₀.Carrier p) :=
  @ZMod.fintype p.val ⟨p.property.ne_zero⟩

/-! ### Concrete `ZMod 7` word-level execution and encoding boundaries -/

-- Canonical signature round-trip on `d7`.
example :
    let sig : HessIBS.Signature (primeDecodablePairing.G₀.Carrier d7)
        (primeDecodablePairing.G₀.order d7) := ⟨(4 : ZMod 7), (5 : ZMod 7)⟩
    decodeSig primeDecodablePairing d7
      (encodeSig primeDecodablePairing.toPairingGroupFamily d7 sig) = some sig :=
  decodeSig_encodeSig primeDecodablePairing d7 ⟨(4 : ZMod 7), (5 : ZMod 7)⟩

-- Non-canonical `u` component (`[true, false]` represents `1` with trailing zero) is rejected by
-- `isValidSig` and `decodeSig`, and out-of-range scalar (`Nat.bits 8`) is likewise rejected.
example :
    isValidSig primeDecodablePairing d7 (encWordPair ([true, false], Nat.bits 2)) = false ∧
      isValidSig primeDecodablePairing d7 (encWordPair (Nat.bits 3, Nat.bits 8)) = false ∧
      decodeSig primeDecodablePairing d7 (encWordPair ([true, false], Nat.bits 2)) = none := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

-- Concrete signing + verification + wrong-challenge rejection on `d7`:
-- master secret `s = 3`, identity hash `qid = 2`, nonce `k = 4`, challenge `v = 5`.
example :
    let P := primeDecodablePairing
    let mskW := P.G₀.encScalar d7 (3 : ZMod 7)
    let mpkW := P.G₁.encode d7 ((3 : ZMod 7) • P.G₁.generator d7)
    let qidW := P.G₀.encode d7 (2 : ZMod 7)
    let skW := hessExtractWord P.toPairingGroupFamily d7 mskW qidW
    let vW := P.G₀.encScalar d7 (5 : ZMod 7)
    let badVW := P.G₀.encScalar d7 (6 : ZMod 7)
    let sigW := hessSignCoreWord P.toPairingGroupFamily d7 skW 4 vW
    let uv := hessPairDecoder.decode sigW
    hessVerifyCheckWord P d7 sigW vW = true ∧
      hessVerifyCheckWord P d7 sigW badVW = false ∧
      hessRecoverCommitWord P.toPairingGroupFamily d7 mpkW qidW uv.1 uv.2 =
        hessCommitWord P.toPairingGroupFamily d7 4 := by
  have hcomp := hessVerifyCheckWord_hessSignCoreWord primeDecodablePairing d7
    (fun _ _ => (5 : ZMod 7)) (3 : ZMod 7) (2 : ZMod 7) [] [] 4
  refine ⟨hcomp.2, ?_, hcomp.1⟩
  have hsk := hessExtractWord_encode primeDecodablePairing.toPairingGroupFamily d7
    (3 : ZMod 7) (2 : ZMod 7)
  have hsig := hessSignCoreWord_encode primeDecodablePairing.toPairingGroupFamily d7
    ((3 : ZMod 7) • (2 : ZMod 7)) 4 (5 : ZMod 7)
  simp only [hessVerifyCheckWord, hsk, hsig, encodeSig, hessPairDecoder.decode_enc,
    Bool.beq_eq_decide_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  exact fun h => absurd ((primeDecodablePairing.G₀.encScalar d7).injective h) (by decide)

-- Concrete fork key extraction on `d7`: two valid signatures on the same commitment `(k = 4)`
-- with distinct challenges `v₁ = 5`, `v₂ = 2` recover `s • qid = 3 * 2 = 6 (mod 7)`.
example :
    let P := primeDecodablePairing
    let s : ZMod 7 := 3
    let qid : ZMod 7 := 2
    let skW := hessExtractWord P.toPairingGroupFamily d7 (P.G₀.encScalar d7 s) (P.G₀.encode d7 qid)
    let sig₁ := hessSignCoreWord P.toPairingGroupFamily d7 skW 4 (P.G₀.encScalar d7 5)
    let sig₂ := hessSignCoreWord P.toPairingGroupFamily d7 skW 4 (P.G₀.encScalar d7 2)
    let uv₁ := hessPairDecoder.decode sig₁
    let uv₂ := hessPairDecoder.decode sig₂
    hessExtractKeyWord P.toPairingGroupFamily d7 uv₁.1 uv₁.2 uv₂.1 uv₂.2 =
      P.G₀.encode d7 (s • qid) := by
  have h1 := hessVerifyCheckWord_hessSignCoreWord primeDecodablePairing d7
    (fun _ _ => (5 : ZMod 7)) (3 : ZMod 7) (2 : ZMod 7) [] [] 4
  have h2 := hessVerifyCheckWord_hessSignCoreWord primeDecodablePairing d7
    (fun _ _ => (2 : ZMod 7)) (3 : ZMod 7) (2 : ZMod 7) [] [] 4
  exact hessExtractKeyWord_of_fork primeDecodablePairing d7 (3 : ZMod 7) (2 : ZMod 7)
    h1.2 h2.2 (h1.1.trans h2.1.symm) (by decide : (5 : ZMod 7) ≠ 2)

/-! ### Asymptotic `CoCDH.hessIBSEufIdCma` instantiation -/

-- Generic computable-description instantiation on `primeDecodablePairing`.
example (description : ℕ → primeDecodablePairing.G₀.Desc)
    (hdesc : ComputableInPolyTime description encUnary primeDecodablePairing.G₀.encDesc)
    (hCoCDH : primeDecodablePairing.G₀.CoCDH primeDecodablePairing.G₁
      fun n => PMF.pure (description n)) :
    HessIBSEufIdCma primeDecodablePairing description :=
  CoCDH.hessIBSEufIdCma primeDecodablePairing hCoCDH hdesc

-- Concrete constant-description instantiation (`fun _ => d7`, where `ComputableInPolyTime` is
-- discharged by `ComputableInPolyTime.const`; `CoCDH` itself fails on fixed groups, as shown
-- directly below for `HessIBSEufIdCma`).
example
    (hCoCDH : primeDecodablePairing.G₀.CoCDH primeDecodablePairing.G₁ fun _ => PMF.pure d7) :
    HessIBSEufIdCma primeDecodablePairing (fun _ => d7) :=
  CoCDH.hessIBSEufIdCma primeDecodablePairing hCoCDH (ComputableInPolyTime.const d7)

/-! ### Unconditional fixed-group nonvacuity witness for `HessIBSEufIdCma` -/

/-- Zero-query forger that guesses the zero signature `⟨0, 0⟩` on empty identity and message.
Because `hessGameFinish` recovers `rWord` from `⟨0, 0⟩` and checks `0 = H₂([], [], rWord)`, it
wins with exact probability `1 / q` in any group of order `q`. -/
private def zeroSigForger (P : PairingGroupFamily) : HessIBSForger P :=
  fun _ d _ => pure ([], [], encodeSig P d ⟨0, 0⟩)

private theorem isOraclePPTOn_zeroSigForger (P : PairingGroupFamily) :
    IsOraclePPTOn (encHessInput P) encHessForgery
      (fun x : ℕ × P.G₀.Desc × List Bool => zeroSigForger P x.1 x.2.1 x.2.2) := by
  have hd : ComputableInPolyTime (fun x : ℕ × P.G₀.Desc × List Bool => x.2.1)
      (encHessInput P) P.G₀.encDesc := by
    dsimp only [encHessInput]; fun_prop
  have hz : ComputableInPolyTime (fun x : ℕ × P.G₀.Desc × List Bool => P.G₀.encode x.2.1 0)
      (encHessInput P) encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  have hnil : ComputableInPolyTime (fun _ : ℕ × P.G₀.Desc × List Bool => ([] : List Bool))
      (encHessInput P) encBits :=
    ComputableInPolyTime.const []
  have hsig : ComputableInPolyTime
      (fun x : ℕ × P.G₀.Desc × List Bool => encodeSig P x.2.1 ⟨0, 0⟩)
      (encHessInput P) encBits := by
    have hp : ComputableInPolyTime
        (fun x : ℕ × P.G₀.Desc × List Bool => (P.G₀.encode x.2.1 0, ([] : List Bool)))
        (encHessInput P) encWordPair := hz.prod hnil
    refine (ComputableInPolyTime.encoding_comp hp).of_enc_eq fun x => ?_
    change encWordPair (P.G₀.encode x.2.1 0, P.G₀.encScalar x.2.1 0) =
      encWordPair (P.G₀.encode x.2.1 0, [])
    simp [PrimeOrderGroupFamily.encScalar]
  have hout : ComputableInPolyTime
      (fun x : ℕ × P.G₀.Desc × List Bool =>
        (([] : List Bool), ([] : List Bool), encodeSig P x.2.1 ⟨0, 0⟩))
      (encHessInput P) encHessForgery :=
    hnil.prod (hnil.prod hsig)
  unfold zeroSigForger
  fun_prop

private theorem succProbability_hessIBSEufIdCmaGame_zeroSigForger
    (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] :
    Game.succProbability
        (hessIBSEufIdCmaGame P n d (zeroSigForger P.toPairingGroupFamily)) =
      (P.G₀.order d : ℝ≥0)⁻¹ := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have helem : P.isElem₀ (d, P.G₀.encode d 0) = true := by
    change (P.decode₀ d (P.G₀.encode d 0)).isSome = true
    rw [P.decode₀_encode]; rfl
  have hcheck : ∀ v : ZMod (P.G₀.order d),
      hessVerifyCheckWord P d (encodeSig P.toPairingGroupFamily d ⟨0, 0⟩) (P.G₀.encScalar d v) =
        decide (v = 0) := by
    intro v
    simp only [hessVerifyCheckWord, encodeSig, hessPairDecoder.decode_enc,
      beq_self_eq_true, helem, Bool.true_and, Bool.beq_eq_decide_eq,
      (P.G₀.encScalar d).injective.eq_iff, eq_comm]
  have hgame : hessIBSEufIdCmaGame P n d (zeroSigForger P.toPairingGroupFamily) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v => PMF.pure (decide (v = 0)) := by
    unfold hessIBSEufIdCmaGame zeroSigForger hessGameFinish
    simp only [ProbOracleComp.runWith_pure, ROMSignature.oracle, Cslib.memoize, List.lookup,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      List.contains_nil, Bool.not_false, Bool.and_true, hcheck]
    have hinner : ((PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun _ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v => PMF.pure (decide (v = 0))) =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v => PMF.pure (decide (v = 0)) :=
      PMF.bind_const _ _
    simp only [hinner, PMF.bind_const]
  rw [hgame, Game.succProbability, PMF.bind_pure_decide_eq_apply_true',
    PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- **Unconditional nonvacuity of `HessIBSEufIdCma`**: no constant fixed-group instantiation
`fun _ => d` can satisfy `HessIBSEufIdCma`, since `zeroSigForger` wins with constant probability
`1 / q`. -/
theorem not_hessIBSEufIdCma_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    ¬ HessIBSEufIdCma P (fun _ => d) := by
  intro hsec
  have hneg := hsec (zeroSigForger P.toPairingGroupFamily)
    (isOraclePPTOn_zeroSigForger P.toPairingGroupFamily)
  simp only [succProbability_hessIBSEufIdCmaGame_zeroSigForger] at hneg
  exact not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) hneg

/-! ### Axiom hygiene checks -/

/-- info: 'Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord_iff_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord_iff_verify

/-- info: 'Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord_hessSignCoreWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord_hessSignCoreWord

/-- info: 'Cslib.Crypto.Protocols.HessIBS.hessExtractKeyWord_of_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Protocols.HessIBS.hessExtractKeyWord_of_fork

/-- info: 'Cslib.Crypto.Protocols.HessIBS.isPPTOn_hessSetupWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Protocols.HessIBS.isPPTOn_hessSetupWord

/-- info: 'Cslib.Crypto.Protocols.HessIBS.isOraclePPTOn_hessExtractOracleWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Protocols.HessIBS.isOraclePPTOn_hessExtractOracleWord

/-- info: 'Cslib.Crypto.Protocols.HessIBS.isOraclePPTOn_hessSignOracleWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Protocols.HessIBS.isOraclePPTOn_hessSignOracleWord

/-- info: 'Cslib.Crypto.Protocols.HessIBS.isOraclePPTOn_hessVerifyOracleWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Protocols.HessIBS.isOraclePPTOn_hessVerifyOracleWord

/-- info: 'Cslib.Crypto.Protocols.HessIBS.isOraclePPT_hessToBlsForger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Protocols.HessIBS.isOraclePPT_hessToBlsForger

/-- info: 'Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.hessIBSEufIdCma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.hessIBSEufIdCma

/--
info: '_private.CslibFrontierTests.Crypto.HessIBSSecurity.0.CslibFrontierTests.Crypto.HessIBSSecurity.not_hessIBSEufIdCma_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_hessIBSEufIdCma_const

end CslibFrontierTests.Crypto.HessIBSSecurity
