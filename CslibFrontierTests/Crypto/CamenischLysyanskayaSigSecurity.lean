/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Tactic.NormNum.Prime

/-!
# Camenisch–Lysyanskaya Scheme A word-level and security client tests

Concrete tests for `CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Scheme` and
`CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Security`:

1. **Decodable pairing fixture:** constructs `primeDecodablePairing` over `ZMod p` from
   `CslibFrontierTests.Crypto.PrimeFieldGroups`.
2. **Concrete `ZMod 7` tests:** `decide`-verified canonical message acceptance/rejection,
   word-level `clVerifyWord` acceptance on honest and re-randomized signatures, rejection of zero
   base, tampered signatures, malformed frames, and wrong messages, plus exhaustive verification
   over `ZMod 7`.
3. **Nonvacuity witnesses:** `not_lrswHard_const` proves that `LRSWHard P (fun _ => PMF.pure d)`
   fails for every `DecodablePairingGroupFamily` `P` and fixed descriptor `d` via
   `LRSWHard.discreteLog`; `not_lrswHard_primeDecodablePairing` proves that `LRSWHard` fails on the
   symmetric pairing family `primeDecodablePairing` for every setup law via a zero-query forgery on
   message `0`.
4. **Admitted-class witnesses, freshness, and layout checks:** constructs a query-making 1-query
   replay forger (`replayForger`), proves `replayForger.IsOraclePPT` and verifies that the
   `clEufCmaGame` freshness check forces success probability `0`, exercises
   `isOraclePPT_clToLrswAdversary` and `isOraclePPT_dlogToLrswAdversary` on concrete adversaries,
   and checks encoded-word layout compatibility of the `enc_structure` definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.CamenischLysyanskayaSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.CamenischLysyanskayaSig Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal ENNReal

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

/-! ### Concrete `ZMod 7` word-level verification and boundary tests -/

private abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

-- Canonical message acceptance and rejection on `ZMod 7`.
example : isValidMsg primeDecodablePairing.G₀ d7 (encNat 0) = true := by decide
example : isValidMsg primeDecodablePairing.G₀ d7 (encNat 3) = true := by decide
example : isValidMsg primeDecodablePairing.G₀ d7 (encNat 6) = true := by decide
example : isValidMsg primeDecodablePairing.G₀ d7 [true, false] = false := by decide
example : isValidMsg primeDecodablePairing.G₀ d7 (encNat 7) = false := by decide
example : isValidMsg primeDecodablePairing.G₀ d7 (encNat 9) = false := by decide

private def pk23 : WordPublicKey primeDecodablePairing.toPairingGroupFamily :=
  encodePK primeDecodablePairing.toPairingGroupFamily d7
    ((toParams primeDecodablePairing.toPairingGroupFamily d7).publicKey
      ⟨(2 : ZMod 7), (3 : ZMod 7)⟩)

private def sig23_4_5 : List Bool :=
  encodeSig primeDecodablePairing.toPairingGroupFamily d7
    (sign ⟨(2 : ZMod 7), (3 : ZMod 7)⟩ (4 : ZMod 7) (5 : ZMod 7))

private theorem clVerifyWord_prime_iff (p : PrimeDesc) (pk : PublicKey (ZMod p.val))
    (m : ZMod p.val) (σ : Sig (ZMod p.val)) :
    clVerifyWord primeDecodablePairing
      (encodePK primeDecodablePairing.toPairingGroupFamily p pk)
      (encNat m.val) (encodeSig primeDecodablePairing.toPairingGroupFamily p σ) = true ↔
      (toParams primeDecodablePairing.toPairingGroupFamily p).Verify pk m σ := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  rw [clVerifyWord_iff_verify]
  have hm : decodeMsg primeDecodablePairing.G₀ p (encNat m.val) = some m := by
    simpa [ZMod.natCast_zmod_val] using decodeMsg_encNat primeDecodablePairing.G₀ p (ZMod.val_lt m)
  rw [hm, decodeSig_encodeSig]
  simp

-- Honest signature on `m = 4` with `sk = (2, 3)` and base `a = 5` verifies.
example : clVerifyWord primeDecodablePairing pk23 (encNat 4) sig23_4_5 = true := by
  change clVerifyWord primeDecodablePairing
    (encodePK primeDecodablePairing.toPairingGroupFamily d7
      ((toParams primeDecodablePairing.toPairingGroupFamily d7).publicKey ⟨(2 : ZMod 7), 3⟩))
    (encNat (4 : ZMod 7).val)
    (encodeSig primeDecodablePairing.toPairingGroupFamily d7 (sign ⟨(2 : ZMod 7), 3⟩ 4 5)) = true
  rw [clVerifyWord_prime_iff]
  decide

-- Re-randomized signature by `t = 3` also verifies.
example :
    clVerifyWord primeDecodablePairing pk23 (encNat 4)
      (encodeSig primeDecodablePairing.toPairingGroupFamily d7
        (rerand (3 : ZMod 7) (sign ⟨(2 : ZMod 7), (3 : ZMod 7)⟩ (4 : ZMod 7) (5 : ZMod 7)))) =
      true := by
  change clVerifyWord primeDecodablePairing
    (encodePK primeDecodablePairing.toPairingGroupFamily d7
      ((toParams primeDecodablePairing.toPairingGroupFamily d7).publicKey ⟨(2 : ZMod 7), 3⟩))
    (encNat (4 : ZMod 7).val) _ = true
  rw [clVerifyWord_prime_iff]
  decide

-- Message binding: wrong message `m' = 5` is rejected.
example : clVerifyWord primeDecodablePairing pk23 (encNat 5) sig23_4_5 = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hv := (clVerifyWord_prime_iff d7
    ((toParams primeDecodablePairing.toPairingGroupFamily d7).publicKey ⟨(2 : ZMod 7), 3⟩)
    (5 : ZMod 7) (sign ⟨(2 : ZMod 7), 3⟩ 4 5)).mp h
  revert hv; decide

-- Zero base `a = 0` is rejected even when pairing equations trivially hold.
example :
    clVerifyWord primeDecodablePairing pk23 (encNat 4)
      (encodeSig primeDecodablePairing.toPairingGroupFamily d7 ⟨0, 0, 0⟩) = false := by
  decide

-- Tampered third component `c` is rejected.
example :
    clVerifyWord primeDecodablePairing pk23 (encNat 4)
      (encodeSig primeDecodablePairing.toPairingGroupFamily d7
        ⟨5, (3 : ZMod 7) * 5, (2 : ZMod 7)⟩) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hv := (clVerifyWord_prime_iff d7
    ((toParams primeDecodablePairing.toPairingGroupFamily d7).publicKey ⟨(2 : ZMod 7), 3⟩)
    (4 : ZMod 7) ⟨5, (3 : ZMod 7) * 5, (2 : ZMod 7)⟩).mp h
  revert hv; decide

-- Malformed signature frame is rejected.
example : clVerifyWord primeDecodablePairing pk23 (encNat 4) [] = false := by decide

-- Exhaustive verification completeness over all `(x, y, m, r)` in `ZMod 7` with `r ≠ 0`.
example :
    ∀ x y m : ZMod 7, ∀ r : ZMod 7, r ≠ 0 →
      clVerifyWord primeDecodablePairing
        (encodePK primeDecodablePairing.toPairingGroupFamily d7
          ((toParams primeDecodablePairing.toPairingGroupFamily d7).publicKey ⟨x, y⟩))
        (encNat m.val)
        (encodeSig primeDecodablePairing.toPairingGroupFamily d7 (sign ⟨x, y⟩ m r)) = true := by
  intro x y m r hr
  rw [clVerifyWord_prime_iff]
  revert x y m r hr
  decide

/-! ### Nonvacuity of `LRSWHard` (constant setup and symmetric pairing) -/

/-- `LRSWHard` is nonvacuous: it fails for every `DecodablePairingGroupFamily` `P` and every
constant fixed-group setup `fun _ => PMF.pure d`, because guessing exponent `0` solves
`P.G₁.toFamily.DiscreteLog` with constant positive probability `1 / P.G₀.order d`. -/
theorem not_lrswHard_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) :
    ¬ LRSWHard P (fun _ => PMF.pure d) := by
  intro hLRSW
  have hDL := LRSWHard.discreteLog P hLRSW
  let zeroAdv : ℕ → P.G₀.Desc × List Bool → ProbComp (List Bool) := fun _ _ => pure []
  have hPPT : IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encBits)) encBits
      (fun input => zeroAdv input.1 input.2) :=
    (ComputableInPolyTime.const (encIn := encProd encUnary (encProd P.G₀.encDesc encBits))
      (encOut := encBits) ([] : List Bool)).isPPTOn
  have hneg := hDL zeroAdv hPPT
  have hprob : ∀ n,
      Game.succProbability (P.G₁.toFamily.discreteLogGame (fun _ => PMF.pure d) zeroAdv n) =
        (1 : ℝ≥0) / P.G₀.order d := by
    intro n
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal]
    change (((PMF.pure d).bind fun d' =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d'))).bind fun α =>
        (ProbComp.eval (zeroAdv n (d', P.G₁.encode d' (α • P.G₁.generator d')))).bind fun g =>
          PMF.pure (decide ((ofBits g : ZMod (P.G₀.order d')) = α))) true) = _
    simp only [zeroAdv, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply]
    rw [tsum_eq_single (0 : ZMod (P.G₀.order d))]
    · simp [PMF.uniformOfFintype_apply, ZMod.card, one_div, ofBits]
    · intro α hα
      simp [ofBits, hα.symm]
  have hconst : Negligible fun _ => (1 : ℝ≥0) / P.G₀.order d :=
    hneg.congr' (Filter.Eventually.of_forall hprob)
  have hpos : ((1 : ℝ≥0) / P.G₀.order d) ≠ 0 := by
    exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)
  exact not_negligible_const hpos hconst

/-- `LRSWHard` fails on the symmetric pairing family `primeDecodablePairing` for every setup law
`setup : ℕ → PMF PrimeDesc`: since `sign ⟨x, y⟩ 0 g = ⟨g, y • g, x • g⟩` and `G₀ = G₁` share
carrier, generator, and encoding, a zero-query adversary extracts `(pubY, pubX)` directly from its
input `LRSWInput` and forges on message `0` with probability `1`. -/
theorem not_lrswHard_primeDecodablePairing (setup : ℕ → PMF PrimeDesc) :
    ¬ LRSWHard primeDecodablePairing setup := by
  intro hLRSW
  let adv : LRSWAdversary primeDecodablePairing.toPairingGroupFamily := fun inp =>
    let d := inp.publicKey.groupParameters
    let g := primeDecodablePairing.G₀.encode d (primeDecodablePairing.G₀.generator d)
    pure ⟨encNat 0, encWordSig ⟨g, inp.publicKey.pubY, inp.publicKey.pubX⟩⟩
  have hpk := encLRSWInput_publicKey_polyTime primeDecodablePairing.toPairingGroupFamily
    ComputableInPolyTime.id'
  have hd := encWordPublicKey_groupParameters_polyTime
    primeDecodablePairing.toPairingGroupFamily hpk
  have hx := encWordPublicKey_pubX_polyTime primeDecodablePairing.toPairingGroupFamily hpk
  have hy := encWordPublicKey_pubY_polyTime primeDecodablePairing.toPairingGroupFamily hpk
  have hg := primeDecodablePairing.G₀.computableInPolyTime_encode_generator hd
  have hout : ComputableInPolyTime (fun inp :
        LRSWInput primeDecodablePairing.toPairingGroupFamily =>
      WordForgery.mk (encNat 0)
        (encWordSig ⟨primeDecodablePairing.G₀.encode inp.publicKey.groupParameters
          (primeDecodablePairing.G₀.generator inp.publicKey.groupParameters),
          inp.publicKey.pubY, inp.publicKey.pubX⟩))
      (encLRSWInput primeDecodablePairing.toPairingGroupFamily) encWordForgery :=
    encWordForgery_mk_polyTime
      (ComputableInPolyTime.const (encIn := encLRSWInput primeDecodablePairing.toPairingGroupFamily)
        (encOut := encBits) (encNat 0))
      (encWordSig_mk_polyTime hg hy hx).encoding_comp
  have hPPT : adv.IsOraclePPT := hout.isOraclePPTOn
  have hneg := hLRSW adv hPPT
  have hprob : ∀ n, Game.succProbability (lrswGame primeDecodablePairing setup adv n) = 1 := by
    intro n
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal]
    suffices hfixed : ∀ d (x y : ZMod (primeDecodablePairing.G₀.order d)),
        lrswKeyedGame primeDecodablePairing n d adv x y = PMF.pure true by
      simp [lrswGame, lrswFixedGame, pmf_norm, hfixed, PMF.bind_const]
    intro d x y
    have hq : 0 < primeDecodablePairing.G₀.order d :=
      (primeDecodablePairing.G₀.prime_order d).pos
    have hm0 : decodeMsg primeDecodablePairing.G₀ d (encNat 0) =
        some (0 : ZMod (primeDecodablePairing.G₀.order d)) := by
      simpa using decodeMsg_encNat primeDecodablePairing.G₀ d hq
    have hsig : encWordSig
          ⟨primeDecodablePairing.G₀.encode d (primeDecodablePairing.G₀.generator d),
            (encodePK primeDecodablePairing.toPairingGroupFamily d
              ((toParams primeDecodablePairing.toPairingGroupFamily d).publicKey ⟨x, y⟩)).pubY,
            (encodePK primeDecodablePairing.toPairingGroupFamily d
              ((toParams primeDecodablePairing.toPairingGroupFamily d).publicKey ⟨x, y⟩)).pubX⟩ =
        encodeSig primeDecodablePairing.toPairingGroupFamily d
          (sign ⟨x, y⟩ 0 (primeDecodablePairing.G₀.generator d)) := by
      simp [encodeSig, encodePK, toParams, Params.publicKey, sign, primeDecodablePairing,
        primeDecodableFields, primeFields, PrimeOrderGroupFamily.self,
        DecodablePairingGroupFamily.ofDecodable]
    rw [lrswKeyedGame]
    dsimp only [adv]
    rw [show (encodePK primeDecodablePairing.toPairingGroupFamily d
      ((toParams primeDecodablePairing.toPairingGroupFamily d).publicKey
        ⟨x, y⟩)).groupParameters = d from rfl]
    rw [ProbOracleComp.runWith_pure]
    simp only [pmf_norm, PMF.pure_bind]
    rw [hsig, hm0, decodeSig_encodeSig]
    have : Fact d.val.Prime := ⟨d.property⟩
    simp [sign, one_ne_zero]
  exact not_negligible_const one_ne_zero (hneg.congr' (Filter.Eventually.of_forall hprob))

/-! ### Admitted-class witnesses, freshness check, and layout checks -/

/-- A 1-query replay forger asking `clSigningOracle` on `encNat 1` and replaying the reply. -/
private def replayForger : CLForger primeDecodablePairing.toPairingGroupFamily :=
  fun _ pk => do
    let sig ← List.take (encPrime pk.groupParameters).length <$>
      ProbOracleComp.query ((), encNat 1)
    return ⟨encNat 1, sig⟩

private theorem isOraclePPT_replayForger : replayForger.IsOraclePPT := by
  let E0 := encProd encUnary (encWordPublicKey primeDecodablePairing.toPairingGroupFamily)
  have hpk := ComputableInPolyTime.snd encUnary
    (encWordPublicKey primeDecodablePairing.toPairingGroupFamily)
  have hd := encWordPublicKey_groupParameters_polyTime
    primeDecodablePairing.toPairingGroupFamily hpk
  have hq : IsOraclePPTOn (Operation := Unit) E0 encBits
      (fun p => List.take (encPrime p.2.groupParameters).length <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), encNat 1)) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const (encIn := E0) (encOut := encBits)
      (encNat 1)) ((ComputableInPolyTime.encoding_length encPrime).comp hd)
  have hmap := hq.map (encWordForgery_mk_polyTime
    (ComputableInPolyTime.const (encIn := encBits) (encOut := encBits) (encNat 1))
    ComputableInPolyTime.id')
  exact hmap.congr fun p _ _ _ => by simp [replayForger, bind_pure_comp]

-- Concrete query-making witness and freshness check: replaying a queried message always fails.
example (setupGen : ℕ → ProbComp PrimeDesc) (n : ℕ) :
    Game.succProbability (clEufCmaGame primeDecodablePairing setupGen replayForger n) = 0 := by
  suffices hfalse :
      clEufCmaGame primeDecodablePairing setupGen replayForger n = PMF.pure false by
    simp [Game.succProbability, hfalse]
  suffices hfixed : ∀ d,
      clEufCmaFixedGame primeDecodablePairing n d replayForger = PMF.pure false by
    simp [clEufCmaGame, hfixed, PMF.bind_const]
  intro d
  have h1 : isValidMsg primeDecodablePairing.G₀ d (encNat 1) = true := by
    simp only [isValidMsg, ofBits_encNat, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    exact d.property.one_lt
  dsimp only [clEufCmaFixedGame, replayForger]
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_map,
    ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_map, StateT.run_pure,
    clKeyGenWord, pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  simp only [StateT.run, clSigningOracle, h1, ↓reduceIte, clSignWord,
    pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  simp only [List.contains_eq_mem, List.mem_singleton, decide_true, Bool.not_true,
    Bool.false_and, PMF.bind_const]

-- Reduction efficiency witnesses on concrete inputs.
example : (clToLrswAdversary primeDecodablePairing.toPairingGroupFamily replayForger).IsOraclePPT :=
  isOraclePPT_clToLrswAdversary _ isOraclePPT_replayForger

example :
    (dlogToLrswAdversary primeDecodablePairing.toPairingGroupFamily
      (fun _ _ => pure ([] : List Bool))).IsOraclePPT :=
  isOraclePPT_dlogToLrswAdversary _ (ComputableInPolyTime.const (encIn := _)
    (encOut := encBits) ([] : List Bool)).isPPTOn

-- Encoded-word layout compatibility checks for `enc_structure` definitions.
example (P : PairingGroupFamily) (pk : WordPublicKey P) :
    encWordPublicKey P pk =
      encProd P.G₀.encDesc (encProd encBits encBits) (pk.groupParameters, pk.pubX, pk.pubY) := rfl

example (P : PairingGroupFamily) (inp : LRSWInput P) :
    encLRSWInput P inp =
      encProd encUnary (encWordPublicKey P) (inp.secParam, inp.publicKey) := rfl

example (f : WordForgery) :
    encWordForgery f = encProd encBits encBits (f.message, f.signature) := rfl

example (s : WordSig) :
    encWordSig s = encProd encBits (encProd encBits encBits) (s.a, s.b, s.c) := rfl

end CslibFrontierTests.Crypto.CamenischLysyanskayaSigSecurity
