/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture
import Mathlib.NumberTheory.Bertrand

/-!
# BLS signatures and pairing-assumption clients

An ordinary `module` client of `CslibFrontier.Crypto.Computational.Pairing.BLS`,
`CslibFrontier.Crypto.Computational.Pairing.BLSSecurity`, and
`CslibFrontier.Crypto.Computational.Pairing.Assumptions`:

1. **Bi-decodable pairing fixtures:** imports `primeDecodableFields`
   (`DecodablePrimeOrderGroupFamily`), `biDecodablePrimePairing` (`BiDecodablePairingGroupFamily`),
   and `cofactor2PairingFamily` (`BiDecodablePairingGroupFamily`) from
   `CslibFrontierTests.Crypto.Pairing`.
2. **Word/native BLS execution and encoding boundaries:** exercises `blsWordSign`, `blsWordVerify`,
   nonzero key generation (`(encode₁ d 0, []) ∉ keyGen.support`), strict limit and over-limit reply
   rejection, canonical `G₁` public-key and non-identity validation (including cofactor-2 torsion
   and coset-shifted keys), canonical `G₀` digest and scalar validation,
   `blsNativeROMScheme_unique_of_canonical`, and
   `wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame`.
3. **Banked reduction boundaries:** exercises `blsBankedReductionStep` and
   `blsBankedReductionFinish` both on an aborting signing-query collision (`coin = true` marks
   `aborted = true` and yields `0`) and on an unqueried `coin = true` hash forgery
   (`msig.2 - rhostar • u₀ = (α * β) • g₀`).
4. **Adaptive native forger and parameter-aware instantiation:** certifies both an adaptive
   `pk`-only `IsOraclePPT` forger (instantiating `CoCDH.eufCma_blsNativeROMScheme` and
   `CoCDH.sufCma_blsNativeROMScheme` on noncomputable Bertrand primes `2 ^ n < p ≤ 2 ^ (n + 1)`,
   noting that `CoCDH` fails on `ZMod p`) and a uniform parameter-aware `IsOraclePPTOn` forger
   invoking `blsWordVerify` directly on `(d, pk)`, instantiating `CoCDH.blsSetupEufCma` and
   `CoCDH.blsSetupSufCma` generically over an arbitrary pairing group family and setup law
   together with an unconditional `exists_blsSetupEufCmaGame_le_coCdh` reduction witness on
   `bertrandPrime` ([BonehShoup2023], Theorem 15.1, pp. 627-629), plus a
   `Qs = 0, Qro = savedCoinBudget 1 10 1 1` saved-coin witness (with a 1-coin execution audit)
   and `5.44 < 6` tightness boundary check.
5. **Nonvacuity witnesses:** proves `not_coCdh_const`, `not_decisionBDH_const`,
   `not_blsSetupEufCma_const`, and `not_blsSetupSufCma_const`, showing all four fail for every
   constant fixed-group setup law `fun _ => PMF.pure d`.
-/

set_option linter.privateModule false

noncomputable section

namespace CslibFrontierTests.Crypto.BLSSignature

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DecodablePairingGroupFamily
open Cslib.Crypto.BiDecodablePairingGroupFamily
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Turing Turing.MultiTapeTM Turing.MultiTapePTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
  CslibFrontierTests.Crypto.PrimeOrderGroupFixture
open scoped ENNReal NNReal

/-! ### Word/native BLS execution and non-canonical encoding boundaries -/

private def fixedReply (answer : List Bool) :
    Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
  fun query log => PMF.pure (answer, query.2 :: log)

private theorem runWordSign_fixed (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (limit : ℕ)
    (sk msg answer : List Bool) (log : List (List Bool)) :
    ProbOracleComp.runWith (fixedReply answer) (P.blsWordSign d limit sk msg) log =
      PMF.pure
        (if decide (0 < limit) && P.G₀.isScalarWord d sk && (sk != []) then
          let hBits := answer.take (limit + 1)
          (if decide (hBits.length ≤ limit) && P.isElem₀ (d, hBits) then
            some (P.G₀.smul (d, ofBits sk, hBits))
          else none, msg :: log)
        else
          (none, log)) := by
  unfold DecodablePairingGroupFamily.blsWordSign
  cases h1 : decide (0 < limit) && P.G₀.isScalarWord d sk && (sk != [])
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]
  · simp only [↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, fixedReply, PMF.pure_map, PMF.pure_bind, Prod.map_apply,
      id_eq]
    split_ifs <;> simp only [ProbOracleComp.runWith_pure]

private theorem runWordVerify_fixed (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (limit : ℕ) (pk msg sig answer : List Bool) (log : List (List Bool)) :
    ProbOracleComp.runWith (fixedReply answer) (P.blsWordVerify d limit pk msg sig) log =
      PMF.pure
        (if decide (0 < limit) then
          let hBits := answer.take (limit + 1)
          (decide (hBits.length ≤ limit) && P.isElem₁ (d, pk) &&
            (pk != P.G₁.encode d 0) && P.isElem₀ (d, hBits) && P.isElem₀ (d, sig) &&
            decide (P.pairEncoded (d, hBits, pk) =
              P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d))),
            msg :: log)
        else
          (false, log)) := by
  unfold BiDecodablePairingGroupFamily.blsWordVerify
  cases h1 : decide (0 < limit)
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]
  · simp only [↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, fixedReply, PMF.pure_map,
      PMF.pure_bind, Prod.map_apply, id_eq]

private theorem isScalarWord_d7_bits5 :
    primeFields.isScalarWord d7 (Nat.bits 5) = true :=
  (primeFields.isScalarWord_eq_true_iff d7 (Nat.bits 5)).mpr ⟨(5 : ZMod 7), by decide⟩

private theorem isScalarWord_d7_trailingZero :
    primeFields.isScalarWord d7 [true, false] = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨a, ha⟩ := (primeFields.isScalarWord_eq_true_iff d7 [true, false]).mp h
    revert a
    decide

private theorem isScalarWord_d7_bits8 :
    primeFields.isScalarWord d7 (Nat.bits 8) = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨a, ha⟩ := (primeFields.isScalarWord_eq_true_iff d7 (Nat.bits 8)).mp h
    revert a
    decide

-- On `d7`, with secret scalar `5` (pk `Nat.bits 5`) and digest `Nat.bits 3 = [true, true]`,
-- signing produces `some [true]` (`5 * 3 = 15 ≡ 1 mod 7`), and verification accepts it.
example :
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordSign d7 4 (Nat.bits 5) [true]) [] =
      PMF.pure (some [true], [[true]]) := by
  rw [runWordSign_fixed]
  simp only [isScalarWord_d7_bits5]
  have htake : (Nat.bits 3).take (4 + 1) = biDecodablePrimePairing.G₀.encode d7 (3 : ZMod 7) := by
    decide
  have hcond1 : (decide (0 < 4) && true && (Nat.bits 5 != [])) = true := by decide
  have hcond2 :
      (decide ((biDecodablePrimePairing.G₀.encode d7 (3 : ZMod 7)).length ≤ 4) &&
        biDecodablePrimePairing.isElem₀ (d7, biDecodablePrimePairing.G₀.encode d7 (3 : ZMod 7))) =
        true := by
    decide
  have h15 : ((5 : ℕ) : ZMod 7) • (3 : ZMod 7) = (1 : ZMod 7) := by decide
  simp only [hcond1, ↓reduceIte, htake, hcond2, ofBits_bits]
  change PMF.pure
    (some (primeFields.smul (d7, 5, primeFields.encode d7 (3 : ZMod 7))), [[true]]) = _
  rw [primeFields.smul_encode, h15]
  rfl

example :
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordVerify d7 4 (Nat.bits 5) [true] [true]) [] =
      PMF.pure (true, [[true]]) := by
  rw [runWordVerify_fixed]
  congr 1

-- Overlong RO replies (`length = 4 > limit = 3`) are rejected rather than silently truncated by
-- both `blsWordSign` and `blsWordVerify`, and `limit = 0` is rejected with zero oracle queries.
example :
    ProbOracleComp.runWith (fixedReply [true, true, false, true])
      (biDecodablePrimePairing.blsWordSign d7 3 (Nat.bits 5) [true]) [] =
      PMF.pure (none, [[true]]) ∧
    ProbOracleComp.runWith (fixedReply [true, true, false, true])
      (biDecodablePrimePairing.blsWordVerify d7 3 (Nat.bits 5) [true] [true]) [] =
      PMF.pure (false, [[true]]) ∧
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordVerify d7 0 (Nat.bits 5) [true] [true]) [] =
      PMF.pure (false, []) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [runWordSign_fixed]
    simp only [isScalarWord_d7_bits5]
    congr 1
  · rw [runWordVerify_fixed]
    congr 1
  · rw [runWordVerify_fixed]
    congr 1

-- Non-canonical encoding boundary: `[true, false]` has `ofBits [true, false] = 1`, so its encoded
-- pairing matches the public key pairing on `Nat.bits 5` and `Nat.bits 3`, yet `blsWordVerify`
-- rejects it because `isElem₀ (d7, [true, false]) = false`.
example :
    biDecodablePrimePairing.pairEncoded (d7, Nat.bits 3, Nat.bits 5) =
      biDecodablePrimePairing.pairEncoded
        (d7, [true, false],
          biDecodablePrimePairing.G₁.encode d7 (biDecodablePrimePairing.G₁.generator d7)) ∧
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordVerify d7 4 (Nat.bits 5) [true] [true, false]) [] =
      PMF.pure (false, [[true]]) := by
  constructor
  · decide
  · rw [runWordVerify_fixed]
    congr 1

-- Oversized residue boundary: `Nat.bits 8` (`8 ≡ 1 mod 7`) satisfies the pairing equation modulo
-- `7` yet is rejected by `blsWordVerify` because `8 ∉ [0, 7)`.
example :
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordVerify d7 4 (Nat.bits 5) [true] (Nat.bits 8)) [] =
      PMF.pure (false, [[true]]) := by
  rw [runWordVerify_fixed]
  congr 1

-- Strict `blsWordSign` input-validation regression checks on `d7`: rejects `limit = 0`, zero
-- secret key `[]`, non-canonical trailing-zero secret key `[true, false]`, oversized secret key
-- `Nat.bits 8`, and non-canonical oracle digest `[true, true, false]` / `Nat.bits 10`.
example :
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordSign d7 0 (Nat.bits 5) [true]) [] =
      PMF.pure (none, []) ∧
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordSign d7 4 [] [true]) [] =
      PMF.pure (none, []) ∧
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordSign d7 4 [true, false] [true]) [] =
      PMF.pure (none, []) ∧
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordSign d7 4 (Nat.bits 8) [true]) [] =
      PMF.pure (none, []) ∧
    ProbOracleComp.runWith (fixedReply [true, true, false])
      (biDecodablePrimePairing.blsWordSign d7 4 (Nat.bits 5) [true]) [] =
      PMF.pure (none, [[true]]) ∧
    ProbOracleComp.runWith (fixedReply (Nat.bits 10))
      (biDecodablePrimePairing.blsWordSign d7 4 (Nat.bits 5) [true]) [] =
      PMF.pure (none, [[true]]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [runWordSign_fixed]
    simp only [isScalarWord_d7_bits5]
    congr 1
  · rw [runWordSign_fixed]
    simp only [PrimeOrderGroupFamily.isScalarWord_nil]
    congr 1
  · rw [runWordSign_fixed]
    simp only [isScalarWord_d7_trailingZero]
    congr 1
  · rw [runWordSign_fixed]
    simp only [isScalarWord_d7_bits8]
    congr 1
  · rw [runWordSign_fixed]
    simp only [isScalarWord_d7_bits5]
    congr 1
  · rw [runWordSign_fixed]
    simp only [isScalarWord_d7_bits5]
    congr 1

-- Nonzero keygen exclusion and identity / non-canonical `G₁` public-key rejection across both
-- `blsWordVerify` and `blsNativeROMScheme.verify` on `biDecodablePrimePairing` (`d7`).
example :
    ((biDecodablePrimePairing.G₁.encode d7 0, []) ∉
      (biDecodablePrimePairing.blsNativeROMScheme 0 d7).keyGen.support) ∧
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordVerify d7 4
        (biDecodablePrimePairing.G₁.encode d7 0) [true] (biDecodablePrimePairing.G₀.encode d7 0))
      [] = PMF.pure (false, [[true]]) ∧
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordVerify d7 4 (Nat.bits 7) [true]
        (biDecodablePrimePairing.G₀.encode d7 0)) [] = PMF.pure (false, [[true]]) ∧
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordVerify d7 4 (Nat.bits 12) [true] [true]) [] =
      PMF.pure (false, [[true]]) ∧
    ProbOracleComp.runWith (fixedReply (Nat.bits 3))
      (biDecodablePrimePairing.blsWordVerify d7 4 [true, false, true, false] [true] [true]) [] =
      PMF.pure (false, [[true]]) ∧
    (OracleComp.interpret (ROMSignature.oracle (biDecodablePrimePairing.G₀.Carrier d7))
      ((biDecodablePrimePairing.blsNativeROMScheme 0 d7).verify
        (biDecodablePrimePairing.G₁.encode d7 0) [true]
        (biDecodablePrimePairing.G₀.encode d7 0))).run [([true], (3 : ZMod 7))] =
      PMF.pure (false, [([true], (3 : ZMod 7))]) ∧
    (OracleComp.interpret (ROMSignature.oracle (biDecodablePrimePairing.G₀.Carrier d7))
      ((biDecodablePrimePairing.blsNativeROMScheme 0 d7).verify
        (Nat.bits 12) [true] [true])).run [([true], (3 : ZMod 7))] =
      PMF.pure (false, [([true], (3 : ZMod 7))]) := by
  have hzero : (biDecodablePrimePairing.G₁.encode d7 0, []) ∉
      (biDecodablePrimePairing.blsNativeROMScheme 0 d7).keyGen.support := by
    intro hmem
    obtain ⟨α, hα, hpk, _⟩ :=
      biDecodablePrimePairing.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen 0 d7 hmem
    exact hα (biDecodablePrimePairing.G₁.toFamily.smul_generator_injective d7 (by
      simpa only [zero_smul] using biDecodablePrimePairing.G₁.encode_injective d7 hpk.symm))
  have hlook : (ROMSignature.oracle (biDecodablePrimePairing.G₀.Carrier d7) [true]).run
      [([true], (3 : ZMod 7))] = PMF.pure ((3 : ZMod 7), [([true], (3 : ZMod 7))]) :=
    ROMSignature.run_oracle_of_lookup_eq_some (by simp)
  refine ⟨hzero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [runWordVerify_fixed]
    congr 1
  · rw [runWordVerify_fixed]
    congr 1
  · rw [runWordVerify_fixed]
    congr 1
  · rw [runWordVerify_fixed]
    congr 1
  · simp only [BiDecodablePairingGroupFamily.blsNativeROMScheme, OracleComp.interpret_map,
      OracleComp.interpret_query, StateT.run_map, hlook, PMF.monad_map_eq_map, PMF.pure_map,
      bne_self_eq_false, Bool.and_false, Bool.false_and]
  · simp only [BiDecodablePairingGroupFamily.blsNativeROMScheme, OracleComp.interpret_map,
      OracleComp.interpret_query, StateT.run_map, hlook, PMF.monad_map_eq_map, PMF.pure_map]
    congr 1

private abbrev d7c : Cofactor2OddPrime := ⟨7, by decide, by decide⟩

-- Cofactor-2 torsion regression checks on `cofactor2PairingFamily` at `q = 7`:
-- `blsWordSign` rejects non-`G₀` torsion digests for both odd and even secret keys (preventing
-- `sk % 2` key leakage) while accepting canonical `G₀` digests and round-tripping through
-- `blsWordVerify`.
example :
    ProbOracleComp.runWith (fixedReply (cofactor2TorsionWord d7c))
      (cofactor2PairingFamily.blsWordSign d7c 6 (Nat.bits 1) [true]) [] =
      PMF.pure (none, [[true]]) ∧
    ProbOracleComp.runWith (fixedReply (cofactor2TorsionWord d7c))
      (cofactor2PairingFamily.blsWordSign d7c 6 (Nat.bits 2) [true]) [] =
      PMF.pure (none, [[true]]) ∧
    ProbOracleComp.runWith (fixedReply (cofactor2PairingFamily.G₀.encode d7c (3 : ZMod 7)))
      (cofactor2PairingFamily.blsWordSign d7c 6 (Nat.bits 5) [true]) [] =
      PMF.pure (some (cofactor2PairingFamily.G₀.encode d7c (1 : ZMod 7)), [[true]]) ∧
    ProbOracleComp.runWith (fixedReply (cofactor2PairingFamily.G₀.encode d7c (3 : ZMod 7)))
      (cofactor2PairingFamily.blsWordVerify d7c 6
        (cofactor2PairingFamily.G₁.encode d7c (5 : ZMod 7)) [true]
        (cofactor2PairingFamily.G₀.encode d7c (1 : ZMod 7))) [] =
      PMF.pure (true, [[true]]) ∧
    ProbOracleComp.runWith (fixedReply (cofactor2TorsionWord d7c))
      (cofactor2PairingFamily.blsWordVerify d7c 6
        (cofactor2PairingFamily.G₁.encode d7c (5 : ZMod 7)) [true]
        (cofactor2PairingFamily.G₀.encode d7c 0)) [] =
      PMF.pure (false, [[true]]) := by
  have htors0 : cofactor2PairingFamily.isElem₀ (d7c, cofactor2TorsionWord d7c) = false :=
    (cofactor2TorsionWord_spec d7c).2
  have hsc1 : cofactor2PairingFamily.G₀.isScalarWord d7c (Nat.bits 1) = true :=
    (cofactor2PairingFamily.G₀.isScalarWord_eq_true_iff d7c (Nat.bits 1)).mpr
      ⟨(1 : ZMod 7), by decide⟩
  have hsc2 : cofactor2PairingFamily.G₀.isScalarWord d7c (Nat.bits 2) = true :=
    (cofactor2PairingFamily.G₀.isScalarWord_eq_true_iff d7c (Nat.bits 2)).mpr
      ⟨(2 : ZMod 7), by decide⟩
  have hsc5 : cofactor2PairingFamily.G₀.isScalarWord d7c (Nat.bits 5) = true :=
    (cofactor2PairingFamily.G₀.isScalarWord_eq_true_iff d7c (Nat.bits 5)).mpr
      ⟨(5 : ZMod 7), by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [runWordSign_fixed]
    simp only [hsc1,
      show (cofactor2TorsionWord d7c).take 7 = cofactor2TorsionWord d7c from by decide,
      htors0, Bool.and_false]
    congr 1
  · rw [runWordSign_fixed]
    simp only [hsc2,
      show (cofactor2TorsionWord d7c).take 7 = cofactor2TorsionWord d7c from by decide,
      htors0, Bool.and_false]
    congr 1
  · rw [runWordSign_fixed]
    simp only [hsc5]
    congr 1
  · rw [runWordVerify_fixed]
    congr 1
  · rw [runWordVerify_fixed]
    simp only [
      show (cofactor2TorsionWord d7c).take 7 = cofactor2TorsionWord d7c from by decide,
      htors0, Bool.and_false, Bool.false_and]
    congr 1

-- Cofactor-2 public-key validation regression checks on `cofactor2PairingFamily` at `q = 7`:
-- both `blsWordVerify` and `blsNativeROMScheme.verify` reject `cofactor2TorsionWord d7c` (even
-- with `sig = encode₀ 0`) and `cofactor2ShiftedWord d7c 5` (despite matching `pairEncoded`).
example :
    ProbOracleComp.runWith (fixedReply (cofactor2PairingFamily.G₀.encode d7c (3 : ZMod 7)))
      (cofactor2PairingFamily.blsWordVerify d7c 6 (cofactor2TorsionWord d7c) [true]
        (cofactor2PairingFamily.G₀.encode d7c 0)) [] =
      PMF.pure (false, [[true]]) ∧
    ProbOracleComp.runWith (fixedReply (cofactor2PairingFamily.G₀.encode d7c (3 : ZMod 7)))
      (cofactor2PairingFamily.blsWordVerify d7c 6 (cofactor2ShiftedWord d7c 5) [true]
        (cofactor2PairingFamily.G₀.encode d7c (1 : ZMod 7))) [] =
      PMF.pure (false, [[true]]) ∧
    (OracleComp.interpret (ROMSignature.oracle (cofactor2PairingFamily.G₀.Carrier d7c))
      ((cofactor2PairingFamily.blsNativeROMScheme 0 d7c).verify (cofactor2TorsionWord d7c) [true]
        (cofactor2PairingFamily.G₀.encode d7c 0))).run [([true], (3 : ZMod 7))] =
      PMF.pure (false, [([true], (3 : ZMod 7))]) ∧
    (OracleComp.interpret (ROMSignature.oracle (cofactor2PairingFamily.G₀.Carrier d7c))
      ((cofactor2PairingFamily.blsNativeROMScheme 0 d7c).verify (cofactor2ShiftedWord d7c 5) [true]
        (cofactor2PairingFamily.G₀.encode d7c (1 : ZMod 7)))).run [([true], (3 : ZMod 7))] =
      PMF.pure (false, [([true], (3 : ZMod 7))]) := by
  have hlook : (ROMSignature.oracle (cofactor2PairingFamily.G₀.Carrier d7c) [true]).run
      [([true], (3 : ZMod 7))] = PMF.pure ((3 : ZMod 7), [([true], (3 : ZMod 7))]) :=
    ROMSignature.run_oracle_of_lookup_eq_some (by simp)
  have htors : cofactor2PairingFamily.isElem₁ (d7c, cofactor2TorsionWord d7c) = false :=
    (cofactor2TorsionWord_spec d7c).2
  have hshift : cofactor2PairingFamily.isElem₁ (d7c, cofactor2ShiftedWord d7c 5) = false :=
    (cofactor2ShiftedWord_spec d7c 5).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [runWordVerify_fixed]
    simp only [htors, Bool.and_false, Bool.false_and]
    congr 1
  · rw [runWordVerify_fixed]
    simp only [hshift, Bool.and_false, Bool.false_and]
    congr 1
  · simp only [BiDecodablePairingGroupFamily.blsNativeROMScheme, OracleComp.interpret_map,
      OracleComp.interpret_query, StateT.run_map, hlook, PMF.monad_map_eq_map, PMF.pure_map,
      htors, Bool.false_and]
  · simp only [BiDecodablePairingGroupFamily.blsNativeROMScheme, OracleComp.interpret_map,
      OracleComp.interpret_query, StateT.run_map, hlook, PMF.monad_map_eq_map, PMF.pure_map,
      hshift, Bool.false_and]

-- Concrete uniqueness and SUF-CMA = EUF-CMA game equality for `biDecodablePrimePairing`.
example (n : ℕ) (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    wordSufCmaGame
        ⟨biDecodablePrimePairing.G₀.encode d7, biDecodablePrimePairing.G₀.encode_injective d7⟩
        (biDecodablePrimePairing.blsNativeROMScheme n d7) forger =
      wordEufCmaGame
        ⟨biDecodablePrimePairing.G₀.encode d7, biDecodablePrimePairing.G₀.encode_injective d7⟩
        (biDecodablePrimePairing.blsNativeROMScheme n d7) forger :=
  biDecodablePrimePairing.wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame n d7 forger

/-! ### Banked Coron reduction boundary checks -/

-- Forgery win case (`α = 2, β = 3` on `d7`, target `(α * β) • 1 = 6`): signing `"s"` draws
-- `(false, 4)` (replying `4 • u₀ = 1` without aborting), hashing `"f"` draws `(true, 5)` (replying
-- `v₀ + 5 • 1 = 1`), and forgiving `("f", 2 • 1 = 2)` extracts `2 - 5 • u₀ = 2 - 3 = 6`.
example :
    let u₀ : primeDecodablePairing.G₀.Carrier d7 := 2
    let v₀ : primeDecodablePairing.G₀.Carrier d7 := 3
    let samples : List (Bool × ZMod (primeDecodablePairing.G₀.order d7)) := [(false, 4), (true, 5)]
    let prog : OracleComp (ForgerSpec (List Bool) (List Bool)
        (primeDecodablePairing.G₀.Carrier d7) (primeDecodablePairing.G₀.Carrier d7))
        (List Bool × primeDecodablePairing.G₀.Carrier d7) := do
      let _ ← OracleComp.query (Sum.inl [false])
      let h ← OracleComp.query (Sum.inr [true])
      return ([true], (2 : ZMod 7) • h)
    let res :=
      (OracleComp.interpret
        (primeDecodablePairing.toPairingGroupFamily.blsBankedReductionStep d7 u₀ v₀ samples)
        prog).run ([], false, 0)
    primeDecodablePairing.toPairingGroupFamily.blsBankedReductionFinish d7 u₀ samples res.1 res.2 =
      (6 : ZMod 7) := by
  decide

-- Abort case: if a signing query hits a `coin = true` sample, `blsBankedReductionStep` sets
-- `aborted = true` and `blsBankedReductionFinish` returns `0` even if a valid signature is output.
example :
    let u₀ : primeDecodablePairing.G₀.Carrier d7 := 2
    let v₀ : primeDecodablePairing.G₀.Carrier d7 := 3
    let samples : List (Bool × ZMod (primeDecodablePairing.G₀.order d7)) := [(true, 4), (true, 5)]
    let prog : OracleComp (ForgerSpec (List Bool) (List Bool)
        (primeDecodablePairing.G₀.Carrier d7) (primeDecodablePairing.G₀.Carrier d7))
        (List Bool × primeDecodablePairing.G₀.Carrier d7) := do
      let _ ← OracleComp.query (Sum.inl [false])
      let h ← OracleComp.query (Sum.inr [true])
      return ([true], (2 : ZMod 7) • h)
    let res :=
      (OracleComp.interpret
        (primeDecodablePairing.toPairingGroupFamily.blsBankedReductionStep d7 u₀ v₀ samples)
        prog).run ([], false, 0)
    res.2.2.1 = true ∧
      primeDecodablePairing.toPairingGroupFamily.blsBankedReductionFinish
        d7 u₀ samples res.1 res.2 = (0 : ZMod 7) := by
  decide

/-! ### Native `IsOraclePPT` forger and Bertrand-prime asymptotic instantiation -/

/-- Adaptive native forger: requests one signature on `[]`, queries the random oracle on that reply,
and returns a candidate forgery pair. -/
private def nativeForger (_ : ℕ) (_ : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let sig ← List.take 1 <$> ProbOracleComp.query (false, [])
  let digest ← List.take 3 <$> ProbOracleComp.query (true, sig)
  return (digest, sig)

private theorem nativeForger_ppt : IsOraclePPT (encProd encBits encBits) nativeForger := by
  unfold IsOraclePPT nativeForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  fun_prop

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private def bertrandPrime (n : ℕ) : primeDecodablePairing.G₀.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (primeDecodablePairing.G₀.encDesc (bertrandPrime n)).length := by
  refine PolynomiallyBounded.of_forall_le 2 1 fun n => ?_
  change (exists_bertrandPrime n).choose.bits.length ≤ _
  have hle := (exists_bertrandPrime n).choose_spec.2.2
  have hsize : (exists_bertrandPrime n).choose.size ≤ n + 2 := by
    apply Nat.size_le.mpr
    have hpos := Nat.two_pow_pos n
    rw [pow_succ, pow_succ]
    omega
  rw [Nat.size_eq_bits_len, pow_one]
  omega

private instance instFintypePrimeCarrier (p : PrimeDesc) :
    Fintype (primeDecodablePairing.G₀.Carrier p) :=
  @ZMod.fintype p.val ⟨p.property.ne_zero⟩

-- Discharging parameter bounds with Bertrand primes leaves only the co-CDH assumption for
-- `[BonehShoup2023]` Theorem 15.1 (which itself fails on `primeFields`, so this checks consistency
-- of the asymptotic `EUFCMA` and `SUFCMA` endpoints and their application to `nativeForger`).
example
    (hCoCDH : biDecodablePrimePairing.G₀.CoCDH biDecodablePrimePairing.G₁
      fun n => PMF.pure (bertrandPrime n)) :
    ROMSignature.EUFCMA
        (fun n => ⟨biDecodablePrimePairing.G₀.encode (bertrandPrime n),
          biDecodablePrimePairing.G₀.encode_injective _⟩)
        (fun n => biDecodablePrimePairing.blsNativeROMScheme n (bertrandPrime n)) ∧
      ROMSignature.SUFCMA
        (fun n => ⟨biDecodablePrimePairing.G₀.encode (bertrandPrime n),
          biDecodablePrimePairing.G₀.encode_injective _⟩)
        (fun n => biDecodablePrimePairing.blsNativeROMScheme n (bertrandPrime n)) :=
  ⟨CoCDH.eufCma_blsNativeROMScheme biDecodablePrimePairing hCoCDH polynomiallyBounded_bertrandPrime,
   CoCDH.sufCma_blsNativeROMScheme biDecodablePrimePairing hCoCDH polynomiallyBounded_bertrandPrime⟩

example
    (hCoCDH : biDecodablePrimePairing.G₀.CoCDH biDecodablePrimePairing.G₁
      fun n => PMF.pure (bertrandPrime n)) :
    Negligible fun n => Game.succProbability (wordSufCmaGame
      ⟨biDecodablePrimePairing.G₀.encode (bertrandPrime n),
        biDecodablePrimePairing.G₀.encode_injective _⟩
      (biDecodablePrimePairing.blsNativeROMScheme n (bertrandPrime n)) (nativeForger n)) :=
  (CoCDH.sufCma_blsNativeROMScheme biDecodablePrimePairing hCoCDH
    polynomiallyBounded_bertrandPrime).negligible nativeForger nativeForger_ppt

/-! ### `Qs = 0, Qro > 0` saved-coin tightness witness and `5.44 < 6` boundary check -/

/-- Native saved-coin machine that issues a hash query (`op = true`) on every clocked step without
ever querying the signing channel (`op = false`). -/
private def hashOnlyMachine : MultiTapePTM 0 Bool Unit Bool where
  initial := ()
  tr _ _ _ _ _ := .query true ()

private theorem isCostBounded_signingCost_hashOnlyMachine {Digest : Type}
    (digestEnc : Digest ↪ List Bool) (coins : List Bool) {input : List Bool}
    (cfg : MultiTapeMachine.Config 0 Bool Unit Bool input) :
    OracleComp.IsCostBounded signingCost
      (hashOnlyMachine.runConfigFromCoins (wordQuery digestEnc) coins cfg) 0 := by
  induction coins generalizing cfg with
  | nil =>
    simpa only [runConfigFromCoins_nil] using
      OracleComp.IsCostBounded.pure (cost := signingCost) cfg 0
  | cons bit tl ih =>
    rw [runConfigFromCoins_cons]
    have hone : OracleComp.IsCostBounded signingCost
        (hashOnlyMachine.runConfigFrom (pure bit) (wordQuery digestEnc) 1 cfg) 0 := by
      cases hs : cfg.tapes.state with
      | none =>
        simpa only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs] using
          OracleComp.IsCostBounded.pure (cost := signingCost) cfg 0
      | some state =>
        simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs, map_pure,
          pure_bind, hashOnlyMachine]
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).bind
          fun _ => .pure _ 0
    exact (hone.bind ih).mono (by omega)

private theorem callBounded_hashOnlyMachine {Digest : Type} (digestEnc : Digest ↪ List Bool)
    (c e keyC keyD n : ℕ) :
    (savedCoinForger hashOnlyMachine digestEnc c e keyC keyD n).CallBounded
      0 (savedCoinBudget c e keyC keyD n) := by
  intro pk coins
  refine ⟨?_, (ROMSignature.callBounded_savedCoinForger hashOnlyMachine digestEnc
    c e keyC keyD n pk coins).2⟩
  dsimp only [savedCoinForger, savedWordReplay, savedRawWordReplay]
  split_ifs
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isCostBounded_signingCost_hashOnlyMachine digestEnc _ _))
  · exact .pure _ 0

private def hashAudit : (q : List Bool ⊕ List Bool) →
    StateT (List (List Bool ⊕ List Bool)) Id
      (ForgerSpec (List Bool) (List Bool) (List Bool) Bool q)
  | .inl word, log => (word, log ++ [.inl word])
  | .inr word, log => (word.headD false, log ++ [.inr word])

-- Positive witness (`Qs = 0, Qro = savedCoinBudget 1 10 1 1 n >= n ^ 10 > 0`):
-- `hashOnlyMachine` genuinely logs hash queries and zero signing queries, certifies
-- `blsBankedCoCDHAdversary` PPT with `Qs = 0`, and attains the `Q_s`-only factor
-- `5.44 * (0 + 1) = 5.44` independently of `Qro n >= n ^ 10`.
example (n : ℕ) :
    ((OracleComp.interpret hashAudit
      ((savedCoinForger hashOnlyMachine encBool 1 10 1 1 2).forge [] [false])).run []).2 =
      [.inr []] ∧
    (biDecodablePrimePairing.blsBankedCoCDHAdversary hashOnlyMachine 1 10 1 1
      (fun _ => 0) (savedCoinBudget 1 10 1 1)).IsPPT ∧
    (Game.succProbability (eufCmaGame
      (biDecodablePrimePairing.blsNativeROMScheme n (bertrandPrime n))
      (savedCoinForger hashOnlyMachine
        ⟨biDecodablePrimePairing.G₀.encode (bertrandPrime n),
          biDecodablePrimePairing.G₀.encode_injective _⟩ 1 10 1 1 n)) : ℝ) ≤
      5.44 *
        ((Game.succProbability
          (biDecodablePrimePairing.G₀.coCdhGame biDecodablePrimePairing.G₁
            (fun m => PMF.pure (bertrandPrime m))
            (biDecodablePrimePairing.blsBankedCoCDHAdversary hashOnlyMachine 1 10 1 1
              (fun _ => 0) (savedCoinBudget 1 10 1 1)) n) : ℝ) +
          ((savedCoinBudget 1 10 1 1 n + 1 : ℕ) : ℝ) / 2 ^ n) +
        (biDecodablePrimePairing.G₀.order (bertrandPrime n) : ℝ)⁻¹ + 1 / 2 ^ n := by
  refine ⟨rfl,
    biDecodablePrimePairing.isPPT_blsBankedCoCDHAdversary hashOnlyMachine 1 10 1 1
      (fun _ => 0) (savedCoinBudget 1 10 1 1) false (by realize_ppt)
      (by realize_ppt [savedCoinBudget]), ?_⟩
  have h :=
    DecodablePairingGroupFamily.succProbability_eufCmaGame_blsNativeROMScheme_savedCoin_le_coCdh
      biDecodablePrimePairing bertrandPrime hashOnlyMachine 1 10 1 1 n (fun _ => 0)
      (savedCoinBudget 1 10 1 1) false (callBounded_hashOnlyMachine _ 1 10 1 1 n)
  simpa only [blsWithDescForger_false, Nat.zero_add, Nat.cast_one, mul_one] using h

-- Boundary and negative witness: `2 * 2.72 = 5.44 < 6` (`6 / 2.72 = 75 / 34 > 2`), and
-- `savedCoinBudget 1 10 1 1 n >= n ^ 10` blows up `6 * (budget + 1)` over `5.44`.
example (n : ℕ) :
    (2 * 2.72 : ℝ) = 5.44 ∧ (5.44 : ℝ) < 6 ∧ (6 : ℝ) / 2.72 = 75 / 34 ∧ (2 : ℝ) < 75 / 34 ∧
      n ^ 10 ≤ savedCoinBudget 1 10 1 1 n ∧
      (5.44 : ℝ) < 6 * ((savedCoinBudget 1 10 1 1 n + 1 : ℕ) : ℝ) := by
  have hpow : n ^ 10 ≤ savedCoinBudget 1 10 1 1 n := by
    dsimp only [savedCoinBudget]
    rw [one_mul]
    exact Nat.pow_le_pow_left (by omega) 10
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hpow, ?_⟩
  have hpos : (1 : ℝ) ≤ ((savedCoinBudget 1 10 1 1 n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (savedCoinBudget 1 10 1 1 n)
  linarith

/-! ### Parameter-aware `(1^n, d, pk)` forger calling `blsWordVerify` on `bertrandPrime` -/

/-- Parameter-aware uniform word forger receiving `(d, pk)`: requests a signature on `[false]`,
invokes `P.blsWordVerify d` (routed to the hash channel `true`) to self-check the reply using `d`,
and hashes `[true]` when verification succeeds. -/
private def verifyingParamForger (P : BiDecodablePairingGroupFamily) (_ : ℕ)
    (dp : P.G₀.Desc × List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let limit := (P.G₀.encDesc dp.1).length + 4
  let sig ← List.take limit <$> ProbOracleComp.query (false, [false])
  let ok ← ProbOracleComp.simulate
    (fun req => List.take (limit + 1) <$> ProbOracleComp.query (true, req.2))
    (P.blsWordVerify dp.1 limit dp.2 [false] sig)
  let msg := if ok then [true] else []
  let digest ← List.take limit <$> ProbOracleComp.query (true, msg)
  return (msg, digest)

private theorem isOraclePPTOn_verifyingParamForger (P : BiDecodablePairingGroupFamily) :
    IsOraclePPTOn P.G₀.encDiscreteLogInput (encProd encBits encBits)
      (fun input => verifyingParamForger P input.1 input.2) := by
  have : IsOraclePPTOn
      (encProd P.G₀.encDiscreteLogInput encBits) encBool
      (fun p : (ℕ × P.G₀.Desc × List Bool) × List Bool =>
        ProbOracleComp.simulate
          (fun req =>
            List.take ((P.G₀.encDesc p.1.2.1).length + 4 + 1) <$>
              ProbOracleComp.query (true, req.2))
          (P.blsWordVerify p.1.2.1 ((P.G₀.encDesc p.1.2.1).length + 4) p.1.2.2 [false] p.2)) :=
    P.isOraclePPTOn_blsWordVerify.isOraclePPTOn_simulate (operationEncoding := encUnit)
      (prepare := fun p : (ℕ × P.G₀.Desc × List Bool) × List Bool =>
        (p.1.2.1, (P.G₀.encDesc p.1.2.1).length + 4, p.1.2.2, [false], p.2))
      (by
        dsimp only [PrimeOrderGroupFamily.encDiscreteLogInput]
        realize_ppt)
      (by
        dsimp only [encStatelessHandlerCall, PrimeOrderGroupFamily.encDiscreteLogInput]
        realize_ppt)
  dsimp only [PrimeOrderGroupFamily.encDiscreteLogInput]
  realize_ppt [verifyingParamForger]

-- Non-vacuity of the `blsWordVerify` self-check inside `verifyingParamForger`: on `d7` with key
-- `5` and hash digest `3`, the routed `blsWordVerify` call evaluates to `true`.
example :
    ProbOracleComp.runWith
      (fun (q : Bool × List Bool) (log : List (Bool × List Bool)) =>
        PMF.pure (if q.1 then Nat.bits 3 else [true], q :: log))
      (verifyingParamForger biDecodablePrimePairing 0 (d7, Nat.bits 5)) [] =
      PMF.pure (([true], Nat.bits 3),
        [(true, [true]), (true, [false]), (false, [false])]) := by
  simp only [verifyingParamForger, blsWordVerify,
    show decide (0 < (encPrime d7).length + 4) = true from by decide, ↓reduceIte,
    ProbOracleComp.simulate, OracleComp.substitute_eq_interpret, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    OracleComp.interpret_map, OracleComp.interpret_bind, OracleComp.interpret_pure,
    ProbOracleComp.interpret_query, PMF.pure_bind, PMF.pure_map]
  congr 1

private theorem exists_bertrandSetupBound :
    ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (PMF.pure (bertrandPrime n)).support,
        (biDecodablePrimePairing.G₀.encDesc d).length ≤ upper n :=
  ⟨fun n => (biDecodablePrimePairing.G₀.encDesc (bertrandPrime n)).length,
    polynomiallyBounded_bertrandPrime,
    fun _ _ hd => by simp only [PMF.mem_support_pure_iff] at hd; rw [hd]⟩

-- Generic positive witness for parameter-aware `BLSSetupEUFCMA` and `BLSSetupSUFCMA` over an
-- arbitrary `BiDecodablePairingGroupFamily` and setup law `setup`, discharging
-- `verifyingParamForger P` (which calls `blsWordVerify` on `d`).
example (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    [∀ d, Fintype (P.G₀.Carrier d)]
    (hCoCDH : P.G₀.CoCDH P.G₁ setup)
    (hsetup : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n) :
    P.BLSSetupEUFCMA setup ∧
      P.BLSSetupSUFCMA setup ∧
      Negligible (fun n => Game.succProbability
        (P.blsSetupSufCmaGame setup (verifyingParamForger P) n)) := by
  have hEuf := CoCDH.blsSetupEufCma P hCoCDH hsetup
  have hSuf := CoCDH.blsSetupSufCma P hCoCDH hsetup
  exact ⟨hEuf, hSuf, Game.Indistinguishable.negligible_succProbability hSuf
    (verifyingParamForger P) (isOraclePPTOn_verifyingParamForger P)⟩

-- Unconditional concrete witness on noncomputable `bertrandPrime`: instantiates
-- `exists_blsSetupEufCmaGame_le_coCdh` for `verifyingParamForger` with no `hCoCDH` hypothesis
-- and certifies that the extracted `blsBankedCoCDHAdversary` is PPT.
example :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      (biDecodablePrimePairing.blsBankedCoCDHAdversary machine c e keyC keyD
        (withDesc := true)).IsPPT ∧
      ∀ n : ℕ,
        let budget := savedCoinBudget c e keyC keyD n
        (Game.succProbability
          (biDecodablePrimePairing.blsSetupEufCmaGame (fun m => PMF.pure (bertrandPrime m))
            (verifyingParamForger biDecodablePrimePairing) n) : ℝ) ≤
          5.44 * ((budget + 1 : ℕ) : ℝ) *
            ((Game.succProbability
              (biDecodablePrimePairing.G₀.coCdhGame biDecodablePrimePairing.G₁
                (fun m => PMF.pure (bertrandPrime m))
                (biDecodablePrimePairing.blsBankedCoCDHAdversary machine c e keyC keyD
                  (withDesc := true)) n) : ℝ) +
              ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) +
            ((∑' d, ((PMF.pure (bertrandPrime n) d).toNNReal *
              (biDecodablePrimePairing.G₀.order d : ℝ≥0)⁻¹) : ℝ≥0) : ℝ) + 1 / 2 ^ n := by
  obtain ⟨k, Control, hfin, machine, c, e, keyC, keyD, hle⟩ :=
    biDecodablePrimePairing.exists_blsSetupEufCmaGame_le_coCdh exists_bertrandSetupBound
      (isOraclePPTOn_verifyingParamForger biDecodablePrimePairing)
  exact ⟨k, Control, hfin, machine, c, e, keyC, keyD,
    biDecodablePrimePairing.isPPT_blsBankedCoCDHAdversary machine c e keyC keyD (withDesc := true),
    hle⟩

/-! ### Nonvacuity of `PrimeOrderGroupFamily.CoCDH` and `PairingGroupFamily.DecisionBDH` -/

/-- **Parameter-aware BLS EUF-CMA fails for every fixed group**, since the uniform `0`-query
forger `blsZeroSigParamForger` succeeds with constant probability at least `(P.G₀.order d)⁻¹`. -/
public theorem not_blsSetupEufCma_const (P : BiDecodablePairingGroupFamily)
    [∀ d', Fintype (P.G₀.Carrier d')] (d : P.G₀.Desc) :
    ¬ P.BLSSetupEUFCMA (fun _ => PMF.pure d) := by
  intro hEuf
  have hneg := negligible_of_le
    (Game.Indistinguishable.negligible_succProbability hEuf
      (blsZeroSigParamForger P.toPairingGroupFamily)
      (isOraclePPTOn_blsZeroSigParamForger P.toPairingGroupFamily))
    (P.inv_order_le_succProbability_blsSetupEufCmaGame_zeroSig d)
  exact not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) hneg

/-- **Parameter-aware BLS SUF-CMA fails for every fixed group**, since `blsZeroSigParamForger`
succeeds with constant probability at least `(P.G₀.order d)⁻¹`. -/
public theorem not_blsSetupSufCma_const (P : BiDecodablePairingGroupFamily)
    [∀ d', Fintype (P.G₀.Carrier d')] (d : P.G₀.Desc) :
    ¬ P.BLSSetupSUFCMA (fun _ => PMF.pure d) := by
  intro hSuf
  have hneg := negligible_of_le
    (Game.Indistinguishable.negligible_succProbability hSuf
      (blsZeroSigParamForger P.toPairingGroupFamily)
      (isOraclePPTOn_blsZeroSigParamForger P.toPairingGroupFamily))
    (P.inv_order_le_succProbability_blsSetupSufCmaGame_zeroSig d)
  exact not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) hneg

-- Concrete numeric constant-group break on `d7` (`order d7 = 7`) for both parameter-aware games.
example (n : ℕ) :
    (1 : ℝ≥0) / 7 ≤ Game.succProbability
        (biDecodablePrimePairing.blsSetupEufCmaGame (fun _ => PMF.pure d7)
          (blsZeroSigParamForger biDecodablePrimePairing.toPairingGroupFamily) n) ∧
      (1 : ℝ≥0) / 7 ≤ Game.succProbability
        (biDecodablePrimePairing.blsSetupSufCmaGame (fun _ => PMF.pure d7)
          (blsZeroSigParamForger biDecodablePrimePairing.toPairingGroupFamily) n) := by
  have hord : (biDecodablePrimePairing.G₀.order d7 : ℝ≥0) = 7 := rfl
  refine ⟨?_, ?_⟩
  · simpa only [one_div, hord] using
      biDecodablePrimePairing.inv_order_le_succProbability_blsSetupEufCmaGame_zeroSig d7 n
  · simpa only [one_div, hord] using
      biDecodablePrimePairing.inv_order_le_succProbability_blsSetupSufCmaGame_zeroSig d7 n

/-- **Co-CDH fails for every fixed group and companion**, since `CoCDH` implies `DiscreteLog` and
guessing `0` succeeds with constant probability `1 / q`. -/
public theorem not_coCdh_const (F : PrimeOrderGroupFamily) (C : F.Companion) (d : F.Desc) :
    ¬ F.CoCDH C fun _ => PMF.pure d := by
  intro hCoCDH
  have hneg := hCoCDH.discreteLog (guessZero F) (guessZero_isPPT F)
  simp only [succProbability_discreteLogGame_guessZero] at hneg
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)) hneg

/-- **Decision BDH fails for every fixed pairing group**, since `DecisionBDH.negligible_inv_order`
makes `(P.G₀.order d)⁻¹` negligible whereas for a constant group it is positive. -/
public theorem not_decisionBDH_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ P.DecisionBDH fun _ => PMF.pure d :=
  fun h => not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    h.negligible_inv_order

end CslibFrontierTests.Crypto.BLSSignature
