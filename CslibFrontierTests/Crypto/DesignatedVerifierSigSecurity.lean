/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.DesignatedVerifierSig
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.Negligible
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for computational designated-verifier signature security

Concrete `primeFields` smoke tests (`dvsSignWords`, `dvsSimSignWords`, `dvsVerifyBits`,
`dvsForkOutput` on both `side = false` and `side = true`, and decoder roundtrips), an unconditional
Bertrand-prime instantiation of `DiscreteLog.eufCma_dvsNativeROMScheme` with width `n + 2`
(strictly larger than the group order, verifying no challenge-size bound is needed) applied to an
explicit `IsOraclePPT` adaptive forger, a concrete `Q = 1` adaptive distinguisher instantiation of
`advantage_dvsROMSign_simSign_le`, and `#print axioms` guards.
-/

public section

namespace CslibFrontierTests.Crypto.DesignatedVerifierSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.Protocols.DesignatedVerifierSig Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal

/-! ### Concrete word-level signing, verification, and fork extraction on `ZMod 7` -/

/-- Prime modulus `7` for concrete `primeFields` smoke tests. -/
@[expose] def d7 : primeFields.Desc := ⟨7, by decide⟩

/-- Sample public key `(pkS = 3, pkV = 5)` in `ZMod 7`. -/
@[expose] def samplePK7 : DVSPublicKey :=
  ⟨primeFields.encode d7 (3 : ZMod 7), primeFields.encode d7 (5 : ZMod 7)⟩

/-- Sample secret key `(skS = 3, pkS = 3, pkV = 5)` in `ZMod 7`. -/
@[expose] noncomputable def sampleSK7 : DVSSecretKey :=
  ⟨primeFields.encScalar d7 3, primeFields.encode d7 (3 : ZMod 7),
    primeFields.encode d7 (5 : ZMod 7)⟩

/-- Sample signing randomness `(r = 2, cSim = 4, sSim = 6)` mod `7`. -/
@[expose] def sampleRand7 : Rand (primeFields.order d7) := ⟨2, 4, 6⟩

/-- Sample random-oracle answer word representing `5`. -/
@[expose] def roAnswer5 : List Bool := [true, false, true]

/-- Sample real DVS signature word for `skS = 3`, `sampleRand7`, and `roAnswer5`. -/
@[expose] noncomputable def realSig7 : List Bool :=
  primeFields.dvsSignWords d7 sampleSK7 [true] sampleRand7 roAnswer5

/-- Sample simulated DVS signature word for `skV = 5`, `sampleRand7`, and `roAnswer5`. -/
@[expose] noncomputable def simSig7 : List Bool :=
  primeFields.dvsSimSignWords d7 (primeFields.encScalar d7 5) sampleRand7 roAnswer5

example :
    (dvsPKDecoder.decode (encDVSPublicKey samplePK7)).pkVWord = [true, false, true] := by
  rw [dvsPKDecoder.decode_enc]
  decide

example :
    (dvsSKDecoder.decode (encDVSSecretKey sampleSK7)).skSWord = [true, true] := by
  rw [dvsSKDecoder.decode_enc]
  dsimp only [sampleSK7, PrimeOrderGroupFamily.encScalar]
  decide

example :
    (dvsSigWordDecoder.decode (encDVSSigWord ⟨[true], [false, true], [false], [true]⟩)).s1Word =
      [false, true] := by
  rw [dvsSigWordDecoder.decode_enc]

/-- Real signatures produced by `dvsSignWords` pass `dvsVerifyBits` under matching RO output. -/
theorem realSig7_verifies : primeFields.dvsVerifyBits d7 realSig7 roAnswer5 = true := by
  dsimp only [realSig7, PrimeOrderGroupFamily.dvsSignWords, PrimeOrderGroupFamily.dvsVerifyBits]
  rw [dvsSigWordDecoder.decode_enc]
  decide

/-- Real signatures are rejected by `dvsVerifyBits` under mismatched RO output. -/
theorem realSig7_rejects_wrong_ro : primeFields.dvsVerifyBits d7 realSig7 [false] = false := by
  dsimp only [realSig7, PrimeOrderGroupFamily.dvsSignWords, PrimeOrderGroupFamily.dvsVerifyBits]
  rw [dvsSigWordDecoder.decode_enc]
  decide

/-- Simulated signatures produced by `dvsSimSignWords` pass `dvsVerifyBits` on matching RO. -/
theorem simSig7_verifies : primeFields.dvsVerifyBits d7 simSig7 roAnswer5 = true := by
  dsimp only [simSig7, PrimeOrderGroupFamily.dvsSimSignWords, PrimeOrderGroupFamily.dvsVerifyBits]
  rw [dvsSigWordDecoder.decode_enc]
  decide

/-- Simulated signatures are rejected by `dvsVerifyBits` under mismatched RO output. -/
theorem simSig7_rejects_wrong_ro : primeFields.dvsVerifyBits d7 simSig7 [false] = false := by
  dsimp only [simSig7, PrimeOrderGroupFamily.dvsSimSignWords, PrimeOrderGroupFamily.dvsVerifyBits]
  rw [dvsSigWordDecoder.decode_enc]
  decide

/-- First concrete accepting signature transcript over `ZMod 7` (`c₁=2, s₁=0, c₂=1, s₂=0`). -/
@[expose] def forkSig1 : DVSSigWord := ⟨[false, true], [], [true], []⟩

/-- Second concrete accepting signature transcript over `ZMod 7` (`c₁'=4, s₁'=6, c₂'=3, s₂'=3`). -/
@[expose] def forkSig2 : DVSSigWord :=
  ⟨[false, false, true], [false, true, true], [true, true], [true, true]⟩

/-- When `side = false`, `dvsForkOutput` extracts signer secret `skS = 3` (`[true, true]`). -/
theorem forkSig_extract_false :
    primeFields.dvsForkOutput d7 false (1, [true], encDVSSigWord forkSig1)
      (1, [false], encDVSSigWord forkSig2) = [true, true] := by
  dsimp only [PrimeOrderGroupFamily.dvsForkOutput]
  rw [dvsSigWordDecoder.decode_enc, dvsSigWordDecoder.decode_enc]
  decide

/-- When `side = true`, `dvsForkOutput` extracts verifier secret `skV = 5`
(`101` in LSB binary). -/
theorem forkSig_extract_true :
    primeFields.dvsForkOutput d7 true (1, [true], encDVSSigWord forkSig1)
      (1, [false], encDVSSigWord forkSig2) = [true, false, true] := by
  dsimp only [PrimeOrderGroupFamily.dvsForkOutput]
  rw [dvsSigWordDecoder.decode_enc, dvsSigWordDecoder.decode_enc]
  decide

/-! ### Asymptotic EUF-CMA instantiation over Bertrand primes with wide challenges `n + 2` -/

/-- Minimal adaptive word forger making one signing query and one hash query. -/
private def dvsTestForger (_ : ℕ) (_ : List Bool) :
    WordOracleComp Bool (List Bool × List Bool) := do
  let sig ← List.take 1 <$> ProbOracleComp.query (false, [])
  let digest ← List.take 3 <$> ProbOracleComp.query (true, sig)
  return (digest, sig)

/-- `dvsTestForger` satisfies `IsOraclePPT`. -/
private theorem dvsTestForger_ppt :
    IsOraclePPT (encProd encBits encBits) dvsTestForger := by
  unfold IsOraclePPT dvsTestForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  exact (ComputableInPolyTime.isOraclePPTOn (by fun_prop))

/-- Existence of a Bertrand prime `2 ^ n < p ≤ 2 * 2 ^ n`. -/
private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

/-- Unconditional Bertrand prime family `2 ^ n < p ≤ 2 ^ (n + 1)` over `primeFields`. -/
private noncomputable def bertrandPrime (n : ℕ) : primeFields.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

/-- The encoded Bertrand prime has linear length `O(n + 1)`. -/
private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length := by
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

/-- Wide challenge width `n + 2` (strictly exceeding `order (bertrandPrime n)`) has negligible
collision probability `2 ^ (-(n + 2))`. -/
private theorem negligible_wide_challenge :
    Negligible fun n => (1 / 2 ^ (n + 2) : ℝ≥0) := by
  have hbound : ∀ n, ((1 / 2 ^ (n + 2) : ℝ≥0) : ℝ) ≤ (1 / 2 ^ n : ℝ≥0) := fun n => by
    push_cast
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    exact_mod_cast Nat.pow_le_pow_right two_pos (by omega : n ≤ n + 2)
  negligible using hbound

/-- EUF-CMA of `dvsNativeROMScheme` over Bertrand primes with wide `n + 2`-bit challenges requires
only `primeFields.DiscreteLog` (no `2 ^ w ≤ q` assumption), exercised on `dvsTestForger`. -/
private theorem eufCma_bertrand_wide_forger
    (hDL : primeFields.DiscreteLog fun n => PMF.pure (bertrandPrime n)) :
    Negligible fun n => Game.succProbability (wordEufCmaGame (encBitString (n + 2))
      (primeFields.dvsNativeROMScheme n (bertrandPrime n) (n + 2)) (dvsTestForger n)) :=
  (DiscreteLog.eufCma_dvsNativeROMScheme primeFields hDL polynomiallyBounded_bertrandPrime
    (width := fun n => n + 2) (by fun_prop) negligible_wide_challenge).negligible
    dvsTestForger dvsTestForger_ppt

/-! ### Adaptive interactive non-transferability instantiation -/

/-- Simple `1`-signing-query + `1`-RO-query distinguisher against `DVSOrROSpec 4`. -/
private noncomputable def dvsTestDistinguisher : ProbOracleComp (DVSOrROSpec 4) Bool := do
  let sig ← OracleComp.query (Sum.inr (Sum.inl [true]))
  let _ ← OracleComp.query (Sum.inr (Sum.inr sig))
  return sig.isEmpty

/-- `dvsTestDistinguisher` has signing-query cost at most `1`. -/
private theorem isCostBounded_dvsTestDistinguisher :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      dvsTestDistinguisher 1 := by
  unfold dvsTestDistinguisher
  exact OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inl [true])) _ 0 fun sig =>
    OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inr sig)) _ 0 fun _ =>
      OracleComp.IsCostBounded.pure sig.isEmpty 0

/-- Instantiation of `advantage_dvsROMSign_simSign_le` on `d7` for `Q = 1` (`≤ 6 / 2 ^ n`). -/
private theorem dvsTestDistinguisher_advantage_le (n : ℕ)
    (skS skV : ZMod (primeFields.order d7)) :
    let pkSWord := primeFields.encode d7 (skS • primeFields.generator d7)
    let pkVWord := primeFields.encode d7 (skV • primeFields.generator d7)
    let pkWord := encDVSPublicKey ⟨pkSWord, pkVWord⟩
    let skWord := encDVSSecretKey ⟨primeFields.encScalar d7 skS, pkSWord, pkVWord⟩
    let reply : List Bool → StateT Unit PMF (BitString 4) :=
      fun _ _ => (PMF.uniformOfFintype (BitString 4)).map (·, ())
    let realOracle := dvsSignOrROOracle 4 reply (primeFields.dvsROMSign n d7 4 skWord)
    let simOracle :=
      dvsSignOrROOracle 4 reply (primeFields.dvsROMSimSign n d7 4 (primeFields.encScalar d7 skV)
        pkWord)
    |((ProbOracleComp.runWith realOracle dvsTestDistinguisher ()).map Prod.fst true).toReal -
      ((ProbOracleComp.runWith simOracle dvsTestDistinguisher ()).map Prod.fst true).toReal| ≤
      6 * (1 : ℝ) / 2 ^ n := by
  let reply : List Bool → StateT Unit PMF (BitString 4) :=
    fun _ _ => (PMF.uniformOfFintype (BitString 4)).map (·, ())
  simpa only [Nat.cast_one] using
    primeFields.advantage_dvsROMSign_simSign_le n d7 4 1 skS skV reply () dvsTestDistinguisher
      isCostBounded_dvsTestDistinguisher

/-! ### Axiom hygiene checks -/

/--
info: 'Cslib.Crypto.PrimeOrderGroupFamily.dvsNativeROMScheme_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PrimeOrderGroupFamily.dvsNativeROMScheme_correct

/--
info: 'Cslib.Crypto.PrimeOrderGroupFamily.dvsROMSimSign_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PrimeOrderGroupFamily.dvsROMSimSign_correct

/--
info: 'Cslib.Crypto.PrimeOrderGroupFamily.closeTo_runWith_dvsROMSign_dvsROMSimSign'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PrimeOrderGroupFamily.closeTo_runWith_dvsROMSign_dvsROMSimSign

/--
info: 'Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dvsForkingAdversary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dvsForkingAdversary

/--
info: 'Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.eufCma_dvsNativeROMScheme' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.eufCma_dvsNativeROMScheme

/--
info: 'Cslib.Crypto.PrimeOrderGroupFamily.advantage_dvsROMSign_simSign_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PrimeOrderGroupFamily.advantage_dvsROMSign_simSign_le

/--
info: '_private.CslibFrontierTests.Crypto.DesignatedVerifierSigSecurity.0.CslibFrontierTests.Crypto.DesignatedVerifierSigSecurity.eufCma_bertrand_wide_forger'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eufCma_bertrand_wide_forger

end CslibFrontierTests.Crypto.DesignatedVerifierSigSecurity
