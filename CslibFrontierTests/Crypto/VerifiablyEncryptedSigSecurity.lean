/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Security
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.Pairing
import Mathlib.NumberTheory.Bertrand

/-!
# Tests for word-level BGLS verifiably encrypted signatures and asymptotic security

An ordinary `module` client of `CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Scheme`
and `CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Security`:

1. **Decodable pairing fixture:** reuses `primeDecodablePairing` and `d7` over `ZMod p` from
   `CslibFrontierTests.Crypto.Pairing`.
2. **Concrete word-level execution and encoding boundaries over `ZMod 7`:** exercises
   `isValidVES`, `vesVerifyWord`, and `vesAdjudicateWord` on honest, re-randomized, tampered,
   wrong-key, non-canonical, and malformed inputs.
3. **Asymptotic endpoint ergonomics:** certifies adaptive `VESForger` and
   `VESOpacityNoAdjAdversary` witnesses and instantiates `CoCDH.vesUnforgeable` and
   `CoCDH.vesOpaqueNoAdj` on Bertrand primes.
4. **Nonvacuity witnesses:** shows `not_vesUnforgeable_const` and `not_vesOpaqueNoAdj_const`,
   establishing that both security notions fail for every fixed-group constant parameter sequence
   `fun _ => d`.
-/

set_option linter.privateModule false

noncomputable section

namespace CslibFrontierTests.Crypto.VerifiablyEncryptedSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DecodablePairingGroupFamily
open Cslib.Crypto.VerifiablyEncryptedSig Cslib.Crypto.Protocols.ROMSignature Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped ENNReal NNReal

/-! ### Concrete word-level execution and encoding boundaries over `ZMod 7` -/

private abbrev P7 : PairingGroupFamily := primeDecodablePairing.toPairingGroupFamily

private def pkS7 : List Bool :=
  primeDecodablePairing.G₁.encode d7 ((3 : ZMod 7) • primeDecodablePairing.G₁.generator d7)
private def pkA₁7 : List Bool :=
  primeDecodablePairing.G₀.encode d7 ((4 : ZMod 7) • primeDecodablePairing.G₀.generator d7)
private def pkA₂7 : List Bool :=
  primeDecodablePairing.G₁.encode d7 ((4 : ZMod 7) • primeDecodablePairing.G₁.generator d7)
private def skA7 : List Bool := primeDecodablePairing.G₀.encScalar d7 (4 : ZMod 7)
private def h5Word7 : List Bool := primeDecodablePairing.G₀.encode d7 (5 : ZMod 7)
private def sig5Word7 : List Bool :=
  primeDecodablePairing.G₀.encode d7 ((3 : ZMod 7) • (5 : ZMod 7))

private def vesWord7 (r : ZMod 7) : List Bool :=
  encodeVES primeDecodablePairing.toPairingGroupFamily d7
    ((toParams primeDecodablePairing.toPairingGroupFamily d7).createVES (3 : ZMod 7)
      ((4 : ZMod 7) • primeDecodablePairing.G₀.generator d7) (5 : ZMod 7) r)

private def rerandWord7 (r r' : ZMod 7) : List Bool :=
  encodeVES primeDecodablePairing.toPairingGroupFamily d7
    ((toParams primeDecodablePairing.toPairingGroupFamily d7).reRand
      ((4 : ZMod 7) • primeDecodablePairing.G₀.generator d7) r'
      ((toParams primeDecodablePairing.toPairingGroupFamily d7).createVES (3 : ZMod 7)
        ((4 : ZMod 7) • primeDecodablePairing.G₀.generator d7) (5 : ZMod 7) r))

private theorem vesWord_zmod7_encoding_boundaries :
    isValidVES primeDecodablePairing d7 (vesWord7 2) = true ∧
    isValidVES primeDecodablePairing d7 [] = false ∧
    isValidVES primeDecodablePairing d7 [true] = false ∧
    isValidVES primeDecodablePairing d7 (encWordPair ([true, false], P7.G₀.encode d7 0)) = false ∧
    isValidVES primeDecodablePairing d7 (encWordPair (Nat.bits 8, P7.G₀.encode d7 0)) = false ∧
    vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 [true] = false := by
  decide

private def ves7BadOmegaWord : List Bool :=
  let v := (toParams P7 d7).createVES 3 ((4 : ZMod 7) • P7.G₀.generator d7) 5 2
  encodeVES P7 d7 ⟨v.omega + 1, v.mu⟩

private def ves7BadMuWord : List Bool :=
  let v := (toParams P7 d7).createVES 3 ((4 : ZMod 7) • P7.G₀.generator d7) 5 2
  encodeVES P7 d7 ⟨v.omega, v.mu + 1⟩

private theorem vesWord_zmod7_verify_and_adjudicate :
    vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 (vesWord7 2) = true ∧
    vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 (rerandWord7 2 3) = true ∧
    vesAdjudicateWord P7 d7 skA7 (vesWord7 2) = sig5Word7 ∧
    vesAdjudicateWord P7 d7 skA7 (rerandWord7 2 3) = sig5Word7 ∧
    vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 ves7BadOmegaWord = false ∧
    vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 ves7BadMuWord = false ∧
    vesVerifyWord primeDecodablePairing d7
      (primeDecodablePairing.G₁.encode d7 ((2 : ZMod 7) • primeDecodablePairing.G₁.generator d7))
      pkA₂7 h5Word7 (vesWord7 2) = false ∧
    vesVerifyWord primeDecodablePairing d7 pkS7
      (primeDecodablePairing.G₁.encode d7 ((5 : ZMod 7) • primeDecodablePairing.G₁.generator d7))
      h5Word7 (vesWord7 2) = false := by
  have h1 : vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 (vesWord7 2) = true := by
    rw [pkS7, pkA₂7, h5Word7, vesWord7, vesVerifyWord_iff_verifyVES]
    decide
  have h2 : vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 (rerandWord7 2 3) = true := by
    rw [pkS7, pkA₂7, h5Word7, rerandWord7, vesVerifyWord_iff_verifyVES]
    decide
  have h3 : vesAdjudicateWord P7 d7 skA7 (vesWord7 2) = sig5Word7 := by
    rw [skA7, vesWord7, sig5Word7, vesAdjudicateWord_encodeVES,
      (primeDecodablePairing.G₀.encode_injective d7).eq_iff]
    decide
  have h4 : vesAdjudicateWord P7 d7 skA7 (rerandWord7 2 3) = sig5Word7 := by
    rw [skA7, rerandWord7, sig5Word7, vesAdjudicateWord_encodeVES,
      (primeDecodablePairing.G₀.encode_injective d7).eq_iff]
    decide
  have h5 : vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 ves7BadOmegaWord = false := by
    rw [Bool.eq_false_iff, ne_eq, pkS7, pkA₂7, h5Word7, ves7BadOmegaWord,
      vesVerifyWord_iff_verifyVES]
    decide
  have h6 : vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 ves7BadMuWord = false := by
    rw [Bool.eq_false_iff, ne_eq, pkS7, pkA₂7, h5Word7, ves7BadMuWord,
      vesVerifyWord_iff_verifyVES]
    decide
  have h7 : vesVerifyWord primeDecodablePairing d7
      (primeDecodablePairing.G₁.encode d7 ((2 : ZMod 7) • primeDecodablePairing.G₁.generator d7))
      pkA₂7 h5Word7 (vesWord7 2) = false := by
    rw [Bool.eq_false_iff, ne_eq, pkA₂7, h5Word7, vesWord7, vesVerifyWord_iff_verifyVES]
    decide
  have h8 : vesVerifyWord primeDecodablePairing d7 pkS7
      (primeDecodablePairing.G₁.encode d7 ((5 : ZMod 7) • primeDecodablePairing.G₁.generator d7))
      h5Word7 (vesWord7 2) = false := by
    rw [Bool.eq_false_iff, ne_eq, pkS7, h5Word7, vesWord7, vesVerifyWord_iff_verifyVES]
    decide
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ### Asymptotic API instantiation with adaptive strict-PPT adversaries -/

private def demoVESForger (P : PairingGroupFamily) : VESForger P :=
  fun _ d _ _ _ => do
    let ves ← List.take 4 <$> ProbOracleComp.query (.createVES, [false])
    let _ ← List.take 4 <$> ProbOracleComp.query (.adjudicate, encWordPair ([false], ves))
    let _ ← List.take 4 <$> ProbOracleComp.query (.hash, [true])
    return ([true], encWordPair (P.G₀.encode d 0, P.G₀.encode d 0))

private theorem demoVESForger_isOraclePPT (P : PairingGroupFamily) :
    (demoVESForger P).IsOraclePPT := by
  ppt [VESForger.IsOraclePPT, demoVESForger, encVESPublicInput]

private def demoVESOpacityNoAdjAdversary (P : PairingGroupFamily) :
    VESOpacityNoAdjAdversary P :=
  fun _ d _ _ _ => do
    let _ ← List.take 4 <$> ProbOracleComp.query (false, [true])
    let _ ← List.take 4 <$> ProbOracleComp.query (true, [true])
    return ([true], P.G₀.encode d 0)

private theorem demoVESOpacityNoAdjAdversary_isOraclePPT (P : PairingGroupFamily) :
    (demoVESOpacityNoAdjAdversary P).IsOraclePPT := by
  ppt [VESOpacityNoAdjAdversary.IsOraclePPT, demoVESOpacityNoAdjAdversary, encVESPublicInput]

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

-- Typechecking composition of `CoCDH.vesUnforgeable` and `CoCDH.vesOpaqueNoAdj` on adaptive
-- strict-PPT adversaries. Note that `hCoCDH` is false on the additive `ZMod p` group family
-- `primeDecodablePairing`, and `hdesc` is assumed on `Classical.choose`-defined `bertrandPrime`.
example
    (hCoCDH : primeDecodablePairing.G₀.CoCDH primeDecodablePairing.G₁
      fun n => PMF.pure (bertrandPrime n))
    (hdesc : ComputableInPolyTime bertrandPrime encUnary primeDecodablePairing.G₀.encDesc) :
    Negligible (fun n => Game.succProbability
      (vesUnforgeGame primeDecodablePairing bertrandPrime (demoVESForger P7) n)) ∧
    Negligible (fun n => Game.succProbability
      (vesOpacityNoAdjGame primeDecodablePairing (fun n => PMF.pure (bertrandPrime n))
        (demoVESOpacityNoAdjAdversary P7) n)) := by
  have hunf := CoCDH.vesUnforgeable primeDecodablePairing hCoCDH hdesc
  have hopa := CoCDH.vesOpaqueNoAdj primeDecodablePairing hCoCDH (by
    obtain ⟨c, k, hc⟩ := polynomiallyBounded_iff_le.mp polynomiallyBounded_bertrandPrime
    refine ⟨c, k, fun n d hd => ?_⟩
    rw [PMF.mem_support_pure_iff] at hd
    subst hd
    exact hc n)
  exact ⟨hunf (demoVESForger P7) (demoVESForger_isOraclePPT P7),
    hopa (demoVESOpacityNoAdjAdversary P7) (demoVESOpacityNoAdjAdversary_isOraclePPT P7)⟩

/-! ### Nonvacuity of `VESUnforgeable` and `VESOpaqueNoAdj` -/

private def zeroVESForger (P : PairingGroupFamily) : VESForger P :=
  fun _ d _ _ _ => pure ([], encWordPair (P.G₀.encode d 0, P.G₀.encode d 0))

private theorem zeroVESForger_isOraclePPT (P : PairingGroupFamily) :
    (zeroVESForger P).IsOraclePPT := by
  ppt [VESForger.IsOraclePPT, zeroVESForger, encVESPublicInput]

private theorem inv_order_le_vesUnforgeGame_zero (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (n : ℕ) :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (vesUnforgeGame P (fun _ => d)
        (zeroVESForger P.toPairingGroupFamily) n) := by
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    rw [← Nat.card_eq_fintype_card]; exact P.G₀.card_carrier d
  have hne : ((P.G₀.order d : ℝ≥0)) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
  have hge : (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      (vesUnforgeGame P (fun _ => d) (zeroVESForger P.toPairingGroupFamily) n) true := by
    simp only [vesUnforgeGame, zeroVESForger, ProbOracleComp.runWith_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine PMF.le_bind_apply_on_support _ fun k hkMem => ?_
    rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
      PMF.mem_support_map_iff] at hkMem
    obtain ⟨α, -, rfl⟩ := hkMem
    change ZMod (P.G₀.order d) at α
    refine PMF.le_bind_apply_on_support _ fun a haMem => ?_
    rw [eval_vesAdjKeyGenWord, PMF.mem_support_map_iff] at haMem
    obtain ⟨skA, -, rfl⟩ := haMem
    have h0 : vesVerifyWord P d (P.G₁.encode d (α • P.G₁.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encode d 0)
        (encodeVES P.toPairingGroupFamily d (⟨0, 0⟩ : VES (P.G₀.Carrier d))) = true := by
      rw [vesVerifyWord_iff_verifyVES]
      exact ⟨⟨0, 0⟩, rfl, by simp [Params.verifyVES, toParams]⟩
    simp only [encodeVES, List.contains_nil, Bool.not_false, Bool.and_true] at h0 ⊢
    simp only [oracle, Cslib.memoize, List.lookup_nil, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : P.G₀.Carrier d))
    simp only [h0, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply, PMF.pure_apply, hcard,
      ENNReal.coe_inv hne, ENNReal.coe_natCast, le_rfl]
  rw [Game.succProbability]
  exact ENNReal.coe_le_coe.mp (hge.trans (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).ge)

/-- **Nonvacuity of `VESUnforgeable`**: adaptive VES unforgeability fails for every fixed group
description `d`, because outputting `(m* = [], ves* = encodeVES ⟨0, 0⟩)` wins whenever `H([]) = 0`
(probability at least `1 / q`). -/
private theorem not_vesUnforgeable_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    ¬ VESUnforgeable P (fun _ => d) := by
  intro hunf
  have hneg := hunf (zeroVESForger P.toPairingGroupFamily)
    (zeroVESForger_isOraclePPT P.toPairingGroupFamily)
  exact not_negligible_of_eventually_ge
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    (Filter.Eventually.of_forall fun n => inv_order_le_vesUnforgeGame_zero P d n) hneg

private def zeroVESOpacityNoAdjAdversary (P : PairingGroupFamily) :
    VESOpacityNoAdjAdversary P :=
  fun _ d _ _ _ => pure ([], P.G₀.encode d 0)

private theorem zeroVESOpacityNoAdjAdversary_isOraclePPT (P : PairingGroupFamily) :
    (zeroVESOpacityNoAdjAdversary P).IsOraclePPT := by
  ppt [VESOpacityNoAdjAdversary.IsOraclePPT, zeroVESOpacityNoAdjAdversary, encVESPublicInput]

private theorem inv_order_le_vesOpacityNoAdjGame_zero (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) [∀ d', Fintype (P.G₀.Carrier d')] (n : ℕ) :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (vesOpacityNoAdjGame P (fun _ => PMF.pure d)
        (zeroVESOpacityNoAdjAdversary P.toPairingGroupFamily) n) := by
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    rw [← Nat.card_eq_fintype_card]; exact P.G₀.card_carrier d
  have hne : ((P.G₀.order d : ℝ≥0)) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
  have hge : (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      (vesOpacityNoAdjGame P (fun _ => PMF.pure d)
        (zeroVESOpacityNoAdjAdversary P.toPairingGroupFamily) n) true := by
    simp only [vesOpacityNoAdjGame, vesOpacityNoAdjExperiment, zeroVESOpacityNoAdjAdversary,
      DecodablePairingGroupFamily.blsNativeROMScheme, ProbOracleComp.runWith_pure,
      OracleComp.runWith_map, OracleComp.runWith_query, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
    refine PMF.le_bind_apply_on_support _ fun k hkMem => ?_
    rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
      PMF.mem_support_map_iff] at hkMem
    obtain ⟨α, -, rfl⟩ := hkMem
    change ZMod (P.G₀.order d) at α
    rw [PMF.bind_const]
    have h0 : P.isElem₀ (d, P.G₀.encode d 0) = true :=
      P.toDecodableG₀.isElem_encode d (0 : P.G₀.Carrier d)
    have hp0 : P.pairEncoded (d, P.G₀.encode d 0, P.G₁.encode d (α • P.G₁.generator d)) =
        P.pairEncoded (d, P.G₀.encode d 0, P.G₁.encode d (P.G₁.generator d)) := by
      simp [P.pairEncoded_encode]
    simp only [oracle, Cslib.memoize, List.lookup_nil, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : P.G₀.Carrier d))
    simp only [Prod.map_fst, h0, hp0, decide_true, Bool.and_true, PMF.uniformOfFintype_apply,
      PMF.pure_apply, ↓reduceIte, mul_one, hcard, ENNReal.coe_inv hne, ENNReal.coe_natCast, le_rfl]
  rw [Game.succProbability]
  exact ENNReal.coe_le_coe.mp (hge.trans (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).ge)

/-- **Nonvacuity of `VESOpaqueNoAdj`**: no-adjudication chosen-VES opacity fails for every
constant fixed-group setup law `fun _ => PMF.pure d`, because outputting `(m* = [], σ* = encode 0)`
wins whenever `H([]) = 0` (probability at least `1 / q`). -/
private theorem not_vesOpaqueNoAdj_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [∀ d', Fintype (P.G₀.Carrier d')] :
    ¬ VESOpaqueNoAdj P (fun _ => PMF.pure d) := by
  intro hopa
  have hneg := hopa (zeroVESOpacityNoAdjAdversary P.toPairingGroupFamily)
    (zeroVESOpacityNoAdjAdversary_isOraclePPT P.toPairingGroupFamily)
  exact not_negligible_of_eventually_ge
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    (Filter.Eventually.of_forall fun n => inv_order_le_vesOpacityNoAdjGame_zero P d n) hneg

end CslibFrontierTests.Crypto.VerifiablyEncryptedSigSecurity
