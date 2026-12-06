/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.Pairing.BLS.Concrete
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Concrete test fixtures for BLS signatures

Finite instantiations exercising `CslibFrontier.Crypto.Computational.Pairing.BLS.Concrete` over
`testPairing` (`ZMod 7`): exact `(2 * q - 1) / q ^ 2 = 13 / 49` zero-signature guess probability
(with `callBounded_blsZeroSigForger`), honest same-message aggregate verification alongside the
`= 1` rogue-key attack, zero-key and collapsed-hash `= 1` forgery witnesses, and an explicit
`1`-signing-query banked Coron reduction transfer with non-trivial `mapRes`. All declarations are
kept `private` (`0` exported user declarations).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteBls

open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups Turing.MultiTapeTM
open scoped NNReal

private def testPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

private noncomputable abbrev testPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by
      simp [primeFields, PrimeOrderGroupFamily.self, smul_eq_mul])
    testPairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp [testPairEncoded, primeFields, PrimeOrderGroupFamily.self, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

private def d7 : PrimeDesc := ⟨7, by decide⟩

private instance : NeZero d7.val := ⟨by decide⟩

private noncomputable instance (d : testPairing.G₀.Desc) :
    Fintype (testPairing.G₀.Carrier d) :=
  testPairing.fintypeG₀ d

private theorem bls_d7_zeroSig_exact_and_refutes :
    Game.succProbability
        (eufCmaGame (testPairing.blsTypedROMScheme d7)
          (testPairing.blsZeroSigForger d7 [true])) = (13 : ℝ≥0) / 49 ∧
      ¬ Game.SuccWithin (testPairing.blsTypedEufCmaGame fun _ => PMF.pure d7)
        (fun _ (q : ℕ) F => q = 0 ∧ (F 0 d7).CallBounded 0 0)
        (fun _ _ => (12 : ℝ≥0) / 49) := by
  have hex : Game.succProbability
      (eufCmaGame (testPairing.blsTypedROMScheme d7)
        (testPairing.blsZeroSigForger d7 [true])) = (13 : ℝ≥0) / 49 := by
    rw [testPairing.succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq d7 [true]]
    norm_num [testPairing, d7, primeFields]
  refine ⟨hex, fun h => ?_⟩
  have hle := h 0 0 (fun _ d' => testPairing.blsZeroSigForger d' [true])
    ⟨rfl, testPairing.callBounded_blsZeroSigForger d7 [true]⟩
  simp only [blsTypedEufCmaGame, PMF.pure_bind] at hle
  rw [hex] at hle
  exact not_lt_of_ge hle (by norm_num)

private theorem bls_d7_zeroKey_eq_one_and_refutes :
    Game.succProbability
        (testPairing.blsZeroKeyEufCmaGame d7 (testPairing.blsZeroSigForger d7 [false])) = 1 ∧
      ¬ Game.SuccWithin (fun A _ => testPairing.blsZeroKeyEufCmaGame d7 A)
        (fun _ (_ : Unit) A => A = testPairing.blsZeroSigForger d7 [false])
        (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  refine ⟨testPairing.succProbability_blsZeroKeyEufCmaGame_eq_one d7 [false], fun h => ?_⟩
  have hle := h 0 () (testPairing.blsZeroSigForger d7 [false]) rfl
  rw [testPairing.succProbability_blsZeroKeyEufCmaGame_eq_one d7 [false]] at hle
  exact not_lt_of_ge hle (by norm_num)

private theorem bls_d7_rogueKey_honest_and_attack :
    testPairing.blsNaiveAggregateVerify d7
        ([(2 : ZMod d7.val), (5 : ZMod d7.val)].map (· • testPairing.G₁.generator d7))
        (4 : ZMod d7.val)
        ([(2 : ZMod d7.val), (5 : ZMod d7.val)].map (· • (4 : ZMod d7.val))).sum = true ∧
      Game.succProbability
        (testPairing.blsRogueKeyGame d7
          (testPairing.blsRogueKeyAttack d7 [true, false] (3 : ZMod d7.val))) = 1 ∧
      ¬ Game.SuccWithin (fun A _ => testPairing.blsRogueKeyGame d7 A)
        (fun _ (_ : Unit) A => A = testPairing.blsRogueKeyAttack d7 [true, false] (3 : ZMod d7.val))
        (fun _ _ => (3 : ℝ≥0) / 4) := by
  refine ⟨testPairing.blsNaiveAggregateVerify_honest_eq_true d7 [2, 5] (4 : ZMod d7.val),
    testPairing.succProbability_blsRogueKeyGame_eq_one d7 [true, false] (3 : ZMod d7.val),
    fun h => ?_⟩
  have hle := h 0 () (testPairing.blsRogueKeyAttack d7 [true, false] (3 : ZMod d7.val)) rfl
  rw [testPairing.succProbability_blsRogueKeyGame_eq_one d7 [true, false] (3 : ZMod d7.val)] at hle
  exact not_lt_of_ge hle (by norm_num)

private theorem bls_d7_collapsedHash_eq_one_and_refutes :
    let H : List Bool → testPairing.G₀.Carrier d7 := fun _ => (2 : ZMod d7.val)
    Game.succProbability (eufCmaGame (testPairing.blsFixedHashScheme d7 H)
        (testPairing.blsCollapsedHashForger d7 [false] [true])) = 1 ∧
      ¬ Game.SuccWithin (fun A _ => eufCmaGame (testPairing.blsFixedHashScheme d7 H) A)
        (fun _ (_ : Unit) A => A = testPairing.blsCollapsedHashForger d7 [false] [true])
        (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  intro H
  have hne : ([false] : List Bool) ≠ [true] := by decide
  refine ⟨testPairing.succProbability_blsFixedHashScheme_collapsed_eq_one d7 H hne rfl,
    fun h => ?_⟩
  have hle := h 0 () (testPairing.blsCollapsedHashForger d7 [false] [true]) rfl
  rw [testPairing.succProbability_blsFixedHashScheme_collapsed_eq_one d7 H hne rfl] at hle
  exact not_lt_of_ge hle (by norm_num)

/-- Concrete `1`-signing-query, `1`-hash-query typed BLS forger exercising `Qs > 0` in
`toBankedCoCDHAdversary`. -/
private noncomputable def blsOneSignOneHashForger : BLSTypedProbForger testPairing where
  Coins _ _ := Unit
  coins _ _ := pure ()
  forge _ _ _ _ := do
    let _ ← OracleComp.query
      (spec := ForgerSpec (List Bool) (List Bool) (testPairing.G₀.Carrier _)
        (testPairing.G₀.Carrier _))
      (Sum.inl [false])
    let h ← OracleComp.query
      (spec := ForgerSpec (List Bool) (List Bool) (testPairing.G₀.Carrier _)
        (testPairing.G₀.Carrier _))
      (Sum.inr [true])
    return ([true], h)
  Qs _ := 1
  Qro _ := 1

private theorem callBounded_blsOneSignOneHashForger (d : testPairing.G₀.Desc) :
    (blsOneSignOneHashForger.toForger 0 d).CallBounded 1 1 := by
  intro _ _
  refine ⟨?_, ?_⟩
  · change OracleComp.IsCostBounded signingCost
      (PFunctor.FreeM.liftBind (Sum.inl [false]) fun _ =>
        PFunctor.FreeM.liftBind (Sum.inr [true]) fun h => pure ([true], h)) 1
    exact OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [signingCost], fun _ =>
        OracleComp.IsCostBounded.liftBind_iff.mpr
          ⟨by simp [signingCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩⟩
  · change OracleComp.IsCostBounded hashCost
      (PFunctor.FreeM.liftBind (Sum.inl [false]) fun _ =>
        PFunctor.FreeM.liftBind (Sum.inr [true]) fun h => pure ([true], h)) 1
    exact OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [hashCost], fun _ =>
        OracleComp.IsCostBounded.liftBind_iff.mpr
          ⟨by simp [hashCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

/-- Exercises the general-`Qs` banked Coron transfer step (`Qs = 1`, `Qro = 1`) with non-trivial
resource mapping `mapRes := fun _ q => q + 2` over the small `ZMod 7` fixture (`hCoCDH` is assumed
only on the singleton `WithinAdv` for wiring; general `CoCDH` fails on constant `ZMod 7`). -/
private theorem bls_d7_banked_concrete_transfer
    (hCoCDH : Game.SuccWithin (testPairing.G₀.coCdhGame testPairing.G₁ fun _ => PMF.pure d7)
      (fun _ (q : ℕ) A => q = 3 ∧ A = blsOneSignOneHashForger.toBankedCoCDHAdversary)
      (fun _ _ => (1 : ℝ≥0) / 10)) :
    Game.SuccWithin
        (fun F n => testPairing.blsTypedEufCmaGame (fun _ => PMF.pure d7)
          (fun m d => F.toForger m d) n)
        (fun n (q : ℕ) F => n = 0 ∧ q = 1 ∧ F = blsOneSignOneHashForger)
        (fun _ q => ((68 : ℝ≥0) / 25) * ((q : ℝ≥0) + 1) * ((1 : ℝ≥0) / 10)) ∧
      Game.SuccWithin
        (fun F n => testPairing.blsTypedSufCmaGame (fun _ => PMF.pure d7)
          (fun m d => F.toForger m d) n)
        (fun n (q : ℕ) F => n = 0 ∧ q = 1 ∧ F = blsOneSignOneHashForger)
        (fun _ q => ((68 : ℝ≥0) / 25) * ((q : ℝ≥0) + 1) * ((1 : ℝ≥0) / 10)) := by
  have hred : ∀ n q (F : BLSTypedProbForger testPairing),
      n = 0 ∧ q = 1 ∧ F = blsOneSignOneHashForger →
      F.Qs n ≤ q ∧
        (∀ d ∈ (PMF.pure d7).support, (F.toForger n d).CallBounded (F.Qs n) (F.Qro n)) ∧
        (q + 2 = 3 ∧
          F.toBankedCoCDHAdversary = blsOneSignOneHashForger.toBankedCoCDHAdversary) := by
    rintro n q F ⟨rfl, rfl, rfl⟩
    refine ⟨le_rfl, fun d hd => ?_, rfl, rfl⟩
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact callBounded_blsOneSignOneHashForger d7
  exact ⟨testPairing.blsTypedEufCma_succWithin_of_coCdh_reduction_within (fun _ q => q + 2)
      hCoCDH hred,
    testPairing.blsTypedSufCma_succWithin_of_coCdh_reduction_within (fun _ q => q + 2)
      hCoCDH hred⟩

end CslibFrontierTests.Crypto.ConcreteBls
