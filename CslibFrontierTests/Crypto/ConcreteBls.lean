/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
public import CslibFrontier.Crypto.Computational.Pairing.BLS.Concrete
public import CslibFrontierTests.Crypto.PrimeFieldGroups
public import Mathlib.Algebra.Field.ZMod

/-!
# Concrete test fixtures for BLS signatures

Non-trivial finite instantiations (with zero `False` or refutable premises) exercising
`CslibFrontier.Crypto.Computational.Pairing.BLS.Concrete` over `testPairing` (`ZMod 7`) and
parametric `DecodablePairingGroupFamily` concrete reductions.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteBls

open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups Turing.MultiTapeTM
open scoped ENNReal NNReal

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

private theorem bls_d7_zeroSig_refutes_one_eighth :
    (7 : ℝ≥0)⁻¹ ≤ Game.succProbability
        (eufCmaGame (testPairing.blsTypedROMScheme d7)
          (testPairing.blsZeroSigForger d7 [true])) ∧
      ¬ Game.SuccWithin (testPairing.blsTypedEufCmaGame fun _ => PMF.pure d7)
        (fun _ (q : ℕ) F => q = 0 ∧ ∀ m, F m d7 = testPairing.blsZeroSigForger d7 [true])
        (fun _ _ => (8 : ℝ≥0)⁻¹) := by
  refine ⟨?_, ?_⟩
  · simpa only [testPairing, d7, PairingGroupFamily.ofSmulGenerator, Nat.cast_ofNat] using
      testPairing.succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_ge d7 [true]
  · exact testPairing.not_blsTypedEufCma_succWithin_of_lt_inv_order [true] 0 0
      ⟨rfl, fun _ => rfl⟩ (by norm_num [d7, testPairing, primeFields])

private theorem bls_d7_zeroKey_eq_one_and_refutes :
    Game.succProbability
        (testPairing.blsZeroKeyEufCmaGame d7 (testPairing.blsZeroSigForger d7 [false])) = 1 ∧
      ¬ Game.SuccWithin (fun A _ => testPairing.blsZeroKeyEufCmaGame d7 A)
        (fun _ (_ : Unit) A => A = testPairing.blsZeroSigForger d7 [false])
        (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  ⟨testPairing.succProbability_blsZeroKeyEufCmaGame_eq_one d7 [false],
   testPairing.not_blsZeroKeyEufCma_succWithin [false] 0 () rfl (by norm_num)⟩

private theorem bls_d7_rogueKey_eq_one_and_refutes :
    Game.succProbability
        (testPairing.blsRogueKeyGame d7
          (testPairing.blsRogueKeyAttack d7 [true, false] (3 : ZMod d7.val))) = 1 ∧
      ¬ Game.SuccWithin (fun A _ => testPairing.blsRogueKeyGame d7 A)
        (fun _ (_ : Unit) A => A = testPairing.blsRogueKeyAttack d7 [true, false] (3 : ZMod d7.val))
        (fun _ _ => (3 : ℝ≥0) / 4) :=
  ⟨testPairing.succProbability_blsRogueKeyGame_eq_one d7 [true, false] (3 : ZMod d7.val),
   testPairing.not_blsRogueKey_succWithin [true, false] (3 : ZMod d7.val) 0 () rfl
     (by norm_num)⟩

private theorem bls_d7_collapsedHash_eq_one_and_refutes :
    let H : List Bool → testPairing.G₀.Carrier d7 := fun _ => (2 : ZMod d7.val)
    Game.succProbability (eufCmaGame (testPairing.blsFixedHashScheme d7 H)
        (testPairing.blsCollapsedHashForger d7 [false] [true])) = 1 ∧
      ¬ Game.SuccWithin (fun A _ => eufCmaGame (testPairing.blsFixedHashScheme d7 H) A)
        (fun _ (_ : Unit) A => A = testPairing.blsCollapsedHashForger d7 [false] [true])
        (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  intro H
  have hne : ([false] : List Bool) ≠ [true] := by decide
  exact ⟨testPairing.succProbability_blsFixedHashScheme_collapsed_eq_one d7 H hne rfl,
    testPairing.not_blsFixedHashScheme_collapsed_succWithin H hne rfl 0 () rfl (by norm_num)⟩

private noncomputable def blsSingleHashForger : BLSTypedProbForger testPairing where
  Coins _ _ := Unit
  coins _ _ := pure ()
  forge _ _ _ _ := do
    let h ← OracleComp.query
      (spec := ForgerSpec (List Bool) (List Bool) (testPairing.G₀.Carrier _)
        (testPairing.G₀.Carrier _))
      (Sum.inr [true])
    return ([true], h)
  Qs _ := 0
  Qro _ := 1

private theorem callBounded_blsSingleHashForger (d : testPairing.G₀.Desc) :
    (blsSingleHashForger.toForger 0 d).CallBounded 0 1 := by
  intro _ _
  refine ⟨?_, ?_⟩
  · change OracleComp.IsCostBounded signingCost
      (PFunctor.FreeM.liftBind (Sum.inr [true]) fun h => pure ([true], h)) 0
    exact OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [signingCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩
  · change OracleComp.IsCostBounded hashCost
      (PFunctor.FreeM.liftBind (Sum.inr [true]) fun h => pure ([true], h)) 1
    exact OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [hashCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem bls_d7_zeroSign_concrete_transfer
    {ε : ℕ → ℕ → ℝ≥0}
    (hCoCDH : Game.SuccWithin (testPairing.G₀.coCdhGame testPairing.G₁ fun _ => PMF.pure d7)
      (fun _ (q : ℕ) A => q = 1 ∧ A = blsSingleHashForger.toZeroSignCoCDHAdversary) ε) :
    Game.SuccWithin
        (fun F n => testPairing.blsTypedEufCmaGame (fun _ => PMF.pure d7)
          (fun m d => F.toForger m d) n)
        (fun n (q : ℕ) F => n = 0 ∧ q = 1 ∧ F = blsSingleHashForger)
        (fun n q => ((q : ℝ≥0) + 1) * ε n q) ∧
      Game.SuccWithin
        (fun F n => testPairing.blsTypedSufCmaGame (fun _ => PMF.pure d7)
          (fun m d => F.toForger m d) n)
        (fun n (q : ℕ) F => n = 0 ∧ q = 1 ∧ F = blsSingleHashForger)
        (fun n q => ((q : ℝ≥0) + 1) * ε n q) := by
  have hzero : ∀ n q (F : BLSTypedProbForger testPairing),
      n = 0 ∧ q = 1 ∧ F = blsSingleHashForger →
      F.Qro n ≤ q ∧
        (∀ d ∈ (PMF.pure d7).support, (F.toForger n d).CallBounded 0 (F.Qro n)) ∧
        (q = 1 ∧ F.toZeroSignCoCDHAdversary = blsSingleHashForger.toZeroSignCoCDHAdversary) := by
    rintro n q F ⟨rfl, rfl, rfl⟩
    refine ⟨le_rfl, fun d hd => ?_, rfl, rfl⟩
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact callBounded_blsSingleHashForger d7
  exact ⟨testPairing.blsTypedEufCma_zeroSign_succWithin_of_coCdh hCoCDH hzero,
    testPairing.blsTypedSufCma_zeroSign_succWithin_of_coCdh hCoCDH hzero⟩

/-- Parametric native-to-typed concrete EUF-CMA/SUF-CMA transfer for any
`DecodablePairingGroupFamily`, exercising the exact `+ 1 / 2 ^ n` key-decoding loss alongside
zero-signing Co-CDH reduction. -/
theorem blsNative_zeroSign_concrete_transfer
    {P : DecodablePairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    [∀ d, Fintype (P.G₀.Carrier d)] {Resource : Type*}
    {WithinAdv : ℕ → Resource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {WithinForger : ℕ → Resource → DecodablePairingGroupFamily.BLSNativeProbForger P → Prop}
    {ε : ℕ → Resource → ℝ≥0} {maxQro : ℕ → Resource → ℕ}
    (hcoCdh : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) WithinAdv ε)
    (hzero : ∀ n r F, WithinForger n r F →
      F.Qro n ≤ maxQro n r ∧
        (∀ d ∈ (setup n).support, (F.toForger n d).CallBounded 0 (F.Qro n)) ∧
        WithinAdv n r F.toTyped.toZeroSignCoCDHAdversary) :
    Game.SuccWithin (fun F n => P.blsNativeEufCmaGame setup (fun m d => F.toForger m d) n)
        WithinForger (fun n r => ((maxQro n r : ℝ≥0) + 1) * ε n r + 1 / 2 ^ n) ∧
      Game.SuccWithin (fun F n => P.blsNativeSufCmaGame setup (fun m d => F.toForger m d) n)
        WithinForger (fun n r => ((maxQro n r : ℝ≥0) + 1) * ε n r + 1 / 2 ^ n) :=
  ⟨DecodablePairingGroupFamily.blsNativeEufCma_zeroSign_succWithin_of_coCdh hcoCdh hzero,
   DecodablePairingGroupFamily.blsNativeSufCma_zeroSign_succWithin_of_coCdh hcoCdh hzero⟩

end CslibFrontierTests.Crypto.ConcreteBls
