/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.AdvancedEnc.FunctionalEncryption
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE
public import CslibFrontier.Crypto.Computational.AdvancedEnc.BroadcastAndWitness

/-! # Tests for Functional Encryption, IPFE, KP/CP-ABE, Broadcast & Witness Encryption

Exercises every flagship theorem, concrete and asymptotic security reduction, negative attack
witness (including the 2-key CP-ABE collusion attack and witness-holder NO-instance guard attack),
and non-vacuity witness across the `CslibFrontier.Crypto.Computational.AdvancedEnc` modules. -/

public section

namespace CslibFrontierTests.Crypto.AdvancedEnc

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.AdvancedEnc Turing.MultiTapeTM
open scoped NNReal

/-! ### Functional Encryption & DDH-based IPFE -/

/-- Check `not_feAdaptiveINDCPA_cleartext` (non-vacuity of `FEAdaptiveINDCPA`). -/
theorem test_not_feAdaptiveINDCPA_cleartext :
    ¬ FEAdaptiveINDCPA (fun _ _ _ _ => true) encBool cleartextBoolWordFE
        boolConstNullFunctionality :=
  not_feAdaptiveINDCPA_cleartext

/-- Check `not_feSelectiveSimSecure_cleartext` (non-vacuity of `FESelectiveSimSecure`). -/
theorem test_not_feSelectiveSimSecure_cleartext :
    ¬ FESelectiveSimSecure encBool cleartextBoolWordFE boolConstNullFunctionality :=
  not_feSelectiveSimSecure_cleartext

/-- Check concrete `SIM → IND-CPA` advantage bound and asymptotic implication. -/
example {Msg Out : Type} [DecidableEq Out] {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {E : WordFE Msg Out}
    {F : WordFunctionality Msg Out}
    (hsim : FESelectiveSimSecure encMsg E F)
    (hvalid : ComputableInPolyTime
      (fun x : FEValidInput Msg => valid x.secParam x.mpk x.pair.msg₀ x.pair.msg₁)
      (encFEValidInput Msg encMsg) encBool)
    (hnull : ComputableInPolyTime (fun n => (F n).null) encUnary encBits)
    (hevalEq : ComputableInPolyTime
      (fun x : FEAgreementInput Msg =>
        decide ((F x.secParam).eval x.fnWord x.pair.msg₀ =
          (F x.secParam).eval x.fnWord x.pair.msg₁))
      (encFEAgreementInput Msg encMsg) encBool) :
    FESelectiveINDCPA valid encMsg E F :=
  hsim.feSelectiveINDCPA hvalid hnull hevalEq

/-- Check exact IPFE correctness and asymptotic `DDH → IPFE s-IND-CPA`. -/
example {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IPFESelectiveINDCPA F setup ℓ :=
  DDH.ipfe_selectiveINDCPA hDDH hℓ

example (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ n : ℕ) :
    (ipfeFE F d ℓ n).Correct (ipfeFunctionality F d ℓ) :=
  ipfeFE_correct F d ℓ n

/-- Check concrete non-degenerate `q = 7, ℓ = 2` IPFE witness, `< 1` slack, and negative attack. -/
example : Nat.Prime 7 ∧ ([1, 2] : List ℕ) ≠ [2, 0] ∧
    PrimeOrderGroupFamily.dotProductNat 7 [2, 1] [1, 2] =
      PrimeOrderGroupFamily.dotProductNat 7 [2, 1] [2, 0] ∧
    PrimeOrderGroupFamily.dotProductNat 7 [1, 0] [1, 2] ≠
      PrimeOrderGroupFamily.dotProductNat 7 [1, 0] [2, 0] :=
  ipfe_nondegenerate_q7_witness

example : (6 : ℝ≥0) / (2 : ℝ≥0) ^ 3 < 1 :=
  ipfeConcreteSlack_lt_one (by norm_num)

example (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ) :
    Game.advantage
      (leakyIPFESelectiveGame F (fun _ => PMF.pure d) (fun _ => 2)
        (leakyIPFEAdversary F d) false n)
      (leakyIPFESelectiveGame F (fun _ => PMF.pure d) (fun _ => 2)
        (leakyIPFEAdversary F d) true n) = 1 :=
  leakyIPFE_selective_advantage_eq_one F d n

example (A : SelectiveFEAdversaryOf Bool) (n : ℕ) :
    Experiment.advantage
      (feSelectiveExperiment (fun _ _ _ _ => true) constWordFE boolConstNullFunctionality A false n)
      (feSelectiveExperiment (fun _ _ _ _ => true) constWordFE boolConstNullFunctionality A true n)
      = 0 :=
  constFE_selective_advantage_eq_zero _ _ A n

/-! ### KP-ABE, CP-ABE & 2-Key Collusion Attack -/

/-- Concrete `ZMod 7` instance of the honest-correct CP-ABE 2-key collusion attack (`adv = 1`). -/
theorem test_naiveSplitCPABE_zmod7_collusion :
    (naiveSplitCPABE (G := ZMod 7) 7 (1 : ZMod 7)).Correct AccessPolicy.eval ∧
      CPABE.admissible AccessPolicy.eval [[false], [true]] conjPolicy = true ∧
      Experiment.advantage
        ((naiveSplitCPABE (G := ZMod 7) 7 (1 : ZMod 7)).indCpaExperiment AccessPolicy.eval
          (naiveSplitCPABECollusionAdversary 7 (1 : ZMod 7)) false)
        ((naiveSplitCPABE (G := ZMod 7) 7 (1 : ZMod 7)).indCpaExperiment AccessPolicy.eval
          (naiveSplitCPABECollusionAdversary 7 (1 : ZMod 7)) true) = 1 :=
  ⟨naiveSplitCPABE_correct 7 (1 : ZMod 7),
    naiveSplitCPABE_collusionAdversary_admissible,
    naiveSplitCPABE_collusionAttack_advantage 7 (1 : ZMod 7) (by decide)⟩

/-- Check KP-ABE negative attack, ABE admissibility separation, and non-vacuity (`adv = 0`). -/
example :
    Experiment.advantage
      (cleartextKPABE.indCpaExperiment AccessPolicy.eval cleartextKPABEAdversary false)
      (cleartextKPABE.indCpaExperiment AccessPolicy.eval cleartextKPABEAdversary true) = 1 :=
  cleartextKPABE_advantage_eq_one

example :
    CPABE.admissible AccessPolicy.eval [[false], [true]] conjPolicy = true ∧
      CPABE.admissible AccessPolicy.eval [[false, true]] conjPolicy = false :=
  cpabe_admissible_separation_witness

example (A : CPABE.Adversary Unit (AccessPolicy Bool) (List Bool) Unit Bool Unit Unit) :
    Experiment.advantage (constCPABE.indCpaExperiment AccessPolicy.eval A false)
      (constCPABE.indCpaExperiment AccessPolicy.eval A true) = 0 :=
  constCPABE_advantage_eq_zero AccessPolicy.eval A

example (A : KPABE.Adversary Unit (AccessPolicy Bool) (List Bool) Unit Bool Unit Unit) :
    Experiment.advantage (constKPABE.indCpaExperiment AccessPolicy.eval A false)
      (constKPABE.indCpaExperiment AccessPolicy.eval A true) = 0 :=
  constKPABE_advantage_eq_zero AccessPolicy.eval A

/-! ### Broadcast Encryption & Witness Encryption -/

/-- Check Broadcast Encryption BGW bridge, negative attack (`adv = 1`), and non-vacuity (`0`). -/
example :
    Experiment.advantage
      (cleartextBroadcastEnc.indCpaExperiment cleartextBroadcastAdversary false)
      (cleartextBroadcastEnc.indCpaExperiment cleartextBroadcastAdversary true) = 1 :=
  cleartextBroadcastEnc_advantage_eq_one

example (A : BroadcastEnc.Adversary Unit (Fin 3) Unit Bool Unit Unit) :
    Experiment.advantage (constBroadcastEnc.indCpaExperiment A false)
      (constBroadcastEnc.indCpaExperiment A true) = 0 :=
  constBroadcastEnc_advantage_eq_zero A

example :
    BroadcastEnc.admissible [(1 : Fin 3), 2] ({(0 : Fin 3)} : Finset (Fin 3)) = true ∧
      BroadcastEnc.admissible [(0 : Fin 3), 2] ({(0 : Fin 3)} : Finset (Fin 3)) = false :=
  broadcast_admissible_separation_witness

/-- Check Witness Encryption non-vacuity (`not_extractable_cleartextWE` and `not_sound_cleartextWE`)
for `assumptions.md`. -/
theorem test_not_extractable_cleartextWE :
    ¬ WitnessEnc.Extractable EvenWitness encNat encBool encBool
        (fun _ _ _ => true) (fun _ => cleartextWE) :=
  not_extractable_cleartextWE

/-- Check Witness Encryption NO-instance negative attack, universal YES-instance witness-holder
attack (`adv = 1`), and simultaneous correctness + soundness + extractability of
`classicalIdealWE`. -/
example :
    Experiment.advantage
      (weSoundnessExperiment (cleartextWE (X := ℕ) (W := ℕ) (M := Bool))
        (fun _ _ => true) 3 cleartextWEAdversary false)
      (weSoundnessExperiment (cleartextWE (X := ℕ) (W := ℕ) (M := Bool))
        (fun _ _ => true) 3 cleartextWEAdversary true) = 1 :=
  cleartextWE_soundness_advantage_eq_one

example :
    Experiment.advantage
      (weSoundnessExperiment (classicalIdealWE (M := Bool) EvenWitness) (fun _ _ => true) 4
        (witnessHolderAdversary (classicalIdealWE (M := Bool) EvenWitness) 2 false true) false)
      (weSoundnessExperiment (classicalIdealWE (M := Bool) EvenWitness) (fun _ _ => true) 4
        (witnessHolderAdversary (classicalIdealWE (M := Bool) EvenWitness) 2 false true) true) =
      1 :=
  witnessHolder_advantage_eq_one (classicalIdealWE_correct EvenWitness) (x := 4) (w := 2) rfl rfl
    (by decide)

example :
    (classicalIdealWE (M := Bool) EvenWitness).Correct EvenWitness ∧
      WitnessEnc.Sound EvenWitness encNat encBool (encOption encBool) (fun _ _ _ => true)
        (fun _ => classicalIdealWE EvenWitness) ∧
      WitnessEnc.Extractable EvenWitness encNat encBool (encOption encBool) (fun _ _ _ => true)
        (fun _ => classicalIdealWE EvenWitness) :=
  ⟨classicalIdealWE_correct EvenWitness,
    classicalIdealWE_sound EvenWitness encNat encBool (fun _ _ _ => true),
    classicalIdealWE_extractable EvenWitness encNat encBool (fun _ _ _ => true)⟩

end CslibFrontierTests.Crypto.AdvancedEnc
