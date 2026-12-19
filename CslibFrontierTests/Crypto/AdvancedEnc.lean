/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.AdvancedEnc.FunctionalEncryption
public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE
public import CslibFrontier.Crypto.Computational.AdvancedEnc.BroadcastAndWitness

/-! # Tests for Functional Encryption, IPFE, KP/CP-ABE, Broadcast & Witness Encryption

Exercises every flagship theorem, concrete and asymptotic security reduction, negative attack
witness (including the 2-key CP-ABE collusion attack, direct constant-group IPFE refutation,
inadmissible-query boundary check, and witness-holder NO-instance guard attack), positive `< 1`
non-vacuity witness, and `#print axioms` check across the
`CslibFrontier.Crypto.Computational.AdvancedEnc` modules. -/

public section

namespace CslibFrontierTests.Crypto.AdvancedEnc

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.AdvancedEnc Turing.MultiTapeTM
open scoped NNReal

/-! ### Functional Encryption (`FEAdaptiveINDCPA`, `FESelectiveINDCPA`, `FESelectiveSimSecure`) -/

/-- Check `not_feAdaptiveINDCPA_cleartext` (negative attack on `FEAdaptiveINDCPA`). -/
theorem test_not_feAdaptiveINDCPA_cleartext :
    ¬ FEAdaptiveINDCPA (fun _ _ _ _ => true) encBool cleartextBoolWordFE
        boolConstNullFunctionality :=
  not_feAdaptiveINDCPA_cleartext

/-- Check positive non-vacuity (`= 0 < 1`) of `FEAdaptiveINDCPA`. -/
theorem test_feAdaptiveINDCPA_constWordFE :
    FEAdaptiveINDCPA (fun _ _ _ _ => true) encBool (constWordFE (Msg := Bool) (Out := Bool))
        boolConstNullFunctionality :=
  feAdaptiveINDCPA_constWordFE _ encBool boolConstNullFunctionality

/-- Check inadmissible key-query boundary of `feAdaptiveExperiment`. -/
example (bit : Bool) (n : ℕ) :
    inadmissibleQueryBoolAdversary.IsPPT encBool ∧
      ProbComp.eval (feAdaptiveExperiment (fun _ _ _ _ => true) cleartextBoolWordFE
        boolConstNullFunctionality inadmissibleQueryBoolAdversary bit n) = PMF.pure false :=
  ⟨isPPT_inadmissibleQueryBoolAdversary,
    eval_feAdaptiveExperiment_inadmissibleQuery_eq_pure_false bit n⟩

/-- Check `not_feSelectiveSimSecure_cleartext` (negative attack on `FESelectiveSimSecure`). -/
theorem test_not_feSelectiveSimSecure_cleartext :
    ¬ FESelectiveSimSecure encBool cleartextBoolWordFE boolConstNullFunctionality :=
  not_feSelectiveSimSecure_cleartext

/-- Check positive non-vacuity (`= 0 < 1`) of `FESelectiveSimSecure`. -/
theorem test_feSelectiveSimSecure_constWordFE :
    FESelectiveSimSecure encBool (constWordFE (Msg := Bool) (Out := Bool))
        boolConstNullFunctionality :=
  feSelectiveSimSecure_constWordFE encBool boolConstNullFunctionality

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

example (A : SelectiveFEAdversaryOf Bool) (n : ℕ) :
    Experiment.advantage
      (feSelectiveExperiment (fun _ _ _ _ => true) constWordFE boolConstNullFunctionality A false n)
      (feSelectiveExperiment (fun _ _ _ _ => true) constWordFE boolConstNullFunctionality A true n)
      = 0 :=
  constFE_selective_advantage_eq_zero _ _ A n

/-! ### DDH-based Inner-Product Functional Encryption (`IPFE`) -/

/-- Check exact IPFE correctness and asymptotic `DDH → IPFE s-IND-CPA`. -/
example {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IPFESelectiveINDCPA F setup ℓ :=
  DDH.ipfe_selectiveINDCPA hDDH hℓ

example (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ n : ℕ) :
    (ipfeFE F d ℓ n).Correct (ipfeFunctionality F d ℓ) :=
  ipfeFE_correct F d ℓ n

/-- Check concrete non-degenerate `q = 7, ℓ = 2` IPFE witness, `< 1` slack, PPT adversary
witnesses, leaky-IPFE attack, and direct constant-group `IPFESelectiveINDCPA` refutation. -/
example : Nat.Prime 7 ∧ ([1, 2] : List ℕ) ≠ [2, 0] ∧
    PrimeOrderGroupFamily.dotProductNat 7 [2, 1] [1, 2] =
      PrimeOrderGroupFamily.dotProductNat 7 [2, 1] [2, 0] ∧
    PrimeOrderGroupFamily.dotProductNat 7 [1, 0] [1, 2] ≠
      PrimeOrderGroupFamily.dotProductNat 7 [1, 0] [2, 0] :=
  ipfe_nondegenerate_q7_witness

example : (6 : ℝ≥0) / (2 : ℝ≥0) ^ 3 < 1 :=
  ipfeConcreteSlack_lt_one (by norm_num)

example (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ) :
    (leakyIPFEAdversary F d).IsPPT (encList encNat) ∧
      Game.advantage
        (leakyIPFESelectiveGame F (fun _ => PMF.pure d) (fun _ => 2)
          (leakyIPFEAdversary F d) false n)
        (leakyIPFESelectiveGame F (fun _ => PMF.pure d) (fun _ => 2)
          (leakyIPFEAdversary F d) true n) = 1 :=
  ⟨isPPT_leakyIPFEAdversary F d, leakyIPFE_selective_advantage_eq_one F d n⟩

example (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ) :
    (ipfeConstGroupAdversary F d).IsPPT (encList encNat) ∧
      Game.advantage
        (ipfeSelectiveGame F (fun _ => PMF.pure d) (fun _ => 1)
          (ipfeConstGroupAdversary F d) false n)
        (ipfeSelectiveGame F (fun _ => PMF.pure d) (fun _ => 1)
          (ipfeConstGroupAdversary F d) true n) = 1 ∧
      ¬ IPFESelectiveINDCPA F (fun _ => PMF.pure d) (fun _ => 1) :=
  ⟨isPPT_ipfeConstGroupAdversary F d, ipfeConstGroup_advantage_eq_one F d n,
    not_ipfeSelectiveINDCPA_const F d⟩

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

/-- Check KP-ABE/CP-ABE concrete and asymptotic PPT, negative attack, and non-vacuity witnesses. -/
example :
    Experiment.advantage
      (cleartextKPABE.indCpaExperiment AccessPolicy.eval cleartextKPABEAdversary false)
      (cleartextKPABE.indCpaExperiment AccessPolicy.eval cleartextKPABEAdversary true) = 1 :=
  cleartextKPABE_advantage_eq_one

example :
    CPABE.admissible AccessPolicy.eval [[false], [true]] conjPolicy = true ∧
      CPABE.admissible AccessPolicy.eval [[false, true]] conjPolicy = false :=
  cpabe_admissible_separation_witness

example :
    wordABECleartextAdversary.IsPPT encBool ∧
      ¬ KPABEINDCPA (fun _ p a => p == a) (fun _ _ _ _ _ => true) encBool cleartextWordKPABE ∧
      KPABEINDCPA (fun _ p a => p == a) (fun _ _ _ _ _ => true) encBool
        (constWordKPABE (Msg := Bool)) ∧
      ¬ CPABEINDCPA (fun _ p a => p == a) (fun _ _ _ _ _ => true) encBool cleartextWordCPABE ∧
      CPABEINDCPA (fun _ p a => p == a) (fun _ _ _ _ _ => true) encBool
        (constWordCPABE (Msg := Bool)) :=
  ⟨isPPT_wordABECleartextAdversary, not_kpabeINDCPA_cleartext, kpabeINDCPA_const _ _ encBool,
    not_cpabeINDCPA_cleartext, cpabeINDCPA_const _ _ encBool⟩

example (A : CPABE.Adversary Unit (AccessPolicy Bool) (List Bool) Unit Bool Unit Unit) :
    Experiment.advantage (constCPABE.indCpaExperiment AccessPolicy.eval A false)
      (constCPABE.indCpaExperiment AccessPolicy.eval A true) = 0 :=
  constCPABE_advantage_eq_zero AccessPolicy.eval A

example (A : KPABE.Adversary Unit (AccessPolicy Bool) (List Bool) Unit Bool Unit Unit) :
    Experiment.advantage (constKPABE.indCpaExperiment AccessPolicy.eval A false)
      (constKPABE.indCpaExperiment AccessPolicy.eval A true) = 0 :=
  constKPABE_advantage_eq_zero AccessPolicy.eval A

/-! ### Broadcast Encryption & Witness Encryption -/

/-- Check BGW punctured-range clamping (zeroes out exponents `> 2 * n`, including `n + q`). -/
example (α : ZMod 7) :
    bgwPuncturedPk₁ (1 : ZMod 7) α 2 9 (by omega) = 0 ∧
      bgwPuncturedPk₁ (1 : ZMod 7) α 2 0 (by omega) = 0 :=
  ⟨bgwPuncturedPk₁_eq_zero_of_gt (1 : ZMod 7) α 2 (by omega) (by omega),
    bgwPuncturedPk₁_zero (1 : ZMod 7) α 2 (by omega)⟩

/-- Check Broadcast Encryption concrete and asymptotic PPT, negative attack, and non-vacuity. -/
example :
    Experiment.advantage
      (cleartextBroadcastEnc.indCpaExperiment cleartextBroadcastAdversary false)
      (cleartextBroadcastEnc.indCpaExperiment cleartextBroadcastAdversary true) = 1 :=
  cleartextBroadcastEnc_advantage_eq_one

example :
    wordBroadcastCleartextAdversary.IsPPT encBool ∧
      ¬ BroadcastINDCPA (fun _ t u => t == u) (fun _ _ _ _ => true) encBool
          cleartextWordBroadcastEnc ∧
      BroadcastINDCPA (fun _ t u => t == u) (fun _ _ _ _ => true) encBool
          (constWordBroadcastEnc (Msg := Bool)) :=
  ⟨isPPT_wordBroadcastCleartextAdversary, not_broadcastINDCPA_cleartext,
    broadcastINDCPA_const _ _ encBool⟩

example (A : BroadcastEnc.Adversary Unit (Fin 3) Unit Bool Unit Unit) :
    Experiment.advantage (constBroadcastEnc.indCpaExperiment A false)
      (constBroadcastEnc.indCpaExperiment A true) = 0 :=
  constBroadcastEnc_advantage_eq_zero A

example :
    BroadcastEnc.admissible [(1 : Fin 3), 2] ({(0 : Fin 3)} : Finset (Fin 3)) = true ∧
      BroadcastEnc.admissible [(0 : Fin 3), 2] ({(0 : Fin 3)} : Finset (Fin 3)) = false :=
  broadcast_admissible_separation_witness

/-- Check Witness Encryption non-vacuity (`not_extractable_cleartextWE`) for `assumptions.md`. -/
theorem test_not_extractable_cleartextWE :
    ¬ WitnessEnc.Extractable EvenWitness encNat encNat encBool encBool
        (fun _ _ _ => true) (fun _ => cleartextWE) :=
  not_extractable_cleartextWE

/-- Check Witness Encryption NO-instance negative attack, universal YES-instance witness-holder
attack (`adv = 1`), and simultaneous correctness + soundness + strict-PPT extractability of
`classicalIdealWE EvenWitness`. -/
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
      WitnessEnc.Extractable EvenWitness encNat encNat encBool (encOption encBool)
        (fun _ _ _ => true) (fun _ => classicalIdealWE EvenWitness) :=
  ⟨classicalIdealWE_correct EvenWitness,
    classicalIdealWE_sound EvenWitness encNat encBool (fun _ _ _ => true),
    classicalIdealWE_evenWitness_extractable encBool (fun _ _ _ => true)⟩

/-! ### Axiom hygiene checks on flagship theorems -/

/-- info: 'Cslib.Crypto.AdvancedEnc.DDH.ipfe_selectiveINDCPA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.AdvancedEnc.DDH.ipfe_selectiveINDCPA

/-- info: 'Cslib.Crypto.AdvancedEnc.FESelectiveSimSecure.feSelectiveINDCPA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.AdvancedEnc.FESelectiveSimSecure.feSelectiveINDCPA

/-- info: 'Cslib.Crypto.AdvancedEnc.naiveSplitCPABE_collusionAttack_advantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.AdvancedEnc.naiveSplitCPABE_collusionAttack_advantage

/-- info: 'Cslib.Crypto.AdvancedEnc.bgwBroadcastEnc_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.AdvancedEnc.bgwBroadcastEnc_correct

/-- info: 'Cslib.Crypto.AdvancedEnc.WitnessEnc.Extractable.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.AdvancedEnc.WitnessEnc.Extractable.sound

end CslibFrontierTests.Crypto.AdvancedEnc
