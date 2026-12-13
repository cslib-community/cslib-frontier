/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.HQC.INDCPA
import CslibFrontier.Crypto.Computational.HQC.Concrete

/-! Checked key-dependent-message clients for the ideal-core HQC-PKE IND-CPA algebraic step. -/

public section

namespace CslibFrontierTests.HQCINDCPA

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.HQC Cslib.Probability

/-- A positive toy instance with proper truncation and the source equality `ωᵣ = ωₑ`. -/
abbrev toyParams : PKEParams where
  n := 2
  k := 1
  ell := 1
  omega := 1
  omegaR := 1
  omegaE := 1
  delta := 1
  ell_le_n := by decide
  omega_le_n := by decide
  omegaR_le_n := by decide
  omegaE_le_n := by decide

local instance : NeZero toyParams.n := ⟨by decide⟩
local instance : NeZero toyParams.codeLen := ⟨by decide⟩

/-- At this toy length the message and retained codeword are both one bit. -/
def encode (message : PKEMessage toyParams) : Codeword toyParams := message

/-- A genuine two-stage client whose two challenge messages and saved state depend on the public
key. The second stage combines that state with the retained ciphertext bit. -/
noncomputable def keyDependentAdversary :
    TwoStage (PKEPublicKey toyParams) (MessagePair (PKEMessage toyParams))
      (PKECiphertext toyParams) Bool Bool where
  choose pk := pure
    (⟨(fun _ => parity toyParams.n pk.h), (fun _ => parity toyParams.n pk.s)⟩,
      parity toyParams.n pk.h)
  guess state ciphertext := pure (state ^^ ciphertext.v 0)

example : ProbComp.eval (indCpaGame toyParams encode keyDependentAdversary) =
    twoRealGame toyParams encode keyDependentAdversary :=
  eval_indCpaGame_eq_twoRealGame toyParams encode keyDependentAdversary

example : twoUniformGame toyParams encode keyDependentAdversary =
    threeRealGame toyParams encode keyDependentAdversary :=
  twoUniformGame_eq_threeRealGame toyParams encode keyDependentAdversary rfl

example : threeUniformGame toyParams encode keyDependentAdversary =
    PMF.uniformOfFintype Bool :=
  threeUniformGame_eq_uniform toyParams encode keyDependentAdversary

example : indCpaAdvantage toyParams encode keyDependentAdversary ≤
    twoDQCSDAdvantage toyParams encode keyDependentAdversary +
      threeDQCSDAdvantage toyParams encode keyDependentAdversary :=
  indCpaAdvantage_idealCore_le toyParams encode keyDependentAdversary rfl

section ConcreteChecks

open Quantum Turing.MultiTapeTM

private def toyConcreteParams : HQCConcreteParams where
  toPKE _ := toyParams
  n_pos _ := by decide
  omega_pos _ := by decide
  omegaR_pos _ := by decide
  omegaE_eq_omegaR _ := rfl
  ell_pos _ := by decide
  ell_lt_n _ := by decide

private theorem test_nativeQuantum_mixedTwo
    (ε₂ : Bool → ℕ → OracleCircuit.Resources → NNReal)
    (h₂ : ∀ b, NativeQuantumTwoDQCSDPWithin toyConcreteParams.toTwoParams (fun _ => b) (ε₂ b)) :
    NativeQuantum.IndistinguishableWithin (mixedTwoRealEnsemble toyConcreteParams)
      (mixedTwoUniformEnsemble toyConcreteParams) (twoWordLength toyConcreteParams.toTwoParams)
      (fun κ r => (ε₂ false κ r + ε₂ true κ r) / 2) :=
  nativeQuantum_mixedTwo_indistinguishableWithin toyConcreteParams h₂

private theorem test_nativeQuantum_mixedThree
    (ε₃ : Bool → ℕ → OracleCircuit.Resources → NNReal)
    (h₃ : ∀ b, NativeQuantumThreeDQCSDPTWithin toyConcreteParams.toThreeParams (fun _ => b)
      (fun j => syndromeParity (toyConcreteParams.toPKE j).omega b) (ε₃ b)) :
    NativeQuantum.IndistinguishableWithin (mixedThreeRealEnsemble toyConcreteParams)
      (mixedThreeUniformEnsemble toyConcreteParams)
      (threeWordLength toyConcreteParams.toThreeParams)
      (fun κ r => (ε₃ false κ r + ε₃ true κ r) / 2) :=
  nativeQuantum_mixedThree_indistinguishableWithin toyConcreteParams h₃

private theorem test_cpaAdvantage_factor_two (decode : Codeword toyParams → PKEMessage toyParams) :
    (toExplicitCoinPKE toyParams encode decode).cpaAdvantage keyDependentAdversary =
      2 * indCpaAdvantage toyParams encode keyDependentAdversary :=
  cpaAdvantage_toExplicitCoinPKE_eq_two_mul_indCpaAdvantage toyParams encode decode
    keyDependentAdversary

private theorem test_branch_reduction {Res₂ Res₃ : Type}
    (decode : Codeword toyParams → PKEMessage toyParams)
    {Within₂ : ℕ → Res₂ → (∀ κ, SyndromeSample (toyConcreteParams.toPKE κ).n → Game) → Prop}
    {Within₃ : ℕ → Res₃ → (∀ κ, TruncatedSyndromeSample
      (toyConcreteParams.toPKE κ).n (toyConcreteParams.toPKE κ).codeLen → Game) → Prop}
    {ε₂ : Bool → ℕ → Res₂ → NNReal} {ε₃ : Bool → ℕ → Res₃ → NNReal}
    (h₂ : ∀ b, Game.IndistinguishableWithin (twoBranchRealGame toyConcreteParams b)
      (twoBranchUniformGame toyConcreteParams b) Within₂ (ε₂ b))
    (h₃ : ∀ b, Game.IndistinguishableWithin (threeBranchRealGame toyConcreteParams b)
      (threeBranchUniformGame toyConcreteParams b) Within₃ (ε₃ b)) :
    Game.IndistinguishableWithin
      (hqcLrGame toyConcreteParams (fun _ => encode) (fun _ => decode) false)
      (hqcLrGame toyConcreteParams (fun _ => encode) (fun _ => decode) true)
      (WithinHqcReductionResources (fun _ => encode) Within₂ Within₃)
      (fun κ r => ε₂ false κ r.r₂ + ε₂ true κ r.r₂ + (ε₃ false κ r.r₃ + ε₃ true κ r.r₃)) :=
  indCpa_indistinguishableWithin_of_branch_reduction_le toyConcreteParams
    (fun _ => encode) (fun _ => decode) h₂ h₃

private abbrev zeroNoiseParams : PKEParams where
  n := 2
  k := 1
  ell := 1
  omega := 0
  omegaR := 0
  omegaE := 0
  delta := 0
  ell_le_n := by decide
  omega_le_n := by decide
  omegaR_le_n := by decide
  omegaE_le_n := by decide

private theorem zeroNoise_decoderCorrects :
    DecoderCorrects zeroNoiseParams (id : PKEMessage zeroNoiseParams → Codeword zeroNoiseParams)
      id := by
  intro m e he
  simp only [zeroNoiseParams, weight_eq_hammingNorm, Nat.le_zero, hammingNorm_eq_zero] at he
  simp [he]

private theorem test_pkeCorrect_zeroNoise :
    (toExplicitCoinPKE zeroNoiseParams id id).toPKE.Correct :=
  pkeCorrect_of_weight_bound zeroNoiseParams id id zeroNoise_decoderCorrects (by decide)

private def zeroMsg0 : PKEMessage zeroNoiseParams := fun _ => false

private def zeroMsg1 : PKEMessage zeroNoiseParams := fun _ => true

private theorem zeroMsg0_ne_zeroMsg1 : zeroMsg0 ≠ zeroMsg1 := fun h => by
  have := congrFun h 0
  cases this

private theorem test_witnessRecovery :
    (toExplicitCoinPKE zeroNoiseParams id id).cpaAdvantage
      (witnessRecoveryAdversary zeroNoiseParams id zeroMsg0 zeroMsg1) = 1 :=
  cpaAdvantage_witnessRecoveryAdversary_eq_one zeroNoiseParams id id zeroNoise_decoderCorrects
    (by decide) zeroMsg0_ne_zeroMsg1

private theorem test_zeroMask :
    (toExplicitCoinPKE zeroNoiseParams id id).cpaAdvantage
      (zeroMaskAdversary zeroNoiseParams id zeroMsg0 zeroMsg1) = 1 :=
  cpaAdvantage_zeroMaskAdversary_eq_one zeroNoiseParams id id zeroNoise_decoderCorrects rfl
    (by decide) zeroMsg0_ne_zeroMsg1

private theorem test_zeroSecret :
    (toExplicitCoinPKE zeroNoiseParams id id).cpaAdvantage
      (zeroSecretAdversary zeroNoiseParams id zeroMsg0 zeroMsg1) = 1 :=
  cpaAdvantage_zeroSecretAdversary_eq_one zeroNoiseParams id id zeroNoise_decoderCorrects rfl
    (by decide) zeroMsg0_ne_zeroMsg1

private theorem test_fullWeight_mixedTwo_break :
    ¬ NativeQuantum.ComputationallyIndistinguishable
      (mixedTwoRealEnsemble fullWeightHQCParams)
      (mixedTwoUniformEnsemble fullWeightHQCParams) :=
  not_nativeQuantum_mixedTwo_computationallyIndistinguishable_fullWeight

private theorem test_fullWeight_mixedThree_break :
    ¬ NativeQuantum.ComputationallyIndistinguishable
      (mixedThreeRealEnsemble fullWeightHQCParams)
      (mixedThreeUniformEnsemble fullWeightHQCParams) :=
  not_nativeQuantum_mixedThree_computationallyIndistinguishable_fullWeight

private abbrev zeroCodeParams : PKEParams where
  n := 2
  k := 1
  ell := 2
  omega := 1
  omegaR := 1
  omegaE := 1
  delta := 0
  ell_le_n := by decide
  omega_le_n := by decide
  omegaR_le_n := by decide
  omegaE_le_n := by decide

private theorem test_ell_eq_n (enc : PKEMessage zeroCodeParams → Codeword zeroCodeParams)
    (dec : Codeword zeroCodeParams → PKEMessage zeroCodeParams) :
    ¬ DecoderCorrects zeroCodeParams enc dec :=
  not_decoderCorrects_of_ell_eq_n zeroCodeParams rfl (by decide) enc dec

end ConcreteChecks

end CslibFrontierTests.HQCINDCPA
