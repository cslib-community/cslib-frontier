/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.HQC.DQCSD
public import CslibFrontier.Crypto.Computational.HQC.INDCPA
public import CslibFrontier.Crypto.Computational.Quantum.Mixture
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Primitives.HQC.Correctness
import CslibFrontier.Foundations.Data.BitString.WordOps
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete IND-CPA Bounds, Parity-Mixture Bridges, and Refutations for Ideal HQC-PKE

This module equips the ideal expanded-value HQC-PKE core
(`CslibFrontier/Crypto/Computational/HQC/INDCPA.lean` and
`CslibFrontier/Crypto/Computational/HQC/DQCSD.lean`) with:

1. **Scheduled parameters & native-quantum fair parity-mixture bridges (`HQCConcreteParams`,
   `nativeQuantum_mixedTwo_indistinguishableWithin`,
   `nativeQuantum_mixedThree_indistinguishableWithin`):**
   Lifts concrete fixed-parity `NativeQuantumTwoDQCSDPWithin` and
   `NativeQuantumThreeDQCSDPTWithin` bounds (`ε₂ false`, `ε₂ true`, `ε₃ false`, `ε₃ true`) to the
   fair `PMF.uniformOfFintype Bool` parity mixtures used in `INDCPA.lean`
   `(mixedTwoRealEnsemble` vs. `mixedTwoUniformEnsemble`, `mixedThreeRealEnsemble` vs.
   `mixedThreeUniformEnsemble`), and recovers asymptotic
   `NativeQuantum.ComputationallyIndistinguishable` on both mixtures.
2. **`ExplicitCoinPKE` factor-of-two equivalence & concrete reduction steps
   (`cpaAdvantage_toExplicitCoinPKE_eq_two_mul_indCpaAdvantage`,
   `indCpa_indistinguishableWithin_of_reduction_le`,
   `indCpa_indistinguishableWithin_of_branch_reduction_le`):**
   Proves that `(toExplicitCoinPKE P encode decode).cpaAdvantage` equals `2 * indCpaAdvantage`, and
   packages conditional intermediate concrete `Game.IndistinguishableWithin` reduction steps from
   concrete 2-DQCSD-P and 3-DQCSD-PT bounds (`ε₂`, `ε₃`). Like `indCpaAdvantage_idealCore_le`,
   those reduction steps take caller-supplied resource assumptions on `twoDQCSDDistinguisher` and
   `threeDQCSDDistinguisher` rather than deriving quantum-circuit bounds from a `TwoStage`
   adversary (#5281, #5290, #5293).
3. **Deterministic noise weight bound & `PKE.Correct` bridge (`weight_pkeDecryptionNoise_le`,
   `pkeCorrect_of_weight_bound`):**
   Proves `weight (pkeDecryptionNoise P x y coins) ≤ weight x * weight r2 + weight r1 * weight y +
   weight e`, giving exact `PKE.Correct` whenever `2 * P.omega * P.omegaR + P.omegaE ≤ P.delta` and
   `DecoderCorrects P encode decode`.
4. **Concrete sharpness & boundary refutations:**
   * `witnessRecoveryAdversary` (`cpaAdvantage = 1`, `indCpaAdvantage = 1/2`): an unbounded
     `TwoStage` adversary recovering fixed-weight key witnesses breaks ideal HQC-PKE
     unconditionally whenever `2 * P.omega * P.omegaR + P.omegaE ≤ P.delta`, `DecoderCorrects`, and
     `m₀ ≠ m₁`.
   * `zeroMaskAdversary` (`P.omegaR = 0`) and `zeroSecretAdversary` (`P.omega = 0`): trivial
     zero-search `TwoStage` breaks achieving `cpaAdvantage = 1` when `P.omegaE ≤ P.delta`.
   * `parity3Family` & `fullWeightHQCParams` (`n = 2, ω = ωᵣ = ωₑ = 2, ℓ = 1`): an explicit
     native uniform quantum circuit family XORing three bits achieves exact `Game.advantage = 1/2`
     on both **fair parity mixtures** `mixedTwoRealEnsemble` and `mixedThreeRealEnsemble`, refuting
     both `NativeQuantum.ComputationallyIndistinguishable` and
     `NativeQuantum.IndistinguishableWithin` for every negligible bound.
   * `not_decoderCorrects_of_ell_eq_n`: exact `ℓ = n` (`codeLen = 0`) correctness impossibility when
     `0 < P.k`.

## Main definitions

* `Cslib.Crypto.HQC.HQCConcreteParams`: scheduled positive `PKEParams` with `ωₑ = ωᵣ` and
  `0 < ℓ < n`.
* `Cslib.Crypto.HQC.mixedTwoRealEnsemble`, `.mixedTwoUniformEnsemble`,
  `.mixedThreeRealEnsemble`, `.mixedThreeUniformEnsemble`: encoded fair parity-mixture word laws.
* `Cslib.Crypto.HQC.HqcTwoStageFamily`, `.hqcLrGame`, `.HqcReductionResources`,
  `.WithinHqcReductionResources`: concrete left-or-right game and reduction resource packaging.
* `Cslib.Crypto.HQC.witnessRecoveryAdversary`, `.zeroMaskAdversary`, `.zeroSecretAdversary`:
  concrete `TwoStage` IND-CPA refutation adversaries.
* `Cslib.Crypto.HQC.parity3Family`, `.fullWeightHQCParams`: 3-bit XOR quantum circuit family and
  full-weight fair-mixture refutation parameters.

## Main results

* `Cslib.Crypto.HQC.nativeQuantum_mixedTwo_indistinguishableWithin`,
  `.nativeQuantum_mixedThree_indistinguishableWithin`: concrete native-quantum fair parity-mixture
  indistinguishability bounds.
* `Cslib.Crypto.HQC.cpaAdvantage_toExplicitCoinPKE_eq_two_mul_indCpaAdvantage`: exact factor-of-two
  equivalence between `ExplicitCoinPKE.cpaAdvantage` and `indCpaAdvantage`.
* `Cslib.Crypto.HQC.indCpa_indistinguishableWithin_of_reduction_le`,
  `.indCpa_indistinguishableWithin_of_branch_reduction_le`: conditional concrete
  `Game.IndistinguishableWithin` HQC-PKE reduction steps.
* `Cslib.Crypto.HQC.pkeCorrect_of_weight_bound`: deterministic `PKE.Correct` from
  `2 * ω * ωᵣ + ωₑ ≤ Δ`.
* `Cslib.Crypto.HQC.cpaAdvantage_witnessRecoveryAdversary_eq_one`,
  `.cpaAdvantage_zeroMaskAdversary_eq_one`, `.cpaAdvantage_zeroSecretAdversary_eq_one`: exact `1`
  concrete IND-CPA breaks.
* `Cslib.Crypto.HQC.not_nativeQuantum_mixedTwo_computationallyIndistinguishable_fullWeight`,
  `.not_nativeQuantum_mixedThree_computationallyIndistinguishable_fullWeight`: native quantum
  fair-mixture refutations at `advantage = 1 / 2`.
-/

public section

namespace Cslib.Crypto.HQC

open Matrix BitString Probability Quantum Cslib.Crypto Cslib.Crypto.Protocols
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Scheduled parameters and fair parity-mixture native quantum bridges -/

/-- Scheduled HQC-PKE parameters satisfying positivity, equal encryption weights (`ωₑ = ωᵣ`),
and proper non-empty truncation (`0 < ℓ < n`). -/
structure HQCConcreteParams where
  /-- Parameter set at each security parameter `κ`. -/
  toPKE : ℕ → PKEParams
  /-- Positive ring length at every parameter. -/
  n_pos : ∀ κ, 0 < (toPKE κ).n
  /-- Positive key-generation weight at every parameter. -/
  omega_pos : ∀ κ, 0 < (toPKE κ).omega
  /-- Positive encryption-vector weight at every parameter. -/
  omegaR_pos : ∀ κ, 0 < (toPKE κ).omegaR
  /-- Equal encryption-vector and error weights matching the 3-DQCSD-PT problem. -/
  omegaE_eq_omegaR : ∀ κ, (toPKE κ).omegaE = (toPKE κ).omegaR
  /-- Positive truncation length at every parameter. -/
  ell_pos : ∀ κ, 0 < (toPKE κ).ell
  /-- Retained codeword length `n - ℓ` is positive at every parameter. -/
  ell_lt_n : ∀ κ, (toPKE κ).ell < (toPKE κ).n

namespace HQCConcreteParams

instance (S : HQCConcreteParams) (κ : ℕ) : NeZero (S.toPKE κ).n :=
  ⟨(S.n_pos κ).ne'⟩

instance (S : HQCConcreteParams) (κ : ℕ) : NeZero (S.toPKE κ).codeLen :=
  ⟨by
    have h := S.ell_lt_n κ
    dsimp only [PKEParams.codeLen]
    omega⟩

/-- Induced 2-DQCSD-P parameters with weight `ω`. -/
@[expose] def toTwoParams (S : HQCConcreteParams) : DQCSDParameters where
  blockLength := fun κ => (S.toPKE κ).n
  weight := fun κ => (S.toPKE κ).omega
  blockLength_pos := S.n_pos
  weight_pos := S.omega_pos
  weight_le := fun κ => (S.toPKE κ).omega_le_n

/-- Induced 3-DQCSD-PT parameters with weight `ωᵣ` and truncation `ℓ`. -/
@[expose] def toThreeParams (S : HQCConcreteParams) : DQCSDTruncatedParameters where
  blockLength := fun κ => (S.toPKE κ).n
  weight := fun κ => (S.toPKE κ).omegaR
  blockLength_pos := S.n_pos
  weight_pos := S.omegaR_pos
  weight_le := fun κ => (S.toPKE κ).omegaR_le_n
  truncation := fun κ => (S.toPKE κ).ell
  truncation_pos := S.ell_pos
  truncation_lt := S.ell_lt_n

@[simp] theorem toTwoParams_blockLength (S : HQCConcreteParams) (κ : ℕ) :
    S.toTwoParams.blockLength κ = (S.toPKE κ).n := rfl

@[simp] theorem toThreeParams_blockLength (S : HQCConcreteParams) (κ : ℕ) :
    S.toThreeParams.blockLength κ = (S.toPKE κ).n := rfl

@[simp] theorem toThreeParams_truncation (S : HQCConcreteParams) (κ : ℕ) :
    S.toThreeParams.truncation κ = (S.toPKE κ).ell := rfl

end HQCConcreteParams

/-- Word-encoded fair parity-mixture real 2-QCSD-P ensemble for `S`. -/
@[expose] noncomputable def mixedTwoRealEnsemble (S : HQCConcreteParams) (κ : ℕ) :
    PMF (List Bool) :=
  (mixedTwoRealLaw (S.toPKE κ)).map SyndromeSample.toWord

/-- Word-encoded fair parity-mixture comparison 2-DQCSD-P ensemble for `S`. -/
@[expose] noncomputable def mixedTwoUniformEnsemble (S : HQCConcreteParams) (κ : ℕ) :
    PMF (List Bool) :=
  (mixedTwoUniformLaw (S.toPKE κ)).map SyndromeSample.toWord

/-- Word-encoded fair parity-mixture real 3-QCSD-PT ensemble for `S`. -/
@[expose] noncomputable def mixedThreeRealEnsemble (S : HQCConcreteParams) (κ : ℕ) :
    PMF (List Bool) :=
  (mixedThreeRealLaw (S.toPKE κ)).map TruncatedSyndromeSample.toWord

/-- Word-encoded fair parity-mixture comparison 3-DQCSD-PT ensemble for `S`. -/
@[expose] noncomputable def mixedThreeUniformEnsemble (S : HQCConcreteParams) (κ : ℕ) :
    PMF (List Bool) :=
  (mixedThreeUniformLaw (S.toPKE κ)).map TruncatedSyndromeSample.toWord

theorem mixedTwoRealEnsemble_eq_bind (S : HQCConcreteParams) (κ : ℕ) :
    mixedTwoRealEnsemble S κ =
      (PMF.uniformOfFintype Bool).bind fun b => twoRealEnsemble S.toTwoParams (fun _ => b) κ := by
  simp only [mixedTwoRealEnsemble, mixedTwoRealLaw, twoRealEnsemble,
    HQCConcreteParams.toTwoParams, PMF.map_bind]

theorem mixedTwoUniformEnsemble_eq_bind (S : HQCConcreteParams) (κ : ℕ) :
    mixedTwoUniformEnsemble S κ =
      (PMF.uniformOfFintype Bool).bind fun b =>
        twoUniformEnsemble S.toTwoParams (fun _ => b) κ := by
  simp only [mixedTwoUniformEnsemble, mixedTwoUniformLaw, twoUniformEnsemble,
    HQCConcreteParams.toTwoParams, PMF.map_bind]

theorem mixedThreeRealEnsemble_eq_bind (S : HQCConcreteParams) (κ : ℕ) :
    mixedThreeRealEnsemble S κ =
      (PMF.uniformOfFintype Bool).bind fun b =>
        threeRealEnsemble S.toThreeParams (fun _ => b)
          (fun j => syndromeParity (S.toPKE j).omega b) κ := by
  simp only [mixedThreeRealEnsemble, mixedThreeRealLaw, threeRealEnsemble,
    HQCConcreteParams.toThreeParams, PMF.map_bind]

theorem mixedThreeUniformEnsemble_eq_bind (S : HQCConcreteParams) (κ : ℕ) :
    mixedThreeUniformEnsemble S κ =
      (PMF.uniformOfFintype Bool).bind fun b =>
        threeUniformEnsemble S.toThreeParams (fun _ => b)
          (fun j => syndromeParity (S.toPKE j).omega b) κ := by
  simp only [mixedThreeUniformEnsemble, mixedThreeUniformLaw, threeUniformEnsemble,
    HQCConcreteParams.toThreeParams, PMF.map_bind]

theorem supportsLength_mixedTwoRealEnsemble (S : HQCConcreteParams) :
    NativeQuantum.SupportsLength (mixedTwoRealEnsemble S) (twoWordLength S.toTwoParams) := by
  simpa only [funext (mixedTwoRealEnsemble_eq_bind S)] using
    NativeQuantum.SupportsLength.bind
      (fun b => supportsLength_twoRealEnsemble S.toTwoParams (fun _ => b))
      (fun _ => PMF.uniformOfFintype Bool)

theorem supportsLength_mixedTwoUniformEnsemble (S : HQCConcreteParams) :
    NativeQuantum.SupportsLength (mixedTwoUniformEnsemble S) (twoWordLength S.toTwoParams) := by
  simpa only [funext (mixedTwoUniformEnsemble_eq_bind S)] using
    NativeQuantum.SupportsLength.bind
      (fun b => supportsLength_twoUniformEnsemble S.toTwoParams (fun _ => b))
      (fun _ => PMF.uniformOfFintype Bool)

theorem supportsLength_mixedThreeRealEnsemble (S : HQCConcreteParams) :
    NativeQuantum.SupportsLength (mixedThreeRealEnsemble S)
      (threeWordLength S.toThreeParams) := by
  simpa only [funext (mixedThreeRealEnsemble_eq_bind S)] using
    NativeQuantum.SupportsLength.bind
      (fun b => supportsLength_threeRealEnsemble S.toThreeParams (fun _ => b)
        (fun j => syndromeParity (S.toPKE j).omega b))
      (fun _ => PMF.uniformOfFintype Bool)

theorem supportsLength_mixedThreeUniformEnsemble (S : HQCConcreteParams) :
    NativeQuantum.SupportsLength (mixedThreeUniformEnsemble S)
      (threeWordLength S.toThreeParams) := by
  simpa only [funext (mixedThreeUniformEnsemble_eq_bind S)] using
    NativeQuantum.SupportsLength.bind
      (fun b => supportsLength_threeUniformEnsemble S.toThreeParams (fun _ => b)
        (fun j => syndromeParity (S.toPKE j).omega b))
      (fun _ => PMF.uniformOfFintype Bool)

/-- **Concrete native-quantum fair parity-mixture 2-DQCSD-P bridge:** fixed-parity concrete
2-DQCSD-P bounds for both `b₁ = false` and `b₁ = true` yield concrete indistinguishability on the
fair-mixture ensemble `mixedTwoRealEnsemble` vs. `mixedTwoUniformEnsemble` with averaged error
`(ε₂ false κ r + ε₂ true κ r) / 2` and identical circuit resource budgets. -/
theorem nativeQuantum_mixedTwo_indistinguishableWithin (S : HQCConcreteParams)
    {ε₂ : Bool → ℕ → OracleCircuit.Resources → ℝ≥0}
    (h₂ : ∀ b : Bool, NativeQuantumTwoDQCSDPWithin S.toTwoParams (fun _ => b) (ε₂ b)) :
    NativeQuantum.IndistinguishableWithin (mixedTwoRealEnsemble S) (mixedTwoUniformEnsemble S)
      (twoWordLength S.toTwoParams) (fun κ r => (ε₂ false κ r + ε₂ true κ r) / 2) := by
  have h₂' : ∀ b : Bool, NativeQuantum.IndistinguishableWithin
      (twoRealEnsemble S.toTwoParams (fun _ => b))
      (twoUniformEnsemble S.toTwoParams (fun _ => b)) (twoWordLength S.toTwoParams) (ε₂ b) :=
    fun b => (nativeQuantumTwoDQCSDPWithin_iff_indistinguishableWithin _ _ _).mp (h₂ b)
  simpa only [funext (mixedTwoRealEnsemble_eq_bind S),
    funext (mixedTwoUniformEnsemble_eq_bind S)] using
    NativeQuantum.IndistinguishableWithin.bind_uniformBool h₂'

/-- Recover asymptotic native-quantum fair-mixture 2-DQCSD-P indistinguishability from concrete
fixed-parity bounds that are negligible along every componentwise polynomial resource schedule. -/
theorem nativeQuantum_mixedTwo_computationallyIndistinguishable_of_within (S : HQCConcreteParams)
    {ε₂ : Bool → ℕ → OracleCircuit.Resources → ℝ≥0}
    (h₂ : ∀ b : Bool, NativeQuantumTwoDQCSDPWithin S.toTwoParams (fun _ => b) (ε₂ b))
    (hn : PolynomiallyBounded fun κ => (S.toPKE κ).n)
    (hneg : ∀ b : Bool, ∀ qubits gates queries descriptionBits : ℕ → ℕ,
      PolynomiallyBounded qubits → PolynomiallyBounded gates → PolynomiallyBounded queries →
      PolynomiallyBounded descriptionBits →
      Negligible (fun κ => ε₂ b κ ⟨qubits κ, gates κ, queries κ, descriptionBits κ⟩)) :
    NativeQuantum.ComputationallyIndistinguishable
      (mixedTwoRealEnsemble S) (mixedTwoUniformEnsemble S) := by
  refine NativeQuantum.ComputationallyIndistinguishable.of_within
    (nativeQuantum_mixedTwo_indistinguishableWithin S h₂)
    (supportsLength_mixedTwoRealEnsemble S) (supportsLength_mixedTwoUniformEnsemble S)
    ((PolynomiallyBounded.const 2).mul hn) fun q g qr d hq hg hqr hd => ?_
  have _ := hneg false q g qr d hq hg hqr hd
  have _ := hneg true q g qr d hq hg hqr hd
  negligible

/-- Asymptotic fair-mixture 2-DQCSD-P closure from both fixed-parity native-quantum assumptions. -/
theorem nativeQuantum_mixedTwo_computationallyIndistinguishable (S : HQCConcreteParams)
    (h₂ : ∀ b : Bool, NativeQuantumTwoDQCSDP S.toTwoParams (fun _ => b)) :
    NativeQuantum.ComputationallyIndistinguishable
      (mixedTwoRealEnsemble S) (mixedTwoUniformEnsemble S) := by
  have h₂' : ∀ b : Bool, NativeQuantum.ComputationallyIndistinguishable
      (twoRealEnsemble S.toTwoParams (fun _ => b))
      (twoUniformEnsemble S.toTwoParams (fun _ => b)) :=
    fun b => (nativeQuantumTwoDQCSDP_iff_computationallyIndistinguishable _ _).mp (h₂ b)
  simpa only [funext (mixedTwoRealEnsemble_eq_bind S),
    funext (mixedTwoUniformEnsemble_eq_bind S)] using
    NativeQuantum.ComputationallyIndistinguishable.bind_uniformBool h₂'

/-- **Concrete native-quantum fair parity-mixture 3-DQCSD-PT bridge:** fixed-parity concrete
3-DQCSD-PT bounds along both branches `(b, syndromeParity ω b)` yield concrete indistinguishability
on `mixedThreeRealEnsemble` vs. `mixedThreeUniformEnsemble` with averaged error
`(ε₃ false κ r + ε₃ true κ r) / 2`. -/
theorem nativeQuantum_mixedThree_indistinguishableWithin (S : HQCConcreteParams)
    {ε₃ : Bool → ℕ → OracleCircuit.Resources → ℝ≥0}
    (h₃ : ∀ b : Bool, NativeQuantumThreeDQCSDPTWithin S.toThreeParams (fun _ => b)
      (fun j => syndromeParity (S.toPKE j).omega b) (ε₃ b)) :
    NativeQuantum.IndistinguishableWithin (mixedThreeRealEnsemble S) (mixedThreeUniformEnsemble S)
      (threeWordLength S.toThreeParams) (fun κ r => (ε₃ false κ r + ε₃ true κ r) / 2) := by
  have h₃' : ∀ b : Bool, NativeQuantum.IndistinguishableWithin
      (threeRealEnsemble S.toThreeParams (fun _ => b)
        (fun j => syndromeParity (S.toPKE j).omega b))
      (threeUniformEnsemble S.toThreeParams (fun _ => b)
        (fun j => syndromeParity (S.toPKE j).omega b))
      (threeWordLength S.toThreeParams) (ε₃ b) :=
    fun b => (nativeQuantumThreeDQCSDPTWithin_iff_indistinguishableWithin _ _ _ _).mp (h₃ b)
  simpa only [funext (mixedThreeRealEnsemble_eq_bind S),
    funext (mixedThreeUniformEnsemble_eq_bind S)] using
    NativeQuantum.IndistinguishableWithin.bind_uniformBool h₃'

/-- Recover asymptotic native-quantum fair-mixture 3-DQCSD-PT indistinguishability from concrete
fixed-parity bounds that are negligible along every componentwise polynomial resource schedule. -/
theorem nativeQuantum_mixedThree_computationallyIndistinguishable_of_within (S : HQCConcreteParams)
    {ε₃ : Bool → ℕ → OracleCircuit.Resources → ℝ≥0}
    (h₃ : ∀ b : Bool, NativeQuantumThreeDQCSDPTWithin S.toThreeParams (fun _ => b)
      (fun j => syndromeParity (S.toPKE j).omega b) (ε₃ b))
    (hn : PolynomiallyBounded fun κ => (S.toPKE κ).n)
    (hneg : ∀ b : Bool, ∀ qubits gates queries descriptionBits : ℕ → ℕ,
      PolynomiallyBounded qubits → PolynomiallyBounded gates → PolynomiallyBounded queries →
      PolynomiallyBounded descriptionBits →
      Negligible (fun κ => ε₃ b κ ⟨qubits κ, gates κ, queries κ, descriptionBits κ⟩)) :
    NativeQuantum.ComputationallyIndistinguishable
      (mixedThreeRealEnsemble S) (mixedThreeUniformEnsemble S) := by
  refine NativeQuantum.ComputationallyIndistinguishable.of_within
    (nativeQuantum_mixedThree_indistinguishableWithin S h₃)
    (supportsLength_mixedThreeRealEnsemble S) (supportsLength_mixedThreeUniformEnsemble S)
    (((PolynomiallyBounded.const 4).mul hn).mono_of_le fun κ => by
      dsimp only [threeWordLength, HQCConcreteParams.toThreeParams_blockLength,
        HQCConcreteParams.toThreeParams_truncation]
      omega) fun q g qr d hq hg hqr hd => ?_
  have _ := hneg false q g qr d hq hg hqr hd
  have _ := hneg true q g qr d hq hg hqr hd
  negligible

/-- Asymptotic fair-mixture 3-DQCSD-PT closure from both fixed-parity native-quantum assumptions. -/
theorem nativeQuantum_mixedThree_computationallyIndistinguishable (S : HQCConcreteParams)
    (h₃ : ∀ b : Bool, NativeQuantumThreeDQCSDPT S.toThreeParams (fun _ => b)
      (fun j => syndromeParity (S.toPKE j).omega b)) :
    NativeQuantum.ComputationallyIndistinguishable
      (mixedThreeRealEnsemble S) (mixedThreeUniformEnsemble S) := by
  have h₃' : ∀ b : Bool, NativeQuantum.ComputationallyIndistinguishable
      (threeRealEnsemble S.toThreeParams (fun _ => b)
        (fun j => syndromeParity (S.toPKE j).omega b))
      (threeUniformEnsemble S.toThreeParams (fun _ => b)
        (fun j => syndromeParity (S.toPKE j).omega b)) :=
    fun b => (nativeQuantumThreeDQCSDPT_iff_computationallyIndistinguishable _ _ _).mp (h₃ b)
  simpa only [funext (mixedThreeRealEnsemble_eq_bind S),
    funext (mixedThreeUniformEnsemble_eq_bind S)] using
    NativeQuantum.ComputationallyIndistinguishable.bind_uniformBool h₃'

/-! ### 2. `ExplicitCoinPKE` equivalence and concrete `IndistinguishableWithin` reduction steps -/

/-- The hidden-bit ideal-core IND-CPA experiment equals the bit-guessing form of the left-or-right
`PKE.cpaExperiment` for `toExplicitCoinPKE P encode decode`. -/
theorem eval_indCpaGame_eq_guessBit_cpaExperiment {State : Type} (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) :
    ProbComp.eval (indCpaGame P encode adversary) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (ProbComp.eval ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment
          (fun _ _ _ => true) adversary bit)).map (· == bit) := by
  simp only [indCpaGame, PKE.cpaExperiment, toExplicitCoinPKE, ExplicitCoinPKE.toPKE,
    ExplicitCoinPKE.encrypt, lrExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.bind_bind, PMF.map_bind, PMF.pure_bind, ↓reduceIte]
  pmf_swap

/-- **Exact factor-of-two equivalence between left-or-right and hidden-bit advantage:**
`ExplicitCoinPKE.cpaAdvantage` of `toExplicitCoinPKE P encode decode` is `2 * indCpaAdvantage`. -/
theorem cpaAdvantage_toExplicitCoinPKE_eq_two_mul_indCpaAdvantage {State : Type} (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) :
    (toExplicitCoinPKE P encode decode).cpaAdvantage adversary =
      2 * indCpaAdvantage P encode adversary := by
  rw [ExplicitCoinPKE.cpaAdvantage, indCpaAdvantage,
    eval_indCpaGame_eq_guessBit_cpaExperiment P encode decode adversary]
  exact Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    fun bit => ProbComp.eval ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment
      (fun _ _ _ => true) adversary bit)

/-- Pointwise left-or-right triangle bound on `(toExplicitCoinPKE P encode decode).cpaAdvantage`
after [HQC2026], Theorem 6.3 / Equation (10) (uncertified algebraic step, without circuit or PPT
resource certificates on `twoDQCSDDistinguisher` / `threeDQCSDDistinguisher`). -/
theorem cpaAdvantage_toExplicitCoinPKE_idealCore_le {State : Type} (P : PKEParams) [NeZero P.n]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (adversary : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State) (hweight : P.omegaE = P.omegaR) :
    (toExplicitCoinPKE P encode decode).cpaAdvantage adversary ≤
      2 * (twoDQCSDAdvantage P encode adversary + threeDQCSDAdvantage P encode adversary) := by
  rw [cpaAdvantage_toExplicitCoinPKE_eq_two_mul_indCpaAdvantage]
  exact mul_le_mul_of_nonneg_left (indCpaAdvantage_idealCore_le P encode adversary hweight) zero_le

/-- A family of `TwoStage` HQC adversaries indexed by the security parameter `κ`. -/
structure HqcTwoStageFamily (S : HQCConcreteParams) where
  /-- Saved state type at parameter `κ`. -/
  State : ℕ → Type
  /-- Two-stage adversary at parameter `κ`. -/
  adv : ∀ κ, TwoStage (PKEPublicKey (S.toPKE κ)) (MessagePair (PKEMessage (S.toPKE κ)))
    (PKECiphertext (S.toPKE κ)) Bool (State κ)

/-- Left-or-right IND-CPA `Game` for scheduled HQC-PKE with challenge bit `bit`. -/
@[expose] noncomputable def hqcLrGame (S : HQCConcreteParams)
    (encode : ∀ κ, PKEMessage (S.toPKE κ) → Codeword (S.toPKE κ))
    (decode : ∀ κ, Codeword (S.toPKE κ) → PKEMessage (S.toPKE κ))
    (bit : Bool) (A : HqcTwoStageFamily S) (κ : ℕ) : Game :=
  ProbComp.eval ((toExplicitCoinPKE (S.toPKE κ) (encode κ) (decode κ)).toPKE.cpaExperiment
    (fun _ _ _ => true) (A.adv κ) bit)

@[simp] theorem advantage_hqcLrGame_eq (S : HQCConcreteParams)
    (encode : ∀ κ, PKEMessage (S.toPKE κ) → Codeword (S.toPKE κ))
    (decode : ∀ κ, Codeword (S.toPKE κ) → PKEMessage (S.toPKE κ))
    (A : HqcTwoStageFamily S) (κ : ℕ) :
    Game.advantage (hqcLrGame S encode decode false A κ)
        (hqcLrGame S encode decode true A κ) =
      (toExplicitCoinPKE (S.toPKE κ) (encode κ) (decode κ)).cpaAdvantage (A.adv κ) :=
  rfl

/-- Mixed real 2-DQCSD-P game for a typed distinguisher family `Dist`. -/
@[expose] noncomputable def mixedTwoRealGame (S : HQCConcreteParams)
    (Dist : ∀ κ, SyndromeSample (S.toPKE κ).n → Game) (κ : ℕ) : Game :=
  (mixedTwoRealLaw (S.toPKE κ)).bind (Dist κ)

/-- Mixed comparison 2-DQCSD-P game for a typed distinguisher family `Dist`. -/
@[expose] noncomputable def mixedTwoUniformGame (S : HQCConcreteParams)
    (Dist : ∀ κ, SyndromeSample (S.toPKE κ).n → Game) (κ : ℕ) : Game :=
  (mixedTwoUniformLaw (S.toPKE κ)).bind (Dist κ)

/-- Mixed real 3-DQCSD-PT game for a typed distinguisher family `Dist`. -/
@[expose] noncomputable def mixedThreeRealGame (S : HQCConcreteParams)
    (Dist : ∀ κ, TruncatedSyndromeSample (S.toPKE κ).n (S.toPKE κ).codeLen → Game)
    (κ : ℕ) : Game :=
  (mixedThreeRealLaw (S.toPKE κ)).bind (Dist κ)

/-- Mixed comparison 3-DQCSD-PT game for a typed distinguisher family `Dist`. -/
@[expose] noncomputable def mixedThreeUniformGame (S : HQCConcreteParams)
    (Dist : ∀ κ, TruncatedSyndromeSample (S.toPKE κ).n (S.toPKE κ).codeLen → Game)
    (κ : ℕ) : Game :=
  (mixedThreeUniformLaw (S.toPKE κ)).bind (Dist κ)

/-- Fixed-parity real 2-DQCSD-P branch game for public parity `b₁`. -/
@[expose] noncomputable def twoBranchRealGame (S : HQCConcreteParams) (b₁ : Bool)
    (Dist : ∀ κ, SyndromeSample (S.toPKE κ).n → Game) (κ : ℕ) : Game :=
  (realSyndromeLaw (S.toPKE κ).n (S.toPKE κ).omega (S.toPKE κ).omega_le_n b₁).bind (Dist κ)

/-- Fixed-parity comparison 2-DQCSD-P branch game for public parity `b₁`. -/
@[expose] noncomputable def twoBranchUniformGame (S : HQCConcreteParams) (b₁ : Bool)
    (Dist : ∀ κ, SyndromeSample (S.toPKE κ).n → Game) (κ : ℕ) : Game :=
  (uniformSyndromeLaw (S.toPKE κ).n (S.toPKE κ).omega b₁).bind (Dist κ)

/-- Fixed-parity real 3-DQCSD-PT branch game for public parity `b₁`. -/
@[expose] noncomputable def threeBranchRealGame (S : HQCConcreteParams) (b₁ : Bool)
    (Dist : ∀ κ, TruncatedSyndromeSample (S.toPKE κ).n (S.toPKE κ).codeLen → Game)
    (κ : ℕ) : Game :=
  (realTruncatedSyndromeLaw (S.toPKE κ).n (S.toPKE κ).codeLen (S.toPKE κ).omegaR
    (Nat.sub_le _ _) (S.toPKE κ).omegaR_le_n b₁ (syndromeParity (S.toPKE κ).omega b₁)).bind
    (Dist κ)

/-- Fixed-parity comparison 3-DQCSD-PT branch game for public parity `b₁`. -/
@[expose] noncomputable def threeBranchUniformGame (S : HQCConcreteParams) (b₁ : Bool)
    (Dist : ∀ κ, TruncatedSyndromeSample (S.toPKE κ).n (S.toPKE κ).codeLen → Game)
    (κ : ℕ) : Game :=
  (uniformTruncatedSyndromeLaw (S.toPKE κ).n (S.toPKE κ).codeLen (S.toPKE κ).omegaR
    b₁ (syndromeParity (S.toPKE κ).omega b₁)).bind (Dist κ)

/-- Paired DQCSD reduction resource bundle `(r₂, r₃)` for conditional HQC-PKE transfer steps. -/
structure HqcReductionResources (Res₂ Res₃ : Type*) where
  /-- Resource budget for the induced 2-DQCSD-P distinguisher. -/
  r₂ : Res₂
  /-- Resource budget for the induced 3-DQCSD-PT distinguisher. -/
  r₃ : Res₃

/-- Conditional intermediate admissibility predicate requiring the constructed 2-DQCSD-P and
3-DQCSD-PT distinguishers of `A` to satisfy `Within₂` and `Within₃`. This is a reduction-level
step predicate (not a derived budget on `A`; machine/circuit compilation remains open under #5281
and #5290). -/
@[expose] def WithinHqcReductionResources {S : HQCConcreteParams} {Res₂ Res₃ : Type*}
    (encode : ∀ κ, PKEMessage (S.toPKE κ) → Codeword (S.toPKE κ))
    (Within₂ : ℕ → Res₂ → (∀ κ, SyndromeSample (S.toPKE κ).n → Game) → Prop)
    (Within₃ : ℕ → Res₃ →
      (∀ κ, TruncatedSyndromeSample (S.toPKE κ).n (S.toPKE κ).codeLen → Game) → Prop)
    (κ : ℕ) (r : HqcReductionResources Res₂ Res₃) (A : HqcTwoStageFamily S) : Prop :=
  Within₂ κ r.r₂ (fun j => twoDQCSDDistinguisher (S.toPKE j) (encode j) (A.adv j)) ∧
    Within₃ κ r.r₃ (fun j => threeDQCSDDistinguisher (S.toPKE j) (encode j) (A.adv j))

/-- Conditional intermediate concrete HQC-PKE IND-CPA reduction step (after [HQC2026], Theorem 6.3,
Equation (10); not a standalone security theorem, see #5281, #5290, #5293): lifts concrete
`Game.IndistinguishableWithin` bounds on the mixed 2-DQCSD-P and 3-DQCSD-PT games directly to
`hqcLrGame` with loss `2 * (ε₂ κ r.r₂ + ε₃ κ r.r₃)`. -/
theorem indCpa_indistinguishableWithin_of_reduction_le (S : HQCConcreteParams)
    {Res₂ Res₃ : Type*}
    (encode : ∀ κ, PKEMessage (S.toPKE κ) → Codeword (S.toPKE κ))
    (decode : ∀ κ, Codeword (S.toPKE κ) → PKEMessage (S.toPKE κ))
    {Within₂ : ℕ → Res₂ → (∀ κ, SyndromeSample (S.toPKE κ).n → Game) → Prop}
    {Within₃ : ℕ → Res₃ →
      (∀ κ, TruncatedSyndromeSample (S.toPKE κ).n (S.toPKE κ).codeLen → Game) → Prop}
    {ε₂ : ℕ → Res₂ → ℝ≥0} {ε₃ : ℕ → Res₃ → ℝ≥0}
    (h₂ : Game.IndistinguishableWithin (mixedTwoRealGame S) (mixedTwoUniformGame S) Within₂ ε₂)
    (h₃ : Game.IndistinguishableWithin (mixedThreeRealGame S) (mixedThreeUniformGame S)
      Within₃ ε₃) :
    Game.IndistinguishableWithin (hqcLrGame S encode decode false)
      (hqcLrGame S encode decode true)
      (WithinHqcReductionResources encode Within₂ Within₃)
      (fun κ r => 2 * (ε₂ κ r.r₂ + ε₃ κ r.r₃)) := by
  intro κ r A ⟨hw₂, hw₃⟩
  have hle := cpaAdvantage_toExplicitCoinPKE_idealCore_le (S.toPKE κ) (encode κ) (decode κ)
    (A.adv κ) (S.omegaE_eq_omegaR κ)
  have h₂' := h₂ κ r.r₂ _ hw₂
  have h₃' := h₃ κ r.r₃ _ hw₃
  change twoDQCSDAdvantage (S.toPKE κ) (encode κ) (A.adv κ) ≤ ε₂ κ r.r₂ at h₂'
  change threeDQCSDAdvantage (S.toPKE κ) (encode κ) (A.adv κ) ≤ ε₃ κ r.r₃ at h₃'
  rw [advantage_hqcLrGame_eq]
  exact hle.trans (mul_le_mul_of_nonneg_left (add_le_add h₂' h₃') zero_le)

private theorem advantage_mixedTwo_le_avg {S : HQCConcreteParams}
    (Dist : ∀ κ, SyndromeSample (S.toPKE κ).n → Game) (κ : ℕ)
    {δ₂ : Bool → ℝ≥0}
    (h₂ : ∀ b, Game.advantage (twoBranchRealGame S b Dist κ) (twoBranchUniformGame S b Dist κ) ≤
      δ₂ b) :
    Game.advantage (mixedTwoRealGame S Dist κ) (mixedTwoUniformGame S Dist κ) ≤
      (δ₂ false + δ₂ true) / 2 := by
  have hmix := Probability.CloseTo.bind_right_tsum (PMF.uniformOfFintype Bool)
    (fun b _ => Game.closeTo_iff_advantage_le.mpr (h₂ b))
  rw [Game.closeTo_iff_coe_advantage_le] at hmix
  apply ENNReal.coe_le_coe.mp
  convert hmix using 1 <;>
    norm_num [mixedTwoRealGame, mixedTwoUniformGame, mixedTwoRealLaw, mixedTwoUniformLaw,
      twoBranchRealGame, twoBranchUniformGame, PMF.bind_bind, tsum_bool,
      PMF.uniformOfFintype_apply, ENNReal.coe_div, add_div, div_eq_mul_inv, add_mul,
      mul_comm, add_comm]

private theorem advantage_mixedThree_le_avg {S : HQCConcreteParams}
    (Dist : ∀ κ, TruncatedSyndromeSample (S.toPKE κ).n (S.toPKE κ).codeLen → Game) (κ : ℕ)
    {δ₃ : Bool → ℝ≥0}
    (h₃ : ∀ b, Game.advantage (threeBranchRealGame S b Dist κ) (threeBranchUniformGame S b Dist κ) ≤
      δ₃ b) :
    Game.advantage (mixedThreeRealGame S Dist κ) (mixedThreeUniformGame S Dist κ) ≤
      (δ₃ false + δ₃ true) / 2 := by
  have hmix := Probability.CloseTo.bind_right_tsum (PMF.uniformOfFintype Bool)
    (fun b _ => Game.closeTo_iff_advantage_le.mpr (h₃ b))
  rw [Game.closeTo_iff_coe_advantage_le] at hmix
  apply ENNReal.coe_le_coe.mp
  convert hmix using 1 <;>
    norm_num [mixedThreeRealGame, mixedThreeUniformGame, mixedThreeRealLaw, mixedThreeUniformLaw,
      threeBranchRealGame, threeBranchUniformGame, PMF.bind_bind, tsum_bool,
      PMF.uniformOfFintype_apply, ENNReal.coe_div, add_div, div_eq_mul_inv, add_mul,
      mul_comm, add_comm]

/-- Conditional intermediate concrete HQC-PKE IND-CPA reduction step from **fixed-parity**
2-DQCSD-P and 3-DQCSD-PT bounds `(ε₂ b, ε₃ b)` via fair parity mixing:
`2 * ((ε₂ false + ε₂ true) / 2 + (ε₃ false + ε₃ true) / 2) = ε₂ false + ε₂ true + ε₃ false +
ε₃ true`. -/
theorem indCpa_indistinguishableWithin_of_branch_reduction_le (S : HQCConcreteParams)
    {Res₂ Res₃ : Type*}
    (encode : ∀ κ, PKEMessage (S.toPKE κ) → Codeword (S.toPKE κ))
    (decode : ∀ κ, Codeword (S.toPKE κ) → PKEMessage (S.toPKE κ))
    {Within₂ : ℕ → Res₂ → (∀ κ, SyndromeSample (S.toPKE κ).n → Game) → Prop}
    {Within₃ : ℕ → Res₃ →
      (∀ κ, TruncatedSyndromeSample (S.toPKE κ).n (S.toPKE κ).codeLen → Game) → Prop}
    {ε₂ : Bool → ℕ → Res₂ → ℝ≥0} {ε₃ : Bool → ℕ → Res₃ → ℝ≥0}
    (h₂ : ∀ b, Game.IndistinguishableWithin (twoBranchRealGame S b) (twoBranchUniformGame S b)
      Within₂ (ε₂ b))
    (h₃ : ∀ b, Game.IndistinguishableWithin (threeBranchRealGame S b) (threeBranchUniformGame S b)
      Within₃ (ε₃ b)) :
    Game.IndistinguishableWithin (hqcLrGame S encode decode false)
      (hqcLrGame S encode decode true)
      (WithinHqcReductionResources encode Within₂ Within₃)
      (fun κ r => ε₂ false κ r.r₂ + ε₂ true κ r.r₂ + (ε₃ false κ r.r₃ + ε₃ true κ r.r₃)) := by
  have hm₂ : Game.IndistinguishableWithin (mixedTwoRealGame S) (mixedTwoUniformGame S) Within₂
      (fun κ r => (ε₂ false κ r + ε₂ true κ r) / 2) :=
    fun κ r D hw => advantage_mixedTwo_le_avg D κ fun b => h₂ b κ r D hw
  have hm₃ : Game.IndistinguishableWithin (mixedThreeRealGame S) (mixedThreeUniformGame S) Within₃
      (fun κ r => (ε₃ false κ r + ε₃ true κ r) / 2) :=
    fun κ r D hw => advantage_mixedThree_le_avg D κ fun b => h₃ b κ r D hw
  refine (indCpa_indistinguishableWithin_of_reduction_le S encode decode hm₂ hm₃).mono
    fun κ r => by
    rw [mul_add, mul_div_cancel₀ _ (by norm_num), mul_div_cancel₀ _ (by norm_num)]

/-! ### 3. Deterministic noise weight bound and `PKE.Correct` bridge -/

/-- Triangle inequality for Hamming weight under Boolean-ring XOR (`x + y`). -/
theorem weight_add_le {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    weight (x + y) ≤ weight x + weight y := by
  have h := weight_add_add_two_mul_weight_mul x y
  omega

private theorem exists_mul_of_circulant_mulVec_eq_true {n : ℕ} (x y : BitString n) {i : Fin n}
    (hi : (circulant x *ᵥ y) i = true) :
    ∃ j : Fin n, x (i - j) = true ∧ y j = true := by
  by_contra h
  push Not at h
  have hzero : (circulant x *ᵥ y) i = false := by
    change ∑ j : Fin n, circulant x i j * y j = false
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.circulant_apply]
    cases hx : x (i - j) with
    | false => rfl
    | true =>
      have hy : y j = false := Bool.eq_false_iff.mpr (h j hx)
      rw [hy]
      rfl
  simp [hzero] at hi

/-- Binary cyclic convolution multiplies Hamming weights at most additively per coordinate:
`weight (circulant x *ᵥ y) ≤ weight x * weight y`. -/
theorem weight_circulant_mulVec_le {n : ℕ} (x y : BitString n) :
    weight (circulant x *ᵥ y) ≤ weight x * weight y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [weight_eq_sum_toNat]
  have : NeZero n := ⟨hn.ne'⟩
  rw [weight_eq_card_subtype, weight_eq_card_subtype, weight_eq_card_subtype, ← Fintype.card_prod]
  let f : {i : Fin n // (circulant x *ᵥ y) i = true} →
      {a : Fin n // x a = true} × {b : Fin n // y b = true} := fun i =>
    let hj := exists_mul_of_circulant_mulVec_eq_true x y i.property
    (⟨i.val - hj.choose, hj.choose_spec.1⟩, ⟨hj.choose, hj.choose_spec.2⟩)
  refine Fintype.card_le_of_injective f fun a b hab => ?_
  have h₁ : a.val - (exists_mul_of_circulant_mulVec_eq_true x y a.property).choose =
      b.val - (exists_mul_of_circulant_mulVec_eq_true x y b.property).choose :=
    congrArg (fun p => p.1.val) hab
  have h₂ : (exists_mul_of_circulant_mulVec_eq_true x y a.property).choose =
      (exists_mul_of_circulant_mulVec_eq_true x y b.property).choose :=
    congrArg (fun p => p.2.val) hab
  have h₃ : a.val = b.val := by
    rw [← sub_add_cancel a.val
        (exists_mul_of_circulant_mulVec_eq_true x y a.property).choose,
      h₁, h₂, sub_add_cancel]
  exact Subtype.ext h₃

/-- Upper bound on the complete HQC-PKE decryption-noise weight `weight (x * r₂ + r₁ * y + e)`. -/
theorem weight_pkeDecryptionNoise_le (P : PKEParams) (x y : RingWord P) (coins : PKECoins P) :
    weight (pkeDecryptionNoise P x y coins) ≤
      weight x * weight coins.r2 + weight coins.r1 * weight y + weight coins.e := by
  rw [pkeDecryptionNoise]
  exact (weight_add_le _ _).trans <| Nat.add_le_add
    ((weight_add_le _ _).trans <|
      Nat.add_le_add (weight_circulant_mulVec_le _ _) (weight_circulant_mulVec_le _ _))
    le_rfl

/-- **Deterministic bounded-error PKE correctness:** whenever `2 * ω * ωᵣ + ωₑ ≤ Δ` and the
underlying encoder/decoder corrects up to `Δ` errors, `(toExplicitCoinPKE P encode decode).toPKE`
is `PKE.Correct`. -/
theorem pkeCorrect_of_weight_bound (P : PKEParams) (encode : PKEMessage P → Codeword P)
    (decode : Codeword P → PKEMessage P) (hcorrect : DecoderCorrects P encode decode)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta) :
    (toExplicitCoinPKE P encode decode).toPKE.Correct := by
  intro keys hkeys m ct hct
  obtain ⟨h, x, y, hx, hy, rfl⟩ := pkeKeyGen_support P hkeys
  simp only [toExplicitCoinPKE, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    at hct
  obtain ⟨coins, hcoins, rfl⟩ := hct
  obtain ⟨hr2, he, hr1⟩ := pkeSampleCoins_support P hcoins
  refine congrArg some
    (pkeDecrypt_encrypt_eq_of_weight_le P encode decode hcorrect h x y m coins ?_)
  have hnoise := (weight_truncate_le P _).trans (weight_pkeDecryptionNoise_le P x y coins)
  rw [hx, hy, hr2, hr1, he] at hnoise
  have hmul : P.omega * P.omegaR + P.omegaR * P.omega + P.omegaE =
      2 * P.omega * P.omegaR + P.omegaE := by ring
  omega

/-! ### 4. Concrete sharpness and boundary refutations -/

private theorem eval_cpaExperiment_pure_of_forall {P : PKEParams}
    {encode : PKEMessage P → Codeword P} {decode : Codeword P → PKEMessage P}
    {State : Type} (A : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State)
    (bit : Bool) (out : Bool)
    (hsupp : ∀ keys ∈ (ProbComp.eval (pkeKeyGen P)).support,
      ∀ ch ∈ (ProbComp.eval (A.choose keys.1)).support,
      ∀ coins ∈ (ProbComp.eval (pkeSampleCoins P)).support,
        ProbComp.eval (A.guess ch.2 (pkeEncrypt P encode keys.1 (ch.1.select bit) coins)) =
          PMF.pure out) :
    ProbComp.eval ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment
      (fun _ _ _ => true) A bit) = PMF.pure out := by
  simp only [PKE.cpaExperiment, toExplicitCoinPKE, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
    lrExperiment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    ↓reduceIte]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ch hch => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun coins hcoins => ?_
  exact hsupp keys hkeys ch hch coins hcoins

private theorem cpaAdvantage_eq_one_of_recover {P : PKEParams}
    {encode : PKEMessage P → Codeword P} {decode : Codeword P → PKEMessage P}
    {State : Type} (A : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool State)
    (h0 : ProbComp.eval ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment
      (fun _ _ _ => true) A false) = PMF.pure false)
    (h1 : ProbComp.eval ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment
      (fun _ _ _ => true) A true) = PMF.pure true) :
    (toExplicitCoinPKE P encode decode).cpaAdvantage A = 1 := by
  rw [ExplicitCoinPKE.cpaAdvantage, Experiment.advantage, h0, h1,
    Game.advantage_pure_of_ne (by decide)]

/-- Witness extractor for `witnessRecoveryAdversary`: returns a valid `y` explaining `pk` when one
exists, and `0` otherwise. -/
@[expose] noncomputable def witnessKey (P : PKEParams) (pk : PKEPublicKey P) : PKESecretKey P :=
  @dite _ (∃ x y : RingWord P,
      weight x = P.omega ∧ weight y = P.omega ∧ expandedPublicKey P pk.h x y = pk)
    (Classical.propDecidable _) (fun h => h.choose_spec.choose) (fun _ => 0)

private theorem witnessKey_spec (P : PKEParams) (pk : PKEPublicKey P)
    (hex : ∃ x y : RingWord P,
      weight x = P.omega ∧ weight y = P.omega ∧ expandedPublicKey P pk.h x y = pk) :
    ∃ x' : RingWord P, weight x' = P.omega ∧ weight (witnessKey P pk) = P.omega ∧
      expandedPublicKey P pk.h x' (witnessKey P pk) = pk := by
  have h := hex.choose_spec.choose_spec
  refine ⟨hex.choose, h.1, ?_⟩
  rw [witnessKey, dite_eq_left_of_eq_true (eq_true hex)]
  exact h.2

/-- Unbounded two-stage witness-recovery adversary: extracts any valid fixed-weight `(x', y')`
explaining `pk` (or `y' = 0` on malformed keys) and decrypts the challenge ciphertext with
`pkeDecrypt`. -/
@[expose] noncomputable def witnessRecoveryAdversary (P : PKEParams)
    (decode : Codeword P → PKEMessage P) (m₀ m₁ : PKEMessage P) :
    TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
      (PKECiphertext P) Bool (PKESecretKey P) where
  choose pk := pure (⟨m₀, m₁⟩, witnessKey P pk)
  guess y' ct := pure (decide (pkeDecrypt P decode y' ct = m₁))

/-- **Exact `1` unbounded-adversary break:** whenever `2 * ω * ωᵣ + ωₑ ≤ Δ`, `DecoderCorrects`,
and `m₀ ≠ m₁`, `witnessRecoveryAdversary` wins `toExplicitCoinPKE.cpaAdvantage` with exact
advantage `1`. -/
theorem cpaAdvantage_witnessRecoveryAdversary_eq_one (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta)
    {m₀ m₁ : PKEMessage P} (hne : m₀ ≠ m₁) :
    (toExplicitCoinPKE P encode decode).cpaAdvantage
      (witnessRecoveryAdversary P decode m₀ m₁) = 1 := by
  have hdec : ∀ bit,
      ProbComp.eval ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment
        (fun _ _ _ => true) (witnessRecoveryAdversary P decode m₀ m₁) bit) =
        PMF.pure bit := fun bit => by
    refine eval_cpaExperiment_pure_of_forall _ bit bit fun keys hkeys ch hch coins hcoins => ?_
    obtain ⟨h, x, y, hx, hy, rfl⟩ := pkeKeyGen_support P hkeys
    simp only [witnessRecoveryAdversary, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hch
    subst hch
    obtain ⟨x', hx', hy', hpk'⟩ :=
      witnessKey_spec P (expandedPublicKey P h x y) ⟨x, y, hx, hy, rfl⟩
    obtain ⟨hr2, he, hr1⟩ := pkeSampleCoins_support P hcoins
    have hnoise : weight (truncate P
        (pkeDecryptionNoise P x' (witnessKey P (expandedPublicKey P h x y)) coins)) ≤
        2 * P.omega * P.omegaR + P.omegaE := by
      calc weight (truncate P
            (pkeDecryptionNoise P x' (witnessKey P (expandedPublicKey P h x y)) coins))
          ≤ weight (pkeDecryptionNoise P x' (witnessKey P (expandedPublicKey P h x y)) coins) :=
            weight_truncate_le P _
        _ ≤ weight x' * weight coins.r2 +
              weight coins.r1 * weight (witnessKey P (expandedPublicKey P h x y)) +
              weight coins.e :=
            weight_pkeDecryptionNoise_le P _ _ _
        _ = 2 * P.omega * P.omegaR + P.omegaE := by
            rw [hx', hy', hr2, hr1, he]
            ring
    have henc : pkeDecrypt P decode (witnessKey P (expandedPublicKey P h x y))
        (pkeEncrypt P encode (expandedPublicKey P h x y)
          ((MessagePair.mk m₀ m₁).select bit) coins) =
        (MessagePair.mk m₀ m₁).select bit := by
      have hct : pkeEncrypt P encode (expandedPublicKey P h x y)
            ((MessagePair.mk m₀ m₁).select bit) coins =
          pkeEncrypt P encode
            (expandedPublicKey P (expandedPublicKey P h x y).h x'
              (witnessKey P (expandedPublicKey P h x y)))
            ((MessagePair.mk m₀ m₁).select bit) coins :=
        congrArg (fun k => pkeEncrypt P encode k ((MessagePair.mk m₀ m₁).select bit) coins)
          hpk'.symm
      rw [hct]
      exact pkeDecrypt_encrypt_eq_of_weight_le P encode decode hcorrect _ _ _ _ coins
        (hnoise.trans hΔ)
    cases bit <;> simp only [MessagePair.select_false, MessagePair.select_true] at henc
    · simp [witnessRecoveryAdversary, henc, hne]
    · simp [witnessRecoveryAdversary, henc]
  exact cpaAdvantage_eq_one_of_recover _ (hdec false) (hdec true)

/-- Concrete `witnessRecoveryAdversary` achieves exact `indCpaAdvantage = 1 / 2`. -/
theorem indCpaAdvantage_witnessRecoveryAdversary_eq_half (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta)
    {m₀ m₁ : PKEMessage P} (hne : m₀ ≠ m₁) :
    indCpaAdvantage P encode (witnessRecoveryAdversary P decode m₀ m₁) = 2⁻¹ := by
  have h := cpaAdvantage_witnessRecoveryAdversary_eq_one P encode decode hcorrect hΔ hne
  rw [cpaAdvantage_toExplicitCoinPKE_eq_two_mul_indCpaAdvantage] at h
  have h' : (2 : ℝ≥0) * indCpaAdvantage P encode (witnessRecoveryAdversary P decode m₀ m₁) = 1 := h
  calc indCpaAdvantage P encode (witnessRecoveryAdversary P decode m₀ m₁)
      = 2⁻¹ * (2 * indCpaAdvantage P encode (witnessRecoveryAdversary P decode m₀ m₁)) := by
          ring
    _ = 2⁻¹ := by rw [h', mul_one]

/-- Scheduled witness-recovery family refuting any unconditional `Game.IndistinguishableWithin`
bound on `hqcLrGame` with `ε κ r < 1`. -/
theorem not_hqcLr_indistinguishableWithin_of_witnessRecovery (S : HQCConcreteParams)
    {Resource : Type*} {Within : ℕ → Resource → HqcTwoStageFamily S → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (encode : ∀ κ, PKEMessage (S.toPKE κ) → Codeword (S.toPKE κ))
    (decode : ∀ κ, Codeword (S.toPKE κ) → PKEMessage (S.toPKE κ))
    (m₀ m₁ : ∀ κ, PKEMessage (S.toPKE κ))
    (κ : ℕ) (r : Resource)
    (hcorrect : DecoderCorrects (S.toPKE κ) (encode κ) (decode κ))
    (hΔ : 2 * (S.toPKE κ).omega * (S.toPKE κ).omegaR + (S.toPKE κ).omegaE ≤ (S.toPKE κ).delta)
    (hne : m₀ κ ≠ m₁ κ) (hε : ε κ r < 1)
    (hw : Within κ r ⟨fun j => PKESecretKey (S.toPKE j),
      fun j => witnessRecoveryAdversary (S.toPKE j) (decode j) (m₀ j) (m₁ j)⟩) :
    ¬ Game.IndistinguishableWithin (hqcLrGame S encode decode false)
        (hqcLrGame S encode decode true) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r _ hw ?_
  rw [advantage_hqcLrGame_eq,
    cpaAdvantage_witnessRecoveryAdversary_eq_one (S.toPKE κ) (encode κ) (decode κ)
      hcorrect hΔ hne]
  exact hε

/-- Trivial zero-search adversary exploiting `P.omegaR = 0` (`r₁ = r₂ = 0`, so `ct.v = encode m +
truncate P e`): ignores `pk` and decodes `ct.v` directly. -/
@[expose] def zeroMaskAdversary (P : PKEParams) (decode : Codeword P → PKEMessage P)
    (m₀ m₁ : PKEMessage P) :
    TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P)) (PKECiphertext P) Bool Unit where
  choose _ := pure (⟨m₀, m₁⟩, ())
  guess _ ct := pure (decide (decode ct.v = m₁))

/-- **Zero encryption-weight (`ωᵣ = 0`) break:** when `P.omegaR = 0`, `P.omegaE ≤ P.delta`,
`DecoderCorrects`, and `m₀ ≠ m₁`, `zeroMaskAdversary` achieves exact `cpaAdvantage = 1`. -/
theorem cpaAdvantage_zeroMaskAdversary_eq_one (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hR : P.omegaR = 0) (hΔ : P.omegaE ≤ P.delta)
    {m₀ m₁ : PKEMessage P} (hne : m₀ ≠ m₁) :
    (toExplicitCoinPKE P encode decode).cpaAdvantage (zeroMaskAdversary P decode m₀ m₁) = 1 := by
  have hdec : ∀ bit,
      ProbComp.eval ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment
        (fun _ _ _ => true) (zeroMaskAdversary P decode m₀ m₁) bit) =
        PMF.pure bit := fun bit => by
    refine eval_cpaExperiment_pure_of_forall _ bit bit fun keys _ ch hch coins hcoins => ?_
    have hch' : ch = (⟨m₀, m₁⟩, ()) := by simpa [zeroMaskAdversary] using hch
    subst hch'
    obtain ⟨hr2, he, _⟩ := pkeSampleCoins_support P hcoins
    have hr2_zero : coins.r2 = 0 := by
      simpa only [weight_eq_hammingNorm, hammingNorm_eq_zero] using hr2.trans hR
    have hctv : decode (pkeEncrypt P encode keys.1
        ((MessagePair.mk m₀ m₁).select bit) coins).v =
        (MessagePair.mk m₀ m₁).select bit := by
      simp only [pkeEncrypt, hr2_zero, mulVec_zero, zero_add]
      exact hcorrect _ _ ((weight_truncate_le P coins.e).trans (he ▸ hΔ))
    cases bit <;> simp only [MessagePair.select_false, MessagePair.select_true] at hctv
    · simp [zeroMaskAdversary, hctv, hne]
    · simp [zeroMaskAdversary, hctv]
  exact cpaAdvantage_eq_one_of_recover _ (hdec false) (hdec true)

/-- Zero-search adversary exploiting `P.omega = 0` (`y = 0`): decrypts `ct` with the constant key
`0 : PKESecretKey P`. -/
@[expose] def zeroSecretAdversary (P : PKEParams) (decode : Codeword P → PKEMessage P)
    (m₀ m₁ : PKEMessage P) :
    TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P)) (PKECiphertext P) Bool Unit where
  choose _ := pure (⟨m₀, m₁⟩, ())
  guess _ ct := pure (decide (pkeDecrypt P decode 0 ct = m₁))

/-- **Zero secret-weight (`ω = 0`) break:** when `P.omega = 0`, `P.omegaE ≤ P.delta`,
`DecoderCorrects`, and `m₀ ≠ m₁`, `zeroSecretAdversary` achieves exact `cpaAdvantage = 1`. -/
theorem cpaAdvantage_zeroSecretAdversary_eq_one (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hω : P.omega = 0) (hΔ : P.omegaE ≤ P.delta)
    {m₀ m₁ : PKEMessage P} (hne : m₀ ≠ m₁) :
    (toExplicitCoinPKE P encode decode).cpaAdvantage (zeroSecretAdversary P decode m₀ m₁) = 1 := by
  have hdec : ∀ bit,
      ProbComp.eval ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment
        (fun _ _ _ => true) (zeroSecretAdversary P decode m₀ m₁) bit) =
        PMF.pure bit := fun bit => by
    refine eval_cpaExperiment_pure_of_forall _ bit bit fun keys hkeys ch hch coins hcoins => ?_
    have hch' : ch = (⟨m₀, m₁⟩, ()) := by simpa [zeroSecretAdversary] using hch
    subst hch'
    obtain ⟨h, x, y, hx, hy, rfl⟩ := pkeKeyGen_support P hkeys
    have hx0 : x = 0 := by
      simpa only [weight_eq_hammingNorm, hammingNorm_eq_zero] using hx.trans hω
    have hy0 : y = 0 := by
      simpa only [weight_eq_hammingNorm, hammingNorm_eq_zero] using hy.trans hω
    obtain ⟨_, he, _⟩ := pkeSampleCoins_support P hcoins
    have hnoise : weight (truncate P (pkeDecryptionNoise P x y coins)) ≤ P.omegaE := by
      have h₁ := (weight_truncate_le P _).trans (weight_pkeDecryptionNoise_le P x y coins)
      simpa [hx0, hy0, he, weight_eq_hammingNorm] using h₁
    have henc := pkeDecrypt_encrypt_eq_of_weight_le P encode decode hcorrect h x y
      ((MessagePair.mk m₀ m₁).select bit) coins (hnoise.trans hΔ)
    have henc' : pkeDecrypt P decode 0
        (pkeEncrypt P encode (expandedPublicKey P h x y)
          ((MessagePair.mk m₀ m₁).select bit) coins) =
        (MessagePair.mk m₀ m₁).select bit := by
      simpa only [hy0] using henc
    cases bit <;> simp only [MessagePair.select_false, MessagePair.select_true] at henc'
    · simp [zeroSecretAdversary, henc', hne]
    · simp [zeroSecretAdversary, henc']
  exact cpaAdvantage_eq_one_of_recover _ (hdec false) (hdec true)

/-! ### 5. Full-weight native-quantum fair-mixture refutations and zero-codeLen boundary -/

/-- Native uniform quantum circuit family XORing classical challenge bits `j₀`, `j₁`, `j₂` into
the single measured output wire via three CNOTs onto a fresh zero ancilla swapped into wire `0`. -/
abbrev parity3Description (j₀ j₁ j₂ n ℓ : ℕ) : OracleCircuitDescription :=
  let off := 2 * n + 1
  let out := off + ℓ + max j₀ (max j₁ j₂) + 1
  { width := out + 1
    queryWidth := 0
    responseWidth := 0
    quantumInputWidth := 0
    outputWidth := 1
    instructions :=
      (([({ isHadamard := false, target := out, controls := [off + j₀] } : GateCode),
          { isHadamard := false, target := out, controls := [off + j₁] },
          { isHadamard := false, target := out, controls := [off + j₂] }] ++
        GateCode.swapCodes out).map fun g : GateCode => ⟨false, g⟩).map OracleGateCode.gate }

/-- The 3-bit XOR description generator is uniform polynomial-time computable. -/
theorem polyTime_parity3Description (j₀ j₁ j₂ : ℕ) : ComputableInPolyTime
    (fun s : OracleInputSize =>
      parity3Description j₀ j₁ j₂ s.securityParameter s.classicalInputLength)
    encOracleInputSize encOracleCircuitDescription := by
  dsimp only [parity3Description, GateCode.swapCodes, GateCode.swapWireCodes, List.append,
    List.map]
  fun_prop

/-- Every generated `parity3Description` circuit is well formed. -/
theorem wellFormed_parity3Description (j₀ j₁ j₂ n ℓ : ℕ) :
    (parity3Description j₀ j₁ j₂ n ℓ).WellFormed ⟨n, ℓ⟩ := by
  dsimp only [parity3Description]
  have hm₀ : j₀ ≤ max j₀ (max j₁ j₂) := le_max_left ..
  have hm₁ : j₁ ≤ max j₀ (max j₁ j₂) := (le_max_left ..).trans (le_max_right ..)
  have hm₂ : j₂ ≤ max j₀ (max j₁ j₂) := (le_max_right ..).trans (le_max_right ..)
  refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩
  intro instr hinstr
  dsimp only at hinstr
  simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hinstr
  obtain ⟨⟨b, g⟩, hg, rfl⟩ := hinstr
  obtain ⟨g', hg', hgb⟩ := hg
  have hb : b = false := (congrArg PhaseGateCode.isPhase hgb).symm
  have hgg' : g = g' := (congrArg PhaseGateCode.gate hgb).symm
  subst hb
  subst hgg'
  dsimp only
  rcases hg' with (rfl | rfl | rfl) | hg'
  · exact GateCode.wellFormed_cnot (by omega) (by omega) (by omega)
  · exact GateCode.wellFormed_cnot (by omega) (by omega) (by omega)
  · exact GateCode.wellFormed_cnot (by omega) (by omega) (by omega)
  · exact (GateCode.isClassical_swapCodes (N := 2 * n + 1 + ℓ + max j₀ (max j₁ j₂) + 1 + 1)
      (by omega) (by omega) g hg').2

/-- Uniform native quantum circuit family computing `(x.getD j₀ false) ^^ (x.getD j₁ false) ^^
(x.getD j₂ false)`. -/
abbrev parity3Family (j₀ j₁ j₂ : ℕ) : UniformOracleCircuitFamily :=
  ⟨parity3Description j₀ j₁ j₂, polyTime_parity3Description j₀ j₁ j₂,
    wellFormed_parity3Description j₀ j₁ j₂⟩

private theorem readBit_encProd_unary_bits {m : ℕ} (n : ℕ) (x : List Bool) {j : ℕ}
    (hj : j ≤ m) :
    readBit (inputState ((2 * n + 1) + x.length + m + 2) (encProd encUnary encBits (n, x)))
      (2 * n + 1 + j) = x.getD j false := by
  rw [readBit_inputState (by simp [encProd_apply, encUnary_apply, encBits_apply]; omega)]
  simp only [encProd_apply, encUnary_apply, encBits_apply, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [length_delimit])]
  simp [length_delimit]

/-- The native test of `parity3Family j₀ j₁ j₂` returns the 3-bit XOR of positions `j₀, j₁, j₂`. -/
theorem test_parity3Family (j₀ j₁ j₂ n : ℕ) (x : List Bool) :
    NativeQuantum.test (parity3Family j₀ j₁ j₂) n x =
      PMF.pure ((x.getD j₀ false) ^^ (x.getD j₁ false) ^^ (x.getD j₂ false)) := by
  let off := 2 * n + 1
  let out := off + x.length + max j₀ (max j₁ j₂) + 1
  let cnots : List GateCode :=
    [⟨false, out, [off + j₀]⟩, ⟨false, out, [off + j₁]⟩, ⟨false, out, [off + j₂]⟩]
  let gs := cnots ++ GateCode.swapCodes out
  have hm₀ : j₀ ≤ max j₀ (max j₁ j₂) := le_max_left ..
  have hm₁ : j₁ ≤ max j₀ (max j₁ j₂) := (le_max_left ..).trans (le_max_right ..)
  have hm₂ : j₂ ≤ max j₀ (max j₁ j₂) := (le_max_right ..).trans (le_max_right ..)
  have hcnots : GateCode.IsClassical (out + 1) cnots := by
    intro g hg
    simp only [cnots, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      exact ⟨rfl, GateCode.wellFormed_cnot (by omega) (by omega) (by omega)⟩
  have hcodes : GateCode.IsClassical (out + 1) gs :=
    GateCode.IsClassical.append.mpr
      ⟨hcnots, GateCode.isClassical_swapCodes (by omega) (by omega)⟩
  have hrun (H : (Fin 0 → Bool) → Fin 0 → Bool) :
      (parity3Family j₀ j₁ j₂).run n x H (ket Fin.elim0) =
        ket (GateCode.classicalRun gs
          (inputState (out + 1) (encProd encUnary encBits (n, x)))) := by
    rw [UniformOracleCircuitFamily.run_apply, OracleCircuit.toCircuit_map_gate,
      Circuit.ofPhaseCodes_map, UniformOracleCircuitFamily.initialState_ket]
    simp only [List.ofFn_zero, List.append_nil]
    exact Circuit.eval_ofCodes_ket hcodes _
  rw [NativeQuantum.test_eq,
    show (fun _ : Fin 0 => false) = Fin.elim0 from Subsingleton.elim _ _,
    UniformOracleCircuitFamily.output_eq]
  simp only [hrun, measureOut_ket, PMF.pure_map]
  refine congrArg PMF.pure ?_
  let s₀ := inputState (out + 1) (encProd encUnary encBits (n, x))
  let s₁ := GateCode.classicalRun cnots s₀
  let y := GateCode.classicalRun gs s₀
  change [y ⟨0, by omega⟩].headD false = _
  rw [List.headD_cons, ← readBit_of_lt y (by omega),
    show y = GateCode.classicalRun (GateCode.swapCodes out) s₁ from
      GateCode.classicalRun_append _ _ _,
    GateCode.readBit_classicalRun_swapCodes (by omega) (by omega)]
  have hout0 : readBit s₀ out = false := readBit_inputState_of_le (by
    simp only [encProd_apply, encUnary_apply, encBits_apply, List.length_append, length_delimit,
      List.length_replicate]
    omega)
  have hj₀ : readBit s₀ (off + j₀) = x.getD j₀ false := by
    simpa [s₀, off, out, Nat.add_assoc] using readBit_encProd_unary_bits n x hm₀
  have hj₁ : readBit s₀ (off + j₁) = x.getD j₁ false := by
    simpa [s₀, off, out, Nat.add_assoc] using readBit_encProd_unary_bits n x hm₁
  have hj₂ : readBit s₀ (off + j₂) = x.getD j₂ false := by
    simpa [s₀, off, out, Nat.add_assoc] using readBit_encProd_unary_bits n x hm₂
  simp [s₁, cnots, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, show out < out + 1 by omega,
    show off + j₁ ≠ out by omega, show off + j₂ ≠ out by omega, hout0, hj₀, hj₁, hj₂]

/-- Scheduled full-weight HQC parameters (`n = 2, ω = ωᵣ = ωₑ = 2, ℓ = 1`) breaking even the
fair parity-mixture native-quantum DQCSD assumptions. -/
@[expose] def fullWeightHQCParams : HQCConcreteParams where
  toPKE _ :=
    { n := 2, k := 1, ell := 1, omega := 2, omegaR := 2, omegaE := 2, delta := 0
      ell_le_n := by decide, omega_le_n := by decide,
      omegaR_le_n := by decide, omegaE_le_n := by decide }
  n_pos _ := by decide
  omega_pos _ := by decide
  omegaR_pos _ := by decide
  omegaE_eq_omegaR _ := rfl
  ell_pos _ := by decide
  ell_lt_n _ := by decide

private theorem syndrome_fullWeight_two_apply_zero {h x y : BitString 2}
    (hx : weight x = 2) (hy : weight y = 2) :
    (h 0 ^^ h 1 ^^ syndrome h x y 0) = true := by
  revert h x y
  decide

private theorem distinguishingGame_parity3_eq_map (X : ℕ → PMF (List Bool))
    (j₀ j₁ j₂ κ : ℕ) :
    NativeQuantum.distinguishingGame X (parity3Family j₀ j₁ j₂) κ =
      (X κ).map fun w => (w.getD j₀ false) ^^ (w.getD j₁ false) ^^ (w.getD j₂ false) := by
  rw [NativeQuantum.distinguishingGame_eq_bind,
    show NativeQuantum.test (parity3Family j₀ j₁ j₂) κ =
      fun w => PMF.pure ((w.getD j₀ false) ^^ (w.getD j₁ false) ^^ (w.getD j₂ false))
      from funext (test_parity3Family j₀ j₁ j₂ κ)]
  exact PMF.bind_pure_comp _ _

private theorem advantage_pure_true_uniformBool :
    Game.advantage (PMF.pure true) (PMF.uniformOfFintype Bool) = 2⁻¹ := by
  rw [Game.advantage_pure_true_left]
  simp [Game.failProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]

private theorem map_uniformParity_two_apply_zero (b : Bool) :
    (uniformParity 2 b).map (fun word => word 0) = PMF.uniformOfFintype Bool := by
  rw [uniformParity_eq_map b 1, PMF.map_comp]
  change (PMF.uniformOfFintype (BitString 1)).map (fun word => word 0) = _
  rw [← Probability.PMF.pi_uniformOfFintype, Probability.PMF.pi_map_eval]

private theorem toWord_two_xor (s : SyndromeSample 2) :
    (s.toWord.getD 0 false ^^ s.toWord.getD 1 false ^^ s.toWord.getD 2 false) =
      (s.publicBlock 0 ^^ s.publicBlock 1 ^^ s.value 0) := by
  simp only [SyndromeSample.toWord, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [Fin.append, Fin.addCases]

private theorem toWord_three_xor (s : TruncatedSyndromeSample 2 1) :
    (s.toWord.getD 0 false ^^ s.toWord.getD 1 false ^^ s.toWord.getD 4 false) =
      (s.firstBlock 0 ^^ s.firstBlock 1 ^^ s.firstValue 0) := by
  simp only [TruncatedSyndromeSample.toWord, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [Fin.append, Fin.addCases]

private theorem distinguishingGame_mixedTwoReal_fullWeight (κ : ℕ) :
    NativeQuantum.distinguishingGame (mixedTwoRealEnsemble fullWeightHQCParams)
        (parity3Family 0 1 2) κ =
      PMF.pure true := by
  rw [distinguishingGame_parity3_eq_map, mixedTwoRealEnsemble, PMF.map_comp]
  dsimp only [fullWeightHQCParams]
  refine Probability.PMF.map_eq_pure_iff.mpr fun sample hs => ?_
  supp_cases hs [mixedTwoRealLaw, realSyndromeLaw] with ⟨_, _, _, x, hx, y, hy, rfl⟩
  dsimp only [Function.comp_def]
  rw [toWord_two_xor]
  exact syndrome_fullWeight_two_apply_zero
    (mem_weightLayer.mp ((PMF.mem_support_uniformOfFinset_iff _ x).mp hx))
    (mem_weightLayer.mp ((PMF.mem_support_uniformOfFinset_iff _ y).mp hy))

private theorem bind_uniformParity_two_xor_eq_uniform (b₁ : Bool) :
    ((uniformParity 2 b₁).bind fun h =>
      (uniformParity 2 (syndromeParity 2 b₁)).bind fun v =>
        PMF.pure (h 0 ^^ h 1 ^^ v 0)) = PMF.uniformOfFintype Bool := by
  rw [show syndromeParity 2 b₁ = false from by cases b₁ <;> rfl]
  have hv : (uniformParity 2 false).map (fun v => v 0) = PMF.uniformOfFintype Bool :=
    map_uniformParity_two_apply_zero false
  calc ((uniformParity 2 b₁).bind fun h =>
          (uniformParity 2 false).bind fun v => PMF.pure (h 0 ^^ h 1 ^^ v 0))
      = (uniformParity 2 b₁).bind fun h =>
          ((uniformParity 2 false).map (fun v => v 0)).map (fun b => h 0 ^^ h 1 ^^ b) := by
        refine congrArg (uniformParity 2 b₁).bind (funext fun h => ?_)
        simp only [PMF.map_comp]
        rfl
    _ = (uniformParity 2 b₁).bind fun _ => PMF.uniformOfFintype Bool := by
        refine congrArg (uniformParity 2 b₁).bind (funext fun h => ?_)
        rw [hv]
        ext x
        cases hx : h 0 ^^ h 1 <;> cases x <;>
          simp [PMF.map_apply, PMF.uniformOfFintype_apply]
    _ = PMF.uniformOfFintype Bool := PMF.bind_const _ _

private theorem distinguishingGame_mixedTwoUniform_fullWeight (κ : ℕ) :
    NativeQuantum.distinguishingGame (mixedTwoUniformEnsemble fullWeightHQCParams)
        (parity3Family 0 1 2) κ =
      PMF.uniformOfFintype Bool := by
  rw [distinguishingGame_parity3_eq_map, mixedTwoUniformEnsemble, PMF.map_comp]
  dsimp only [fullWeightHQCParams]
  rw [show (fun w : List Bool => w.getD 0 false ^^ w.getD 1 false ^^ w.getD 2 false) ∘
      SyndromeSample.toWord = fun s : SyndromeSample 2 =>
      s.publicBlock 0 ^^ s.publicBlock 1 ^^ s.value 0 from funext toWord_two_xor]
  simp only [mixedTwoUniformLaw, uniformSyndromeLaw, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
    bind_uniformParity_two_xor_eq_uniform, PMF.bind_const]

/-- **Fair-mixture native-quantum 2-DQCSD-P refutation (`advantage = 1 / 2`):** even after mixing
`b₁` uniformly over `Bool`, `parity3Family 0 1 2` breaks `mixedTwoRealEnsemble` vs.
`mixedTwoUniformEnsemble` at `fullWeightHQCParams`. -/
theorem not_nativeQuantum_mixedTwo_computationallyIndistinguishable_fullWeight :
    ¬ NativeQuantum.ComputationallyIndistinguishable
        (mixedTwoRealEnsemble fullWeightHQCParams)
        (mixedTwoUniformEnsemble fullWeightHQCParams) := by
  intro h
  refine not_negligible_const (c := 2⁻¹) (by norm_num)
    ((NativeQuantum.computationallyIndistinguishable_iff.mp h (parity3Family 0 1 2)).congr
      fun κ => ?_)
  rw [distinguishingGame_mixedTwoReal_fullWeight, distinguishingGame_mixedTwoUniform_fullWeight,
    advantage_pure_true_uniformBool]

/-- The concrete fair-mixture 2-DQCSD-P form fails too for any bound negligible along polynomial
circuit-resource schedules. -/
theorem not_nativeQuantum_mixedTwo_indistinguishableWithin_fullWeight
    {ε : ℕ → OracleCircuit.Resources → ℝ≥0}
    (hε : ∀ qubits gates queries descriptionBits : ℕ → ℕ,
      PolynomiallyBounded qubits → PolynomiallyBounded gates → PolynomiallyBounded queries →
      PolynomiallyBounded descriptionBits →
      Negligible (fun κ => ε κ ⟨qubits κ, gates κ, queries κ, descriptionBits κ⟩)) :
    ¬ NativeQuantum.IndistinguishableWithin
        (mixedTwoRealEnsemble fullWeightHQCParams)
        (mixedTwoUniformEnsemble fullWeightHQCParams)
        (twoWordLength fullWeightHQCParams.toTwoParams) ε := fun h =>
  not_nativeQuantum_mixedTwo_computationallyIndistinguishable_fullWeight <|
    NativeQuantum.ComputationallyIndistinguishable.of_within h
      (supportsLength_mixedTwoRealEnsemble fullWeightHQCParams)
      (supportsLength_mixedTwoUniformEnsemble fullWeightHQCParams)
      (by change PolynomiallyBounded fun _ => 2 * 2; fun_prop) hε

private theorem distinguishingGame_mixedThreeReal_fullWeight (κ : ℕ) :
    NativeQuantum.distinguishingGame (mixedThreeRealEnsemble fullWeightHQCParams)
        (parity3Family 0 1 4) κ =
      PMF.pure true := by
  rw [distinguishingGame_parity3_eq_map, mixedThreeRealEnsemble, PMF.map_comp]
  dsimp only [fullWeightHQCParams, PKEParams.codeLen]
  refine Probability.PMF.map_eq_pure_iff.mpr fun sample hs => ?_
  supp_cases hs [mixedThreeRealLaw, realTruncatedSyndromeLaw] with
    ⟨_, _, _, _, _, x, hx, _, _, hrest⟩
  obtain ⟨z, hz, rfl⟩ := hrest
  dsimp only [Function.comp_def]
  rw [toWord_three_xor]
  exact syndrome_fullWeight_two_apply_zero
    (mem_weightLayer.mp ((PMF.mem_support_uniformOfFinset_iff _ x).mp hx))
    (mem_weightLayer.mp ((PMF.mem_support_uniformOfFinset_iff _ z).mp hz))

private theorem distinguishingGame_mixedThreeUniform_fullWeight (κ : ℕ) :
    NativeQuantum.distinguishingGame (mixedThreeUniformEnsemble fullWeightHQCParams)
        (parity3Family 0 1 4) κ =
      PMF.uniformOfFintype Bool := by
  rw [distinguishingGame_parity3_eq_map, mixedThreeUniformEnsemble, PMF.map_comp]
  dsimp only [fullWeightHQCParams, PKEParams.codeLen]
  rw [show (fun w : List Bool => w.getD 0 false ^^ w.getD 1 false ^^ w.getD 4 false) ∘
      TruncatedSyndromeSample.toWord = fun s : TruncatedSyndromeSample 2 1 =>
      s.firstBlock 0 ^^ s.firstBlock 1 ^^ s.firstValue 0 from funext toWord_three_xor]
  simp only [mixedThreeUniformLaw, uniformTruncatedSyndromeLaw, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, PMF.bind_const,
    bind_uniformParity_two_xor_eq_uniform]

/-- **Fair-mixture native-quantum 3-DQCSD-PT refutation (`advantage = 1 / 2`):** even after
mixing `b₁` uniformly over `Bool`, `parity3Family 0 1 4` breaks `mixedThreeRealEnsemble` vs.
`mixedThreeUniformEnsemble` at `fullWeightHQCParams`. -/
theorem not_nativeQuantum_mixedThree_computationallyIndistinguishable_fullWeight :
    ¬ NativeQuantum.ComputationallyIndistinguishable
        (mixedThreeRealEnsemble fullWeightHQCParams)
        (mixedThreeUniformEnsemble fullWeightHQCParams) := by
  intro h
  refine not_negligible_const (c := 2⁻¹) (by norm_num)
    ((NativeQuantum.computationallyIndistinguishable_iff.mp h (parity3Family 0 1 4)).congr
      fun κ => ?_)
  rw [distinguishingGame_mixedThreeReal_fullWeight,
    distinguishingGame_mixedThreeUniform_fullWeight, advantage_pure_true_uniformBool]

/-- The concrete fair-mixture 3-DQCSD-PT form fails too for any bound negligible along polynomial
circuit-resource schedules. -/
theorem not_nativeQuantum_mixedThree_indistinguishableWithin_fullWeight
    {ε : ℕ → OracleCircuit.Resources → ℝ≥0}
    (hε : ∀ qubits gates queries descriptionBits : ℕ → ℕ,
      PolynomiallyBounded qubits → PolynomiallyBounded gates → PolynomiallyBounded queries →
      PolynomiallyBounded descriptionBits →
      Negligible (fun κ => ε κ ⟨qubits κ, gates κ, queries κ, descriptionBits κ⟩)) :
    ¬ NativeQuantum.IndistinguishableWithin
        (mixedThreeRealEnsemble fullWeightHQCParams)
        (mixedThreeUniformEnsemble fullWeightHQCParams)
        (threeWordLength fullWeightHQCParams.toThreeParams) ε := fun h =>
  not_nativeQuantum_mixedThree_computationallyIndistinguishable_fullWeight <|
    NativeQuantum.ComputationallyIndistinguishable.of_within h
      (supportsLength_mixedThreeRealEnsemble fullWeightHQCParams)
      (supportsLength_mixedThreeUniformEnsemble fullWeightHQCParams)
      (by change PolynomiallyBounded fun _ => 3 * 2 + (2 - 1); fun_prop) hε

/-- **Zero-codeword-length correctness impossibility:** when `P.ell = P.n` (`P.codeLen = 0`) and
`0 < P.k`, `Codeword P = BitString 0` collapses all encoded messages to one codeword, so no
encoder/decoder pair satisfies `DecoderCorrects P encode decode`. -/
theorem not_decoderCorrects_of_ell_eq_n (P : PKEParams) (hell : P.ell = P.n) (hk : 0 < P.k)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P) :
    ¬ DecoderCorrects P encode decode := by
  intro hcorr
  have hc : ∀ w₁ w₂ : Codeword P, w₁ = w₂ := fun w₁ w₂ => by
    funext i
    have hi : (i : ℕ) < P.n - P.ell := i.isLt
    omega
  have hm0 := hcorr (fun _ => false) 0 (by simp [weight_eq_hammingNorm])
  have hm1 := hcorr (fun _ => true) 0 (by simp [weight_eq_hammingNorm])
  rw [hc (encode fun _ => true) (encode fun _ => false)] at hm1
  have heq : (fun _ : Fin P.k => false) = fun _ => true := hm0.symm.trans hm1
  have hbit := congrFun heq ⟨0, hk⟩
  cases hbit

end Cslib.Crypto.HQC
