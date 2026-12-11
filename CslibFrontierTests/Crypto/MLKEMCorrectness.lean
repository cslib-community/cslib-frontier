/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.SIS.MLKEM.Correctness
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontierTests.Crypto.MLKEMFixture
import Mathlib.Tactic.FinCases

/-! Checked clients for the source-shaped ML-KEM K-PKE core-noise correctness bridge. -/

-- Test file contains only private helpers and unnamed checked examples.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MLKEMCorrectness

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.Protocols Cslib.Probability
open CslibFrontierTests.Crypto.MLKEM

/-! The finite FIPS parameter records leave exactly the advertised radius after scalar
compression. These are arithmetic facts, not numerical decryption-failure bounds. -/

example : scalarCompressionAllowance mlkem512 = 104 ∧
    727 + scalarCompressionAllowance mlkem512 ≤ 831 ∧ 4 * 831 + 2 < mlkem512.q := by
  decide

example : scalarCompressionAllowance mlkem768 = 104 ∧
    727 + scalarCompressionAllowance mlkem768 ≤ 831 ∧ 4 * 831 + 2 < mlkem768.q := by
  decide

example : scalarCompressionAllowance mlkem1024 = 52 ∧
    779 + scalarCompressionAllowance mlkem1024 ≤ 831 ∧ 4 * 831 + 2 < mlkem1024.q := by
  decide

private instance : NeZero mlkem512.q := ⟨by decide⟩
private instance : NeZero mlkem768.q := ⟨by decide⟩
private instance : NeZero mlkem1024.q := ⟨by decide⟩

/-- The intended standard-parameter API: any checked upper bound on the exact event gives the
matching K-PKE `DeltaCorrect` bound. -/
example {δ : ℝ} (hδ : coreNoiseFailureProbability mlkem512 727 ≤ δ) :
    (toExplicitCoinPKE mlkem512).DeltaCorrect δ :=
  deltaCorrect_of_coreNoiseFailureProbability_le mlkem512 (T := 727) (B := 831)
    (by decide) (by decide) hδ

example {δ : ℝ} (hδ : coreNoiseFailureProbability mlkem768 727 ≤ δ) :
    (toExplicitCoinPKE mlkem768).DeltaCorrect δ :=
  deltaCorrect_of_coreNoiseFailureProbability_le mlkem768 (T := 727) (B := 831)
    (by decide) (by decide) hδ

example {δ : ℝ} (hδ : coreNoiseFailureProbability mlkem1024 779 ≤ δ) :
    (toExplicitCoinPKE mlkem1024).DeltaCorrect δ :=
  deltaCorrect_of_coreNoiseFailureProbability_le mlkem1024 (T := 779) (B := 831)
    (by decide) (by decide) hδ

/-! The following positive and negative witnesses are supported by the actual experiment. With
zero matrix, secrets, and vector errors, the core noise is `e₂`; for `η₂ = 1`, both `[1, 0]`
and `[0, 0]` are supported CBD outputs. At threshold zero they give `true` and `false`. -/

private def zeroA : Matrix (Fin toy.k) (Fin toy.k) (Fin toy.n → ZMod toy.q) := 0

private def zeroVec : Fin toy.k → Fin toy.n → ZMod toy.q := 0

private def oneCoreNoiseE₂ : Fin toy.n → ZMod toy.q := ![1, 0]

private def zeroCoreNoiseE₂ : Fin toy.n → ZMod toy.q := 0

private theorem zeroPoly_mem_samplePolyCBD (η : ℕ) :
    (0 : Fin toy.n → ZMod toy.q) ∈
      (ProbComp.eval (samplePolyCBD toy.n toy.q η)).support := by
  simp only [samplePolyCBD, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨(0 : Fin toy.n → ℤ), ?_, ?_⟩
  · rw [ProbComp.mem_support_replicateFin_iff]
    intro i
    exact (ProbComp.mem_support_sampleCenteredBinomial_iff η 0).2 (by simp)
  · funext i
    simp

private theorem oneCoreNoiseE₂_mem_samplePolyCBD :
    oneCoreNoiseE₂ ∈
      (ProbComp.eval (samplePolyCBD toy.n toy.q toy.η₂)).support := by
  simp only [samplePolyCBD, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨fun i => if i.val = 0 then (1 : ℤ) else 0, ?_, ?_⟩
  · rw [ProbComp.mem_support_replicateFin_iff]
    intro i
    fin_cases i <;>
      apply (ProbComp.mem_support_sampleCenteredBinomial_iff toy.η₂ _).2 <;>
      decide
  · funext i
    fin_cases i <;> decide

private theorem zeroVec_mem_sampleVecCBD (η : ℕ) :
    zeroVec ∈ (ProbComp.eval (sampleVecCBD toy.k toy.n toy.q η)).support := by
  rw [sampleVecCBD, ProbComp.mem_support_replicateFin_iff]
  intro i
  exact zeroPoly_mem_samplePolyCBD η

private theorem coinsWith_mem_sampleCoins (e₂ : Fin toy.n → ZMod toy.q)
    (he₂ : e₂ ∈ (ProbComp.eval (samplePolyCBD toy.n toy.q toy.η₂)).support) :
    (zeroVec, zeroVec, e₂) ∈ (ProbComp.eval (sampleCoins toy)).support := by
  simp only [sampleCoins, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨zeroVec, zeroVec_mem_sampleVecCBD toy.η₁,
    zeroVec, zeroVec_mem_sampleVecCBD toy.η₂, e₂, he₂, rfl⟩

private theorem zeroA_mem_uniform :
    zeroA ∈ (ProbComp.eval
      (ProbComp.uniform (Matrix (Fin toy.k) (Fin toy.k) (Fin toy.n → ZMod toy.q)))).support := by
  rw [ProbComp.eval_uniform]
  exact PMF.mem_support_uniformOfFintype zeroA

private theorem decision_mem_coreNoiseFailureExperiment
    (e₂ : Fin toy.n → ZMod toy.q)
    (he₂ : e₂ ∈ (ProbComp.eval (samplePolyCBD toy.n toy.q toy.η₂)).support) :
    decide (coreNoiseFailure toy 0 zeroA zeroVec zeroVec zeroVec zeroVec e₂) ∈
      (ProbComp.eval (coreNoiseFailureExperiment toy 0)).support :=
  (mem_support_coreNoiseFailureExperiment_iff toy 0).mpr
    ⟨zeroA, zeroA_mem_uniform, zeroVec, zeroVec_mem_sampleVecCBD toy.η₁,
      zeroVec, zeroVec_mem_sampleVecCBD toy.η₁, zeroVec, zeroVec, e₂,
      coinsWith_mem_sampleCoins e₂ he₂, rfl⟩

/-- A supported `e₂ = [1, 0]` draw makes the threshold-zero core-noise event occur. -/
example : true ∈ (ProbComp.eval (coreNoiseFailureExperiment toy 0)).support := by
  simpa only [show decide
      (coreNoiseFailure toy 0 zeroA zeroVec zeroVec zeroVec zeroVec oneCoreNoiseE₂) = true by
        decide] using
    decision_mem_coreNoiseFailureExperiment oneCoreNoiseE₂
      oneCoreNoiseE₂_mem_samplePolyCBD

/-- A supported all-zero draw makes the same threshold-zero core-noise event not occur. -/
example : false ∈ (ProbComp.eval (coreNoiseFailureExperiment toy 0)).support := by
  simpa only [show decide
      (coreNoiseFailure toy 0 zeroA zeroVec zeroVec zeroVec zeroVec zeroCoreNoiseE₂) = false by
        decide] using
    decision_mem_coreNoiseFailureExperiment zeroCoreNoiseE₂
      (zeroPoly_mem_samplePolyCBD toy.η₂)

/-- External `module` clients can unfold `coreNoiseFailProb`, `coreNoiseFailureMass`, and
`coreNoiseFailureProbability`: at threshold `toy.q` no coefficient can exceed `toy.q`, so the
failure mass and probability vanish; at threshold `0`, the supported `oneCoreNoiseE₂` draw forces
strictly positive `coreNoiseFailProb`. -/
example :
    coreNoiseFailureMass toy toy.q = 0 ∧
    coreNoiseFailureProbability toy toy.q = 0 ∧
    coreNoiseFailProb toy toy.q zeroA zeroVec zeroVec = 0 ∧
    0 < coreNoiseFailProb toy 0 zeroA zeroVec zeroVec := by
  have hempty : ∀ A s e,
      {coins : (Fin toy.k → Fin toy.n → ZMod toy.q) × (Fin toy.k → Fin toy.n → ZMod toy.q) ×
          (Fin toy.n → ZMod toy.q) |
        match coins with | (r, e₁, e₂) => coreNoiseFailure toy toy.q A s e r e₁ e₂} = ∅ := by
    intro A s e
    refine Set.eq_empty_of_forall_notMem fun ⟨r, e₁, e₂⟩ ⟨i, hi⟩ => ?_
    have hle := ZMod.natAbs_valMinAbs_le (coreNoise toy A s e r e₁ e₂ i)
    have hq : toy.q / 2 < toy.q := by decide
    omega
  have hempty_mass : (ProbComp.eval (sampleCoins toy)).toOuterMeasure ∅ = 0 := by
    simp only [PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero]
  have hmass : coreNoiseFailureMass toy toy.q = 0 := by
    simp only [coreNoiseFailureMass, hempty, hempty_mass, ProbComp.expect, mul_zero, tsum_zero]
  refine ⟨hmass, by rw [coreNoiseFailureProbability_eq_toReal_mass, hmass, ENNReal.toReal_zero],
    by simp only [coreNoiseFailProb, hempty, hempty_mass, ENNReal.toReal_zero], ?_⟩
  rw [coreNoiseFailProb]
  set S : Set (Coins toy) :=
    {coins | match coins with
      | (r, e₁, e₂) => coreNoiseFailure toy 0 zeroA zeroVec zeroVec r e₁ e₂}
  have hmem_supp := coinsWith_mem_sampleCoins oneCoreNoiseE₂ oneCoreNoiseE₂_mem_samplePolyCBD
  have hmem_ev : (zeroVec, zeroVec, oneCoreNoiseE₂) ∈ S := by
    change coreNoiseFailure toy 0 zeroA zeroVec zeroVec zeroVec zeroVec oneCoreNoiseE₂
    decide
  have hpos : (0 : ENNReal) < (ProbComp.eval (sampleCoins toy)).toOuterMeasure S := by
    rw [PMF.toOuterMeasure_apply]
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hmem_supp)) ?_
    simpa only [Set.indicator_of_mem hmem_ev] using
      le_tsum (S.indicator (ProbComp.eval (sampleCoins toy))) (zeroVec, zeroVec, oneCoreNoiseE₂)
  have hle_one : (ProbComp.eval (sampleCoins toy)).toOuterMeasure S ≤ 1 := by
    rw [PMF.toOuterMeasure_apply, ← (ProbComp.eval (sampleCoins toy)).tsum_coe]
    exact tsum_le_tsum fun x => Set.indicator_le_self S _ x
  exact ENNReal.toReal_pos hpos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hle_one)

end CslibFrontierTests.Crypto.MLKEMCorrectness
