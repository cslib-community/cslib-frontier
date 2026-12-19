/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Tests for Extract-Amplify-Measure (`EAM-O2H`)

Exercises the public `ExtractAmplifyMeasure` API across the `module` boundary on concrete finite
witnesses:

1. Exact Brassard–Høyer–Mosca–Tapp amplitude amplification (`measureProb_ampIterate_pow`,
   `ampIterate_pow_decomp`, `eamAmpProb_lower_bound`, `avg_sin_sq_lower_bound`) on a 16-state
   uniform superposition: base probability `1/16` boosts to `121/256` after 1 iteration, and
   `eamAmpProb` at `R = 2` satisfies `1/32 ≤ eamAmpProb ≤ 1`.
2. Concrete 1-query QROM adversary on `Fin 2 × Bool × Unit` with amplitude `1/16` on target
   query `0` and `√255/16` on `1`:
   - Distinguishing advantage `|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| = 1/256 > 0`,
   - Pure single-sided `mrm_o2h_deterministic_linear`: `0 < 1/256 ≤ 3/256 < 1`,
   - Single-sided `O(√q · ε)` `sseam_o2h_deterministic_linear` and
     `advantage_sseam_o2h_deterministic`: `0 < 1/256 ≤ 4/256 < 1`,
   - Tight `O(ε)` `dseam_o2h_tight_deterministic`, `advantage_dseam_o2h_tight_deterministic`,
     and `advantage_dseam_o2h_tight` at `R = 1` (`0 < 1/256 ≤ 18/256 < 1`) and at
     `R = eamTightRounds 1 = 2` (`0 < 1/256 ≤ RHS < 1`),
   - Tight symmetric `advantage_dseam_o2h_symmetric_tight_deterministic` and
     `advantage_dseam_o2h_symmetric_tight` at `R = 1` (`0 < 1/256 ≤ 32/256 < 1`).
-/

set_option linter.privateModule false

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.QROM
open scoped BigOperators NNReal

/-! ### 1. Exact Amplitude Amplification Non-Vacuity (`N = 16`, `k = 1`, `R = 2`) -/

private noncomputable def unif16 : EuclideanSpace ℂ (Fin 16) :=
  WithLp.toLp 2 fun _ => ((1 / 4 : ℝ) : ℂ)

private theorem norm_unif16 : ‖unif16‖ = 1 := by
  have hsq : ‖unif16‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [unif16, Complex.norm_real, Real.norm_eq_abs, sq_abs, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  nlinarith [norm_nonneg unif16]

private theorem measureProb_unif16_zero :
    measureProb unif16 (univ.filter fun x : Fin 16 => x = 0) = 1 / 16 := by
  have hfilt : (univ.filter fun x : Fin 16 => x = 0) = {0} := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
  rw [hfilt, measureProb, sum_singleton]
  simp only [unif16, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  norm_num

private example :
    let ψ := unif16
    let good : Fin 16 → Prop := (· = 0)
    measureProb ψ (univ.filter good) = 1 / 16 ∧
      measureProb ((ampIterate ψ good ^ 1) ψ) (univ.filter good) = 121 / 256 ∧
      (1 / 32 : ℝ) ≤ eamAmpProb ψ good 2 ∧
      eamAmpProb ψ good 2 ≤ 1 := by
  intro ψ good
  have hψ0 : ψ ≠ 0 := by
    intro h; have h1 : ‖ψ‖ = 1 := norm_unif16; rw [h, norm_zero] at h1; norm_num at h1
  have hbase : measureProb ψ (univ.filter good) = 1 / 16 := measureProb_unif16_zero
  have hsin : Real.sin (ampAngle ψ good) = 1 / 4 := by
    rw [sin_ampAngle hψ0 good, norm_unif16, div_one]
    have hsq : ‖projOutcomes good ψ‖ ^ 2 = 1 / 16 := by
      rw [norm_projOutcomes_sq, hbase]
    nlinarith [norm_nonneg (projOutcomes good ψ)]
  have h1 : measureProb ((ampIterate ψ good ^ 1) ψ) (univ.filter good) = 121 / 256 := by
    rw [measureProb_ampIterate_pow, norm_unif16, one_pow, one_mul]
    have h3 : (2 * (1 : ℕ) + 1 : ℝ) * ampAngle ψ good = 3 * ampAngle ψ good := by norm_num
    rw [h3, Real.sin_three_mul, hsin]
    norm_num
  have hlb := eamAmpProb_lower_bound ψ good (R := 2) (by omega)
  rw [norm_unif16, one_pow, hbase] at hlb
  have hmin : (1 / 8 : ℝ) * min 1 ((2 : ℕ) ^ 2 * (1 / 16 : ℝ)) = 1 / 32 := by norm_num
  rw [hmin] at hlb
  have hub : eamAmpProb ψ good 2 ≤ 1 :=
    (eamAmpProb_le_norm_sq ψ good 2).trans_eq (by rw [norm_unif16, one_pow])
  exact ⟨hbase, h1, hlb, hub⟩

/-! ### 2. Concrete QROM Witness for `MRM-O2H`, `SSEAM-O2H`, and Tight `DSEAM-O2H` -/

private noncomputable def eamTestInit : ValueState (Fin 2) Bool Unit :=
  ((1 / 16 : ℝ) : ℂ) • ket ((0 : Fin 2), false, ()) +
    ((Real.sqrt 255 / 16 : ℝ) : ℂ) • ket ((1 : Fin 2), false, ())

private noncomputable def eamTestAlg : QuantumOracleAlg (Fin 2) Bool Unit where
  queries := 1
  init := eamTestInit
  unitary := fun _ => LinearIsometry.id

private def eamTestG : Fin 2 → Bool := fun x => decide (x = 0)
private def eamTestH : Fin 2 → Bool := fun _ => false
private def eamTestS : Finset (Fin 2) := {0}
private def eamTestAcc : Finset (Fin 2 × Bool × Unit) := {((0 : Fin 2), true, ())}

private theorem eamTestAgree : ∀ i ∉ eamTestS, eamTestG i = eamTestH i := by
  intro i hi
  have hne : i ≠ 0 := by simpa only [eamTestS, mem_singleton] using hi
  simp only [eamTestG, eamTestH, decide_eq_false hne]

private theorem norm_sq_eamTestInit : ‖eamTestInit‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 : ∑ p : Bool × Unit, ‖eamTestInit.ofLp (0, p)‖ ^ 2 = 1 / 256 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    simp only [eamTestInit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Prod.mk.injEq, Bool.true_eq_false, Fin.zero_eq_one_iff, Nat.reduceEqDiff, and_false,
      false_and, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one, norm_zero,
      zero_pow two_ne_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
  have h1 : ∑ p : Bool × Unit, ‖eamTestInit.ofLp (1, p)‖ ^ 2 = 255 / 256 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    simp only [eamTestInit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Prod.mk.injEq, Bool.true_eq_false, Fin.one_eq_zero_iff, Nat.reduceEqDiff, and_false,
      false_and, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one, norm_zero,
      zero_pow two_ne_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 255)]
    norm_num
  rw [h0, h1]
  norm_num

private theorem norm_eamTestInit_le : ‖eamTestAlg.init‖ ≤ 1 := by
  have hsq : ‖eamTestAlg.init‖ ^ 2 = 1 := norm_sq_eamTestInit
  nlinarith [norm_nonneg eamTestAlg.init]

private theorem eamTest_run_G :
    eamTestAlg.run addStep eamTestG =
      ((1 / 16 : ℝ) : ℂ) • ket ((0 : Fin 2), true, ()) +
        ((Real.sqrt 255 / 16 : ℝ) : ℂ) • ket ((1 : Fin 2), false, ()) := by
  simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, eamTestAlg, runValue,
    LinearIsometry.id_apply, eamTestInit, map_add, map_smul, valueOracle_addStep_ket, eamTestG]
  rfl

private theorem eamTest_run_H :
    eamTestAlg.run addStep eamTestH = eamTestInit := by
  simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, eamTestAlg, runValue,
    LinearIsometry.id_apply, eamTestInit, map_add, map_smul, valueOracle_addStep_ket, eamTestH]
  rfl

private theorem eamTest_measureProb_G :
    measureProb (eamTestAlg.run addStep eamTestG) eamTestAcc = 1 / 256 := by
  rw [eamTest_run_G, eamTestAcc, measureProb, sum_singleton]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, Prod.mk.injEq,
    Fin.zero_eq_one_iff, Nat.reduceEqDiff, false_and, ↓reduceIte, mul_one, mul_zero, add_zero,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  norm_num

private theorem eamTest_measureProb_H :
    measureProb (eamTestAlg.run addStep eamTestH) eamTestAcc = 0 := by
  rw [eamTest_run_H, eamTestAcc, measureProb, sum_singleton]
  simp only [eamTestInit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, Prod.mk.injEq,
    Bool.true_eq_false, and_false, false_and, ↓reduceIte, mul_zero, add_zero, norm_zero,
    zero_pow two_ne_zero]

private theorem eamTest_norm_sq_projS_init :
    ‖setQueryProj eamTestS eamTestInit‖ ^ 2 = 1 / 256 := by
  rw [norm_sq_setQueryProj_eq_measureProb, measureProb, sum_filter, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  have hzero :
      ∑ p : Bool × Unit, (if (0 : Fin 2) ∈ eamTestS then ‖eamTestInit.ofLp (0, p)‖ ^ 2 else 0) =
        1 / 256 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    simp only [eamTestS, mem_singleton, ↓reduceIte, eamTestInit, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ket_apply, Prod.mk.injEq, Bool.true_eq_false, Fin.zero_eq_one_iff,
      Nat.reduceEqDiff, and_false, false_and, mul_zero, add_zero, zero_add, mul_one, norm_zero,
      zero_pow two_ne_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
  have hone :
      ∑ p : Bool × Unit, (if (1 : Fin 2) ∈ eamTestS then ‖eamTestInit.ofLp (1, p)‖ ^ 2 else 0) =
        0 := by
    simp only [eamTestS, mem_singleton, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
      sum_const_zero]
  rw [hzero, hone, add_zero]

private theorem eamTest_extractProb (F : Fin 2 → Bool) :
    extractProb addStep eamTestAlg F eamTestS = 1 / 256 := by
  simp only [extractProb, eamTestAlg, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one, one_mul,
    range_one, sum_singleton, QuantumOracleAlg.runAt, runValue, LinearIsometry.id_apply]
  exact eamTest_norm_sq_projS_init

private theorem eamTest_findProb :
    semiClassicalFindProb addStep eamTestAlg eamTestH eamTestS = 1 / 256 := by
  simp only [semiClassicalFindProb, eamTestAlg, range_one, sum_singleton, runPunctured,
    LinearIsometry.id_apply]
  exact eamTest_norm_sq_projS_init

private theorem eamTest_rewindAfter_zero (F : Fin 2 → Bool) (ψ : ValueState (Fin 2) Bool Unit) :
    rewindAfter addStep eamTestAlg F 0 ψ = ψ := by
  unfold rewindAfter
  apply ((unitaryEquiv (eamTestAlg.unitary 1)).trans
    (runFromEquiv addStep eamTestAlg F 1 (eamTestAlg.queries - 1))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change runFromEquiv addStep eamTestAlg F 1 0 (unitaryEquiv (eamTestAlg.unitary 1) ψ) = ψ
  rw [runFromEquiv_apply, unitaryEquiv_apply]
  rfl

private theorem eamTest_mrmTotal_G :
    mrmTotalExtractProb addStep eamTestAlg eamTestG eamTestAcc eamTestS = 1 / 256 := by
  classical
  rw [mrmTotalExtractProb, mrmBranchExtractProb_eq_pred, mrmComplBranchExtractProb_eq_pred]
  have hp1 : projOutcomes (· ∈ eamTestAcc) (eamTestAlg.run addStep eamTestG) =
      ((1 / 16 : ℝ) : ℂ) • ket ((0 : Fin 2), true, ()) := by
    ext ⟨x, v, w⟩
    rw [projOutcomes_apply, eamTest_run_G]
    by_cases h : (x, v, w) ∈ eamTestAcc
    · have heq : (x, v, w) = ((0 : Fin 2), true, ()) := by
        simpa only [eamTestAcc, mem_singleton] using h
      rcases Prod.mk.inj heq with ⟨rfl, hvw⟩
      rcases Prod.mk.inj hvw with ⟨rfl, rfl⟩
      simp only [h, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
        Prod.mk.injEq, Fin.zero_eq_one_iff, Nat.reduceEqDiff, false_and, mul_zero, add_zero]
    · simp only [h, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, ket_apply]
      have hne : (x, v, w) ≠ ((0 : Fin 2), true, ()) := by
        simpa only [eamTestAcc, mem_singleton] using h
      simp only [hne, ↓reduceIte, mul_zero]
  have hp2 : projOutcomes (· ∉ eamTestAcc) (eamTestAlg.run addStep eamTestG) =
      ((Real.sqrt 255 / 16 : ℝ) : ℂ) • ket ((1 : Fin 2), false, ()) := by
    have hsum := (projOutcomes_add_projOutcomes_not (· ∈ eamTestAcc)
      (eamTestAlg.run addStep eamTestG)).trans eamTest_run_G
    rw [hp1] at hsum
    exact add_left_cancel hsum
  have hproj1 : setQueryProj eamTestS (((1 / 16 : ℝ) : ℂ) • ket ((0 : Fin 2), true, ())) =
      ((1 / 16 : ℝ) : ℂ) • ket ((0 : Fin 2), true, ()) := by
    ext ⟨x, v, w⟩
    rw [setQueryProj, projOutcomes_apply]
    by_cases hx : x ∈ eamTestS
    · simp only [hx, ↓reduceIte]
    · have hne : x ≠ 0 := by simpa only [eamTestS, mem_singleton] using hx
      simp only [hx, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, ket_apply, Prod.mk.injEq, hne,
        false_and, mul_zero]
  have hproj2 : setQueryProj eamTestS
      (((Real.sqrt 255 / 16 : ℝ) : ℂ) • ket ((1 : Fin 2), false, ())) = 0 := by
    ext ⟨x, v, w⟩
    rw [setQueryProj, projOutcomes_apply]
    by_cases hx : x ∈ eamTestS
    · have hx0 : x = 0 := by simpa only [eamTestS, mem_singleton] using hx
      subst hx0
      simp only [hx, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, ket_apply, Prod.mk.injEq,
        Fin.zero_eq_one_iff, Nat.reduceEqDiff, false_and, mul_zero, PiLp.zero_apply]
    · simp only [hx, ↓reduceIte, PiLp.zero_apply]
  simp only [mrmPredExtractProb, eamTestAlg, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one,
    one_mul, range_one, sum_singleton]
  change ‖setQueryProj eamTestS (rewindAfter addStep eamTestAlg eamTestG 0
      (projOutcomes (· ∈ eamTestAcc) (eamTestAlg.run addStep eamTestG)))‖ ^ 2 +
    ‖setQueryProj eamTestS (rewindAfter addStep eamTestAlg eamTestG 0
      (projOutcomes (· ∉ eamTestAcc) (eamTestAlg.run addStep eamTestG)))‖ ^ 2 = 1 / 256
  rw [hp1, hp2, eamTest_rewindAfter_zero, eamTest_rewindAfter_zero, hproj1, hproj2, norm_zero,
    zero_pow two_ne_zero, add_zero, norm_smul, norm_ket, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  norm_num

private theorem eamTest_mrmTotal_H :
    mrmTotalExtractProb addStep eamTestAlg eamTestH eamTestAcc eamTestS = 1 / 256 := by
  classical
  rw [mrmTotalExtractProb, mrmBranchExtractProb_eq_pred, mrmComplBranchExtractProb_eq_pred]
  have hp1 : projOutcomes (· ∈ eamTestAcc) (eamTestAlg.run addStep eamTestH) = 0 := by
    ext ⟨x, v, w⟩
    rw [projOutcomes_apply, eamTest_run_H]
    by_cases h : (x, v, w) ∈ eamTestAcc
    · have heq : (x, v, w) = ((0 : Fin 2), true, ()) := by
        simpa only [eamTestAcc, mem_singleton] using h
      rcases Prod.mk.inj heq with ⟨rfl, hvw⟩
      rcases Prod.mk.inj hvw with ⟨rfl, rfl⟩
      simp only [h, ↓reduceIte, eamTestInit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ket_apply, Prod.mk.injEq, Bool.true_eq_false, and_false, false_and, mul_zero, add_zero,
        PiLp.zero_apply]
    · simp only [h, ↓reduceIte, PiLp.zero_apply]
  have hp2 : projOutcomes (· ∉ eamTestAcc) (eamTestAlg.run addStep eamTestH) = eamTestInit := by
    have hsum := projOutcomes_add_projOutcomes_not (· ∈ eamTestAcc)
      (eamTestAlg.run addStep eamTestH)
    rw [hp1, zero_add] at hsum
    exact hsum.trans eamTest_run_H
  simp only [mrmPredExtractProb, eamTestAlg, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one,
    one_mul, range_one, sum_singleton]
  change ‖setQueryProj eamTestS (rewindAfter addStep eamTestAlg eamTestH 0
      (projOutcomes (· ∈ eamTestAcc) (eamTestAlg.run addStep eamTestH)))‖ ^ 2 +
    ‖setQueryProj eamTestS (rewindAfter addStep eamTestAlg eamTestH 0
      (projOutcomes (· ∉ eamTestAcc) (eamTestAlg.run addStep eamTestH)))‖ ^ 2 = 1 / 256
  rw [hp1, hp2, eamTest_rewindAfter_zero, eamTest_rewindAfter_zero, map_zero, norm_zero,
    zero_pow two_ne_zero, zero_add, eamTest_norm_sq_projS_init]

private theorem eamTest_eamMRM_two_le (F : Fin 2 → Bool)
    (hmrm : mrmTotalExtractProb addStep eamTestAlg F eamTestAcc eamTestS = 1 / 256) :
    eamMRMProb addStep eamTestAlg F eamTestAcc eamTestS 2 ≤ 5 / 256 := by
  have hψ_norm : ‖mrmCoherentState addStep eamTestAlg F eamTestAcc‖ = 1 := by
    have hsq : ‖mrmCoherentState addStep eamTestAlg F eamTestAcc‖ ^ 2 = ‖eamTestInit‖ ^ 2 :=
      norm_sq_mrmCoherentState addStep eamTestAlg F eamTestAcc (by simp [eamTestAlg])
    rw [norm_sq_eamTestInit] at hsq
    nlinarith [norm_nonneg (mrmCoherentState addStep eamTestAlg F eamTestAcc)]
  have hψ0 : mrmCoherentState addStep eamTestAlg F eamTestAcc ≠ 0 := by
    intro h; rw [h, norm_zero] at hψ_norm; norm_num at hψ_norm
  set θ := ampAngle (mrmCoherentState addStep eamTestAlg F eamTestAcc)
    (fun (_, _, x, _, _) => x ∈ eamTestS)
  have hsin : Real.sin θ = 1 / 16 := by
    rw [sin_ampAngle hψ0, hψ_norm, div_one]
    have hsq : ‖projOutcomes (fun (_, _, x, _, _) => x ∈ eamTestS)
        (mrmCoherentState addStep eamTestAlg F eamTestAcc)‖ ^ 2 = 1 / 256 := by
      rw [norm_projOutcomes_sq, measureProb_mrmCoherentState, hmrm]
    nlinarith [norm_nonneg (projOutcomes (fun (_, _, x, _, _) => x ∈ eamTestS)
      (mrmCoherentState addStep eamTestAlg F eamTestAcc))]
  rw [eamMRMProb, eamAmpProb_eq_avg_sin_sq _ _ (by omega), hψ_norm, one_pow, one_mul,
    sum_range_succ, sum_range_one]
  change ((2 : ℕ) : ℝ)⁻¹ *
      (Real.sin ((2 * (0 : ℕ) + 1) * θ) ^ 2 + Real.sin ((2 * (1 : ℕ) + 1) * θ) ^ 2) ≤ 5 / 256
  have h0 : (2 * ((0 : ℕ) : ℝ) + 1) * θ = θ := by ring
  have h1 : (2 * ((1 : ℕ) : ℝ) + 1) * θ = 3 * θ := by norm_num
  rw [h0, h1, Real.sin_three_mul, hsin]
  norm_num

-- Witness 1: Deterministic `SSEAM-O2H` (`O(√q · ε)`), `DSEAM-O2H` (`O(ε)`, `R = 2`),
-- and pure `MRM-O2H` all satisfy `0 < LHS = 1/256 ≤ RHS < 1` simultaneously on `eamTestAlg`.
private example :
    let adv := Game.advantage
      (fixedOracleGame addStep eamTestAlg norm_eamTestInit_le eamTestG eamTestAcc)
      (fixedOracleGame addStep eamTestAlg norm_eamTestInit_le eamTestH eamTestAcc)
    let R := eamTightRounds eamTestAlg.queries
    (adv : ℝ) = 1 / 256 ∧
      (0 : ℝ) < (adv : ℝ) ∧
      -- SSEAM-O2H bound (`O(√q · ε)`): `4 / 256 < 1`
      (adv : ℝ) ≤ (NNReal.sqrt (eamTestAlg.queries : ℝ≥0) *
          (2 * qromFindProb addStep eamTestAlg eamTestH eamTestS +
            qromMRMProb addStep eamTestAlg eamTestG eamTestAcc eamTestS +
            qromMRMProb addStep eamTestAlg eamTestH eamTestAcc eamTestS) : ℝ≥0) ∧
      ((NNReal.sqrt (eamTestAlg.queries : ℝ≥0) *
          (2 * qromFindProb addStep eamTestAlg eamTestH eamTestS +
            qromMRMProb addStep eamTestAlg eamTestG eamTestAcc eamTestS +
            qromMRMProb addStep eamTestAlg eamTestH eamTestAcc eamTestS) : ℝ≥0) : ℝ) < 1 ∧
      -- Tight DSEAM-O2H bound (`O(ε)`, `R = eamTightRounds 1 = 2`): `≤ 82 / 256 < 1`
      (adv : ℝ) ≤ (2 * qromFindProb addStep eamTestAlg eamTestH eamTestS +
          8 * qromEamMRMProb addStep eamTestAlg eamTestG eamTestAcc eamTestS R +
          8 * qromEamMRMProb addStep eamTestAlg eamTestH eamTestAcc eamTestS R : ℝ≥0) ∧
      ((2 * qromFindProb addStep eamTestAlg eamTestH eamTestS +
          8 * qromEamMRMProb addStep eamTestAlg eamTestG eamTestAcc eamTestS R +
          8 * qromEamMRMProb addStep eamTestAlg eamTestH eamTestAcc eamTestS R : ℝ≥0) : ℝ) < 1 ∧
      -- Tight symmetric DSEAM-O2H bound (`R = 1`): `32 / 256 < 1`
      |measureProb (eamTestAlg.run addStep eamTestG) eamTestAcc -
          measureProb (eamTestAlg.run addStep eamTestH) eamTestAcc| ≤
        8 * (eamMRMProb addStep eamTestAlg eamTestH eamTestAcc eamTestS 1 +
          eamO2HProb addStep eamTestAlg eamTestG eamTestS 1 +
          eamMRMProb addStep eamTestAlg eamTestG eamTestAcc eamTestS 1 +
          eamO2HProb addStep eamTestAlg eamTestH eamTestS 1) ∧
      8 * (eamMRMProb addStep eamTestAlg eamTestH eamTestAcc eamTestS 1 +
          eamO2HProb addStep eamTestAlg eamTestG eamTestS 1 +
          eamMRMProb addStep eamTestAlg eamTestG eamTestAcc eamTestS 1 +
          eamO2HProb addStep eamTestAlg eamTestH eamTestS 1) < 1 := by
  intro adv R
  have hR2 : R = 2 := rfl
  have hadv : (adv : ℝ) = 1 / 256 := by
    simp only [adv, Game.coe_advantage, succProbability_stateQromGame,
      eamTest_measureProb_G, eamTest_measureProb_H]
    norm_num
  have hsseam := NNReal.coe_le_coe.mpr
    (advantage_sseam_o2h_deterministic addStep eamTestAlg norm_eamTestInit_le eamTestAgree
      eamTestAcc)
  have hdseam := NNReal.coe_le_coe.mpr
    (advantage_dseam_o2h_tight_deterministic addStep eamTestAlg norm_eamTestInit_le eamTestAgree
      eamTestAcc)
  have hsym := dseam_o2h_symmetric_tight_deterministic addStep eamTestAlg eamTestAgree eamTestAcc
    (R := 1) le_rfl (by simp [eamTestAlg])
  have hsseam_lt :
      ((NNReal.sqrt (eamTestAlg.queries : ℝ≥0) *
          (2 * qromFindProb addStep eamTestAlg eamTestH eamTestS +
            qromMRMProb addStep eamTestAlg eamTestG eamTestAcc eamTestS +
            qromMRMProb addStep eamTestAlg eamTestH eamTestAcc eamTestS) : ℝ≥0) : ℝ) < 1 := by
    simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, Real.coe_sqrt,
      coe_qromFindProb, coe_qromMRMProb, eamTest_findProb, eamTest_mrmTotal_G,
      eamTest_mrmTotal_H, show eamTestAlg.queries = 1 from rfl, Nat.cast_one]
    norm_num
  have hG2 := eamTest_eamMRM_two_le eamTestG eamTest_mrmTotal_G
  have hH2 := eamTest_eamMRM_two_le eamTestH eamTest_mrmTotal_H
  have hdseam_lt :
      ((2 * qromFindProb addStep eamTestAlg eamTestH eamTestS +
          8 * qromEamMRMProb addStep eamTestAlg eamTestG eamTestAcc eamTestS R +
          8 * qromEamMRMProb addStep eamTestAlg eamTestH eamTestAcc eamTestS R : ℝ≥0) : ℝ) < 1 := by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, coe_qromFindProb,
      coe_qromEamMRMProb, hR2, eamTest_findProb]
    linarith
  have hsym_lt :
      8 * (eamMRMProb addStep eamTestAlg eamTestH eamTestAcc eamTestS 1 +
          eamO2HProb addStep eamTestAlg eamTestG eamTestS 1 +
          eamMRMProb addStep eamTestAlg eamTestG eamTestAcc eamTestS 1 +
          eamO2HProb addStep eamTestAlg eamTestH eamTestS 1) < 1 := by
    simp only [eamMRMProb_one, eamO2HProb_one, eamTest_mrmTotal_H, eamTest_mrmTotal_G,
      eamTest_extractProb]
    norm_num
  exact ⟨hadv, hadv ▸ by norm_num, hsseam, hsseam_lt, hdseam, hdseam_lt, hsym, hsym_lt⟩

-- Witness 2: Probabilistic `jointQromGame` tight `DSEAM-O2H` at `R = eamTightRounds 1 = 2`
-- satisfies `0 < 1/256 ≤ RHS < 1`.
private example :
    let μ : PMF Unit := PMF.pure ()
    let hinit : ∀ ω ∈ μ.support, ‖eamTestAlg.init‖ ≤ 1 := fun _ _ => norm_eamTestInit_le
    let adv := Game.advantage
      (jointQromGame addStep μ (fun _ => eamTestG) id (fun _ => eamTestAlg)
        (fun _ => eamTestAcc) hinit)
      (jointQromGame addStep μ (fun _ => eamTestH) id (fun _ => eamTestAlg)
        (fun _ => eamTestAcc) hinit)
    let R := eamTightRounds 1
    (adv : ℝ) = 1 / 256 ∧
      (0 : ℝ) < (adv : ℝ) ∧
      (adv : ℝ) ≤ (2 * qromJointFindProb addStep μ (fun _ => eamTestH) (fun _ => eamTestS)
          id (fun _ => eamTestAlg) +
        8 * qromJointEamMRMProb addStep μ (fun _ => eamTestG) (fun _ => eamTestS) id
          (fun _ => eamTestAlg) (fun _ => eamTestAcc) R +
        8 * qromJointEamMRMProb addStep μ (fun _ => eamTestH) (fun _ => eamTestS) id
          (fun _ => eamTestAlg) (fun _ => eamTestAcc) R : ℝ≥0) ∧
      ((2 * qromJointFindProb addStep μ (fun _ => eamTestH) (fun _ => eamTestS)
          id (fun _ => eamTestAlg) +
        8 * qromJointEamMRMProb addStep μ (fun _ => eamTestG) (fun _ => eamTestS) id
          (fun _ => eamTestAlg) (fun _ => eamTestAcc) R +
        8 * qromJointEamMRMProb addStep μ (fun _ => eamTestH) (fun _ => eamTestS) id
          (fun _ => eamTestAlg) (fun _ => eamTestAcc) R : ℝ≥0) : ℝ) < 1 := by
  intro μ hinit adv R
  have hR2 : R = 2 := rfl
  have hadv : (adv : ℝ) = 1 / 256 := by
    simp only [adv, Game.coe_advantage, succProbability_jointQromGame,
      Fintype.sum_unique, μ, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      eamTest_measureProb_G, eamTest_measureProb_H]
    norm_num
  have htight := NNReal.coe_le_coe.mpr
    (advantage_dseam_o2h_tight addStep μ (fun _ => eamTestG) (fun _ => eamTestH)
      (fun _ => eamTestS) id (fun _ => eamTestAlg) (fun _ => eamTestAcc) 1
      (fun _ _ => le_rfl) hinit (fun _ _ => eamTestAgree))
  have hG2 := eamTest_eamMRM_two_le eamTestG eamTest_mrmTotal_G
  have hH2 := eamTest_eamMRM_two_le eamTestH eamTest_mrmTotal_H
  have hlt :
      ((2 * qromJointFindProb addStep μ (fun _ => eamTestH) (fun _ => eamTestS)
          id (fun _ => eamTestAlg) +
        8 * qromJointEamMRMProb addStep μ (fun _ => eamTestG) (fun _ => eamTestS) id
          (fun _ => eamTestAlg) (fun _ => eamTestAcc) R +
        8 * qromJointEamMRMProb addStep μ (fun _ => eamTestH) (fun _ => eamTestS) id
          (fun _ => eamTestAlg) (fun _ => eamTestAcc) R : ℝ≥0) : ℝ) < 1 := by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, coe_qromJointFindProb,
      coe_qromJointEamMRMProb, Fintype.sum_unique, μ, PMF.pure_apply_self, ENNReal.toReal_one,
      one_mul, hR2, eamTest_findProb]
    linarith
  exact ⟨hadv, hadv ▸ by norm_num, htight, hlt⟩
