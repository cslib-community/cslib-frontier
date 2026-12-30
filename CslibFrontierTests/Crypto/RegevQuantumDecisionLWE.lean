/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Quantum
public import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumDecisionLWE

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FinCases

/-!
# Concrete Witnesses and Non-Vacuity Tests for Post-Quantum Regev Decision-LWE

External `module` client testing:

1. **Falsification / non-vacuity of `PrimeLWE.QuantumPrimeDecisionLWE`:**
   `not_quantumPrimeDecisionLWE_const` refutes `QuantumPrimeDecisionLWE` at degenerate parameters
   `n = 1, m = 1, q = 2, noise = PMF.pure 0` (gap `1 / 4`), routed through
   `QuantumPrimeDecisionLWE.toPrimeDecisionLWE`.
2. **Mid-circuit channel distinguisher and zero-coin solver compilation:**
   A concrete `UniformChannelCircuitFamily` (`testChannelDist`) with Hadamard, `.measure`,
   `.condGate`, and `.reset` exercising `channelDistinguisherLaw_eq_toCircuitFamily`,
   `nativeQuantum_test_ofChannelFamily`, `negligible_uniformCircuitFamily`,
   `negligible_channelCircuitFamily`, and
   `exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver`.
3. **End-to-end concrete unary-polytime prime schedule (`Cslib.bertrandPrime`):**
   Simultaneously satisfies every hypothesis of
   `quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard` and
   `quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard` for a growing prime modulus schedule
   `q κ = Cslib.bertrandPrime (4 * (κ + 1) ^ 2)`.
-/

public section

namespace CslibFrontierTests.Crypto.RegevQuantumDecisionLWE

open Cslib Cslib.Crypto Cslib.Crypto.PrimeLWE Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra
open Cslib.Probability Cslib.ProbComp Cslib.Quantum Filter ProbabilityTheory
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped NNReal Real

/-! ### 1. Falsification / Non-Vacuity Witness for `QuantumPrimeDecisionLWE` -/

private def zeroTargetDist (bits : List Bool) : ProbComp Bool :=
  pure (decide
    (bits = encMatrix 1 2 2 (Matrix.of ![![0, 0]]) ∨
      bits = encMatrix 1 2 2 (Matrix.of ![![0, 1]])))

private def vec1Equiv : ZMod 2 ≃ (Fin 1 → ZMod 2) where
  toFun x _ := x
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := funext fun i => by fin_cases i; rfl

private def mat11Equiv : ZMod 2 ≃ Matrix (Fin 1) (Fin 1) (ZMod 2) where
  toFun a := Matrix.of fun _ _ => a
  invFun A := A 0 0
  left_inv _ := rfl
  right_inv A := by ext i j; fin_cases i; fin_cases j; rfl

private theorem mat11Equiv_apply (a : ZMod 2) (i j : Fin 1) : mat11Equiv a i j = a := rfl

private def mat12Equiv : ZMod 2 × ZMod 2 ≃ Matrix (Fin 1) (Fin 2) (ZMod 2) where
  toFun p := Matrix.of fun _ => ![p.1, p.2]
  invFun M := (M 0 0, M 0 1)
  left_inv p := by cases p; rfl
  right_inv M := by ext i j; fin_cases i; fin_cases j <;> rfl

private theorem zeroTargetDist_encMatrix (M : Matrix (Fin 1) (Fin 2) (ZMod 2)) :
    zeroTargetDist (encMatrix 1 2 2 M) = pure (decide (M 0 0 = 0)) := by
  have hiff : (M = Matrix.of ![![0, 0]] ∨ M = Matrix.of ![![0, 1]]) ↔ M 0 0 = 0 := by
    revert M; decide
  simp only [zeroTargetDist, EmbeddingLike.apply_eq_iff_eq]
  exact congrArg pure (decide_eq_decide.mpr hiff)

private theorem pi_fin1_pure_zero :
    PMF.pi (fun _ : Fin 1 => PMF.pure (0 : ZMod 2)) = PMF.pure (fun _ => 0) := by
  ext e
  have he : (e = fun _ => 0) ↔ e 0 = 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  simp [PMF.pi_apply, PMF.pure_apply, he]

private theorem zeroTargetDist_advantage :
    (Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) 0)
        zeroTargetDist)
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        zeroTargetDist) : ℝ) = 1 / 4 := by
  have hreal : (Game.succProbability (distinguishingGame
      (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) 0)
      zeroTargetDist) : ℝ) = 3 / 4 := by
    rw [Game.coe_succProbability, distinguishingGame_eq_bind, realEnsemble, PMF.monad_bind_eq_bind,
      PMF.bind_map]
    change (((LWE.publicMatrixLaw 1 1 (PMF.pure (0 : ZMod 2))).bind fun M =>
      ProbComp.eval (zeroTargetDist (encMatrix 1 2 2 M))) true).toReal = 3 / 4
    simp only [zeroTargetDist_encMatrix, ProbComp.eval_pure, LWE.publicMatrixLaw,
      pi_fin1_pure_zero, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind]
    rw [← PMF.uniformOfFintype_map_equiv vec1Equiv, ← PMF.uniformOfFintype_map_equiv mat11Equiv]
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_apply, PMF.uniformOfFintype_apply,
      PMF.pure_apply, LWE.publicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.cons_zero,
      vec1Equiv, mat11Equiv_apply, Equiv.coe_fn_mk, add_zero, tsum_fintype, ZMod.card]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), mul_zero, zero_mul, mul_one,
      decide_true, (by decide : decide ((1 : ZMod 2) = 0) = false), Bool.true_eq_false, ↓reduceIte,
      add_zero, Nat.cast_ofNat, ENNReal.inv_two_add_inv_two]
    rw [ENNReal.toReal_add (by norm_num) (ENNReal.mul_ne_top (by norm_num) (by norm_num)),
      ENNReal.toReal_mul]
    norm_num
  have hunif : (Game.succProbability (distinguishingGame
      (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
      zeroTargetDist) : ℝ) = 1 / 2 := by
    rw [Game.coe_succProbability, distinguishingGame_eq_bind, uniformEnsemble,
      PMF.monad_bind_eq_bind, PMF.bind_map]
    change (((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 2) (ZMod 2))).bind fun M =>
      ProbComp.eval (zeroTargetDist (encMatrix 1 2 2 M))) true).toReal = 1 / 2
    simp only [zeroTargetDist_encMatrix, ProbComp.eval_pure]
    rw [← PMF.uniformOfFintype_map_equiv mat12Equiv, ← PMF.uniformOfFintype_prod]
    simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def, PMF.bind_apply,
      PMF.uniformOfFintype_apply, PMF.pure_apply, mat12Equiv, Equiv.coe_fn_mk, Matrix.of_apply,
      Matrix.cons_val_zero, tsum_fintype, ZMod.card]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    norm_num [ENNReal.toReal_add, ENNReal.toReal_mul]
  rw [Game.coe_advantage, hreal, hunif]
  norm_num

/-- Non-vacuity / falsification witness for `PrimeLWE.QuantumPrimeDecisionLWE`: at fixed
degenerate parameters `n = 1, m = 1, q = 2` and zero noise, `zeroTargetDist` achieves constant
advantage `1 / 4`, refuting `QuantumPrimeDecisionLWE` via `toPrimeDecisionLWE`. -/
theorem not_quantumPrimeDecisionLWE_const :
    ¬ QuantumPrimeDecisionLWE (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) := by
  intro hq
  have hdec := hq.toPrimeDecisionLWE
  have hD : IsPPT encBool (fun _ => zeroTargetDist) :=
    (ComputableInPolyTime.decide_or
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const (encMatrix 1 2 2 (Matrix.of ![![0, 0]]))))
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const (encMatrix 1 2 2 (Matrix.of ![![0, 1]]))))).isPPTOn
  have hneg := hdec (fun _ => zeroTargetDist) hD
  have hconst : ∀ κ, Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) κ)
        zeroTargetDist)
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) κ)
        zeroTargetDist) = (4⁻¹ : ℝ≥0) := fun _ => by
    apply NNReal.coe_injective
    change (Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) 0)
        zeroTargetDist)
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        zeroTargetDist) : ℝ) = (4⁻¹ : ℝ)
    simpa only [one_div] using zeroTargetDist_advantage
  obtain ⟨N, hN⟩ :=
    ((hneg 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 4⁻¹))).exists
  simp only [pow_zero, one_mul, hconst] at hN
  exact lt_irrefl _ hN

/-! ### 2. Channel Distinguisher Bridge and Zero-Coin Solver Compilation Witnesses -/

/-- Concrete 2-qubit+ `UniformChannelCircuitFamily` executing Hadamard, mid-circuit `.measure`,
classically controlled `.condGate`, and `.reset`. -/
def testChannelDist : UniformChannelCircuitFamily where
  width w := max w 2
  ops _ :=
    [ .unitary ⟨false, ⟨true, 0, []⟩⟩,
      .measure 0,
      .condGate 0 ⟨false, ⟨false, 1, []⟩⟩,
      .reset 1 ]
  computableInPolyTime_width := unary_max' id' (const 2)
  computableInPolyTime_ops := const _
  le_width w := le_max_left w 2
  width_pos w := lt_of_lt_of_le (by decide : 0 < 2) (le_max_right w 2)
  wellFormed w op hop := by
    have hw : 2 ≤ max w 2 := le_max_right w 2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl
    · simp only [ChannelOpCode.WellFormed, PhaseGateCode.WellFormed, GateCode.WellFormed]
      exact ⟨by omega, trivial⟩
    · simp only [ChannelOpCode.WellFormed]; omega
    · simp only [ChannelOpCode.WellFormed, PhaseGateCode.WellFormed, GateCode.WellFormed,
        PhaseGateCode.qubits, GateCode.qubits]
      exact ⟨by omega, ⟨by decide, by decide, fun i hi => by simp at hi; omega⟩, by decide⟩
    · simp only [ChannelOpCode.WellFormed]; omega

/-- Concrete witness exercising `channelDistinguisherLaw_eq_toCircuitFamily`,
`nativeQuantum_test_ofChannelFamily`, `negligible_uniformCircuitFamily`, and
`negligible_channelCircuitFamily`. -/
theorem witness_channel_and_unitary_distinguisher_bridges {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))] {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    (h : QuantumPrimeDecisionLWE n m q noise) :
    NativeQuantum.test (UniformOracleCircuitFamily.ofCircuitFamily testChannelDist.toCircuitFamily)
        1 [true, false] =
      channelDistinguisherLaw testChannelDist 1 [true, false] ∧
    Negligible (fun κ => Game.advantage
      ((realEnsemble n m q noise κ).bind
        (quantumDistinguisherLaw testChannelDist.toCircuitFamily κ))
      ((uniformEnsemble n m q κ).bind
        (quantumDistinguisherLaw testChannelDist.toCircuitFamily κ))) ∧
    Negligible (fun κ => Game.advantage
      ((realEnsemble n m q noise κ).bind (channelDistinguisherLaw testChannelDist κ))
      ((uniformEnsemble n m q κ).bind (channelDistinguisherLaw testChannelDist κ))) :=
  ⟨nativeQuantum_test_ofChannelFamily testChannelDist 1 [true, false],
    h.negligible_uniformCircuitFamily testChannelDist.toCircuitFamily,
    h.negligible_channelCircuitFamily testChannelDist⟩

/-- Concrete zero-coin `QuantumLWESolverCircuit` for `n = 1, q = 2, g = 0, m = 1`, exercising
`exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver`. -/
def trivialZeroCoinSolver :
    QuantumLWESolverCircuit encUnary (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => 1) where
  coinLen _ := 0
  width _ := 2
  outOff _ := 0
  gates _ := [⟨true, 0, []⟩]
  hcoinLen := const 0
  hwidth := const 2
  houtOff := const 0
  hgates := const _
  hin_le _ _ := by decide
  hout_le _ _ := by decide
  hwellFormed _ g hg := by
    simp only [List.mem_singleton] at hg
    subst hg
    simp [GateCode.WellFormed]

/-- Exact fixed-width `UniformCircuitFamily` compilation witness for `trivialZeroCoinSolver`. -/
theorem witness_zeroCoin_compiler_exact :
    ∃ F : UniformCircuitFamily,
      quantumTorusLWESolverPMF F 2 1 2 0 1 [([1], 0)] =
        trivialZeroCoinSolver.evalPMF 2 [([1], 0)] := by
  obtain ⟨F, hF⟩ := exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver (const 1) (const 2)
    (const 1) trivialZeroCoinSolver (fun _ => rfl)
  exact ⟨F, hF 2 [([1], 0)]⟩

/-! ### 3. Concrete Prime-Modulus Schedule Instantiating End-to-End Post-Quantum Reductions -/

/-- Unary-polytime growing prime schedule `q κ = Cslib.bertrandPrime (4 * (κ + 1) ^ 2)`. -/
@[expose] def primeScheduleQ (κ : ℕ) : ℕ :=
  Cslib.bertrandPrime (4 * (κ + 1) ^ 2)

instance primeScheduleQ_prime (κ : ℕ) : Fact (Nat.Prime (primeScheduleQ κ)) :=
  ⟨(Cslib.bertrandPrime_spec (by positivity : 4 * (κ + 1) ^ 2 ≠ 0)).1⟩

private theorem primeSchedule_bounds (κ : ℕ) :
    let n : ℕ := κ + 1
    let alphaSq : ℚ := 1 / ((κ + 1 : ℕ) : ℚ)
    let γGap : ℝ := 16 * ((κ + 1 : ℕ) : ℝ) ^ 2
    2 * √(n : ℝ) ≤ √(alphaSq : ℝ) * (primeScheduleQ κ : ℝ) ∧
    16 * (n : ℝ) ≤ √(alphaSq : ℝ) * γGap := by
  intro n alphaSq γGap
  have hk : (1 : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos κ
  have hpos : (0 : ℝ) < √((κ + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq : √(alphaSq : ℝ) = 1 / √((κ + 1 : ℕ) : ℝ) := by simp [alphaSq]
  have hq_gt : 4 * (κ + 1) ^ 2 < primeScheduleQ κ :=
    (Cslib.bertrandPrime_spec (by positivity : 4 * (κ + 1) ^ 2 ≠ 0)).2.1
  have hqR : 4 * ((κ + 1 : ℕ) : ℝ) ^ 2 ≤ (primeScheduleQ κ : ℝ) := by
    have hle : 4 * (κ + 1) ^ 2 ≤ primeScheduleQ κ := hq_gt.le
    exact_mod_cast hle
  have hsqrt_le : √((κ + 1 : ℕ) : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  refine ⟨?_, ?_⟩
  · rw [hsq, one_div_mul_eq_div, le_div_iff₀ hpos, mul_assoc, Real.mul_self_sqrt (by positivity)]
    nlinarith
  · rw [hsq, one_div_mul_eq_div, le_div_iff₀ hpos]
    dsimp only [n, γGap]
    nlinarith

/-- Concrete end-to-end instantiation of `quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard` and
`quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard` at the growing unary-polytime prime
schedule `n κ = κ + 1`, `q κ = Cslib.bertrandPrime (4 * (κ + 1) ^ 2)`, `m κ = κ + 1`,
`alphaSq κ = 1 / (κ + 1)`. -/
theorem witness_end_to_end_prime_schedule :
    let n : ℕ → ℕ := fun κ => κ + 1
    let m : ℕ → ℕ := fun κ => κ + 1
    let alphaSq : ℕ → ℚ := fun κ => 1 / ((κ + 1 : ℕ) : ℚ)
    let γSIVP : ℕ → ℝ := fun κ => ((κ + 1 : ℕ) : ℝ) ^ 2 * √(Real.log ((κ : ℝ) + 2))
    let γGap : ℕ → ℝ := fun κ => 16 * ((κ + 1 : ℕ) : ℝ) ^ 2
    (WorstCaseQuantumSIVPHard n γSIVP →
      QuantumPrimeDecisionLWE n m primeScheduleQ
        fun κ => roundedGaussian (primeScheduleQ κ) √(alphaSq κ : ℝ)) ∧
    (GapSVP.WorstCaseQuantumHard n γGap →
      QuantumPrimeDecisionLWE n m primeScheduleQ
        fun κ => roundedGaussian (primeScheduleQ κ) √(alphaSq κ : ℝ)) := by
  intro n m alphaSq γSIVP γGap
  have hn_pt : ComputableInPolyTime n encUnary encUnary := unary_add' id' (const 1)
  have hq_pt : ComputableInPolyTime primeScheduleQ encUnary encUnary := by
    unfold primeScheduleQ
    exact unary_bertrandPrime (by realize_ppt)
  have hα_pt : ComputableInPolyTime alphaSq encUnary encRat := by
    have _ := rat_natCast.comp (unary_to_binary.comp hn_pt)
    realize_ppt [alphaSq]
  have hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ := fun c =>
    (Nat.eventually_add_mul_log_add_le 0 c 1 Nat.one_lt_two).mono fun κ hκ => by
      dsimp only [n]
      omega
  have hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1 := Eventually.of_forall fun κ =>
    div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos κ) (by positivity)
  have hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (primeScheduleQ κ : ℝ) :=
    Eventually.of_forall fun κ => (primeSchedule_bounds κ).1
  have hγSIVP : ∀ C : ℝ, ∀ᶠ κ in atTop,
      C * (n κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) ≤ √(alphaSq κ : ℝ) * γSIVP κ := fun C => by
    filter_upwards [eventually_ge_atTop (Nat.ceil (max C 0) ^ 2)] with κ hκ
    have hC_le : C ≤ √((κ + 1 : ℕ) : ℝ) := by
      have h1 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (max C 0) : ℝ)) ^ 2 ≤ ((κ + 1 : ℕ) : ℝ) := by
        have hnat : Nat.ceil (max C 0) ^ 2 ≤ κ + 1 := by omega
        exact_mod_cast hnat
      exact (le_max_left C 0).trans (h1.trans ((Real.le_sqrt (Nat.cast_nonneg _)
        (by positivity)).mpr h2))
    have hsq : √(alphaSq κ : ℝ) = 1 / √((κ + 1 : ℕ) : ℝ) := by simp [alphaSq]
    have hpos : (0 : ℝ) < √((κ + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hprod : √(alphaSq κ : ℝ) * γSIVP κ =
        √((κ + 1 : ℕ) : ℝ) * (n κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) := by
      rw [hsq]
      dsimp only [n, γSIVP]
      field_simp [hpos.ne']
      rw [Real.sq_sqrt (by positivity)]
    rw [hprod]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (by positivity))
      (Real.sqrt_nonneg _)
  have hγGap : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γGap κ :=
    Eventually.of_forall fun κ => (primeSchedule_bounds κ).2
  exact ⟨quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard hn_pt hq_pt hn_pt hα_pt hn_grow hα
      hαq hγSIVP,
    quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard hn_pt hq_pt hn_pt hα_pt hn_grow hα
      hαq hγGap⟩

end CslibFrontierTests.Crypto.RegevQuantumDecisionLWE
