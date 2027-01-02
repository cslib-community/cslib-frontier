/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Lattice.QuantumLatticeHardness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.QuantumCompiler
import CslibFrontier.Crypto.Computational.Lattice.LLLPolyTime
import CslibFrontier.Crypto.Computational.Lattice.Regev2009Headlines
import CslibFrontier.Crypto.Computational.Lattice.RegevDecisionLWE
import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumDecisionLWE
import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleReduction
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for Quantum Lattice Hardness and Regev Decision-LWE

External `module` client verifying non-vacuity and boundary behavior of
`Cslib.Crypto.WorstCaseQuantumSIVPHard`, `Cslib.Crypto.GapSVP.WorstCaseQuantumHard`,
`CslibFrontier.Crypto.Computational.Lattice.RegevDecisionLWE`,
`CslibFrontier.Crypto.Computational.Lattice.RegevQuantumDecisionLWE`, and
`CslibFrontier.Crypto.Computational.Lattice.Regev2009Headlines`:

* **Subunit-factor refutations:** both `WorstCaseQuantumSIVPHard` and
  `GapSVP.WorstCaseQuantumHard` fail at `γ = 1 / 2`.
* **Dimension-`0` and dimension-`1` `WorstCaseQuantumSIVPHard` refutations:** witnessed directly
  by the input-reading deterministic `IsHybridQPTOn` identity solver `fun inp => PMF.pure
  inp.basisB` (which returns the input `1 × 1` full-rank basis as an exact `SIVP_1` solution).
* **Rank-`0`, dimension-`1`, and exponential-factor `GapSVP.WorstCaseQuantumHard` refutations:**
  rank `0` via the constant `true` `IsHybridQPTOn` algorithm, and arbitrary positive rank schedules
  `n` with `γ κ = (√2) ^ (n κ - 1)` (in particular `n = 1, γ = 1`) via the input-reading
  `IsHybridQPTOn` LLL decider `LLL.lllGapSVPDecide`.
* **Monotonicity, disjointness, and classical-hardness projections:** concrete checks of `.anti`,
  `.eventually_disjoint`, `.worstCaseSIVPHard`, and `.worstCaseHard`.
* **Concrete polynomial-modulus prime schedule instantiation:** end-to-end instantiation of
  `primeDecisionLWE_of_worstCaseQuantumSIVPHard`,
  `primeDecisionLWE_of_gapSVP_worstCaseQuantumHard`,
  `primeSearchLWE_of_worstCaseQuantumSIVPHard`,
  `primeSearchLWE_of_gapSVP_worstCaseQuantumHard`,
  `quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard`, and
  `quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard` in the computational regime
  `m κ = 4 * (κ + 2)`, `alphaSq κ = 1 / (κ + 2)^2`,
  `q κ = Cslib.bertrandPrime (2 * (κ + 2)^2)`, together with concrete mid-circuit channel
  distinguisher bridges and zero-coin solver compilation checks.
* **Rank-indexed `#23186` headline witnesses (`Regev2009Headlines`):** end-to-end instantiation
  closing all five `#23186` premise gaps on `testPrimeQ` with single width `1 / (n + 2)`,
  `1 / (n + 1)` success, mid-circuit channel `testChannelDist`, and an embedded classical
  `IsPPTOn` solver across fine-grid torus `Ψ_α`, discretized `Ψ̄_α`, and post-quantum/classical
  prime Decision-LWE.
-/

public section

namespace CslibFrontierTests.Crypto.QuantumLatticeHardness

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Quantum
open Filter ProbabilityTheory Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped Real

/-! ### 1. Falsification Witnesses for `WorstCaseQuantumSIVPHard` -/

/-- A subunit approximation factor fails `WorstCaseQuantumSIVPHard` via the eventual `1 ≤ γ κ`
guard. -/
theorem not_worstCaseQuantumSIVPHard_subunit (n : ℕ → ℕ) :
    ¬ WorstCaseQuantumSIVPHard n (fun _ => 1 / 2) := by
  intro h
  obtain ⟨_, hbad⟩ := h.1.exists
  norm_num at hbad

/-- Any full-rank `1 × 1` integer basis `B` is itself an exact `SIVP_1` solution on
`intLattice B`. -/
private theorem sivp_one_of_dim_one (B : Matrix (Fin 1) (Fin 1) ℤ) (hB : B.det ≠ 0) :
    SIVP.IsSolution 1 (intLattice B) (intColCast B B hB) := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have hli : LinearIndependent ℝ (intColCast B B hB) :=
    (linearIndependent_equiv (finCongr (finrank_intLattice hB))).mpr
      ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB)
  have hmem : ∀ i, intColCast B B hB i ∈ intLattice B := fun i =>
    Submodule.subset_span ⟨Fin.cast (finrank_intLattice hB) i, rfl⟩
  have hLne : intLattice B ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨intCol B 0, Submodule.subset_span ⟨0, rfl⟩,
      ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB).ne_zero 0⟩
  have hmin_ge : ‖intCol B 0‖ ≤ ZLattice.minimum (intLattice B) := by
    refine (ZLattice.le_minimum_iff hLne).mpr fun v hv hv0 => ?_
    have hrange : Set.range (intCol B) = {intCol B 0} := by
      ext x
      simp [Fin.exists_fin_one, eq_comm]
    have hv_span : v ∈ Submodule.span ℤ ({intCol B 0} : Set (EuclideanSpace ℝ (Fin 1))) := by
      simpa [intLattice, hrange] using hv
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
    have hk : k ≠ 0 := fun h => hv0 (by simp [h])
    rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
    cast_nlinarith [Int.one_le_abs hk, norm_nonneg (intCol B 0)]
  have hlam_ge :
      ‖intCol B 0‖ ≤
        ZLattice.successiveMinimum (intLattice B) (Module.finrank ℤ (intLattice B)) :=
    hmin_ge.trans (ZLattice.minimum_le_successiveMinimum (intLattice B) hLne
      (by rw [finrank_intLattice hB])
      (by rw [finrank_intLattice hB, finrank_euclideanSpace_fin]))
  refine ⟨hli, hmem, fun i => ?_⟩
  have hi : Fin.cast (finrank_intLattice hB) i = 0 := Subsingleton.elim _ _
  simp only [intColCast, Function.comp_apply, hi, one_mul]
  exact hlam_ge

/-- Non-vacuity witness: `WorstCaseQuantumSIVPHard` fails at dimension `1` and factor `1`,
refuted directly by the input-reading `IsHybridQPTOn` identity solver
`fun inp => PMF.pure inp.basisB`. -/
theorem not_worstCaseQuantumSIVPHard_dim_one :
    ¬ WorstCaseQuantumSIVPHard (fun _ => 1) (fun _ => 1) := by
  intro hHard
  have hQPT : IsHybridQPTOn GIVPInput.enc IntTable.enc
      (fun inp : GIVPInput => PMF.pure inp.basisB) :=
    (GIVPInput.enc_basisB_polyTime (id' (encIn := GIVPInput.enc))).isHybridQPTOn
  refine hHard.2 (fun inp => PMF.pure inp.basisB) hQPT (Frequently.of_forall fun κ B hB => ?_)
  have hmem :
      RowTable.ofMatrix B ∈
        {T | ∃ S : Matrix (Fin 1) (Fin 1) ℤ, T = RowTable.ofMatrix S ∧
          SIVP.IsSolution 1 (intLattice B) (intColCast B S hB)} :=
    ⟨B, rfl, sivp_one_of_dim_one B hB⟩
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_left hmem, ENNReal.toReal_one]
  norm_num

/-- Boundary witness: `WorstCaseQuantumSIVPHard` fails at dimension `0` for every factor `γ`. -/
theorem not_worstCaseQuantumSIVPHard_dim_zero (γ : ℕ → ℝ) :
    ¬ WorstCaseQuantumSIVPHard (fun _ => 0) γ := by
  intro hHard
  have hQPT : IsHybridQPTOn GIVPInput.enc IntTable.enc
      (fun inp : GIVPInput => PMF.pure inp.basisB) :=
    (GIVPInput.enc_basisB_polyTime (id' (encIn := GIVPInput.enc))).isHybridQPTOn
  refine hHard.2 (fun inp => PMF.pure inp.basisB) hQPT (Frequently.of_forall fun κ B hB => ?_)
  have hsol : SIVP.IsSolution (γ κ) (intLattice B) (intColCast B B hB) :=
    ⟨by
        have : IsEmpty (Fin (Module.finrank ℤ (intLattice B))) :=
          ⟨fun i => (Fin.cast (finrank_intLattice hB) i).elim0⟩
        exact linearIndependent_empty_type,
      fun i => (Fin.cast (finrank_intLattice hB) i).elim0,
      fun i => (Fin.cast (finrank_intLattice hB) i).elim0⟩
  have hmem :
      RowTable.ofMatrix B ∈
        {T | ∃ S : Matrix (Fin 0) (Fin 0) ℤ, T = RowTable.ofMatrix S ∧
          SIVP.IsSolution (γ κ) (intLattice B) (intColCast B S hB)} :=
    ⟨B, rfl, hsol⟩
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_left hmem, ENNReal.toReal_one]
  norm_num

/-! ### 2. Falsification Witnesses for `GapSVP.WorstCaseQuantumHard` -/

/-- A subunit approximation factor fails `GapSVP.WorstCaseQuantumHard` via the eventual `1 ≤ γ κ`
guard. -/
theorem not_gapSVP_worstCaseQuantumHard_subunit (n : ℕ → ℕ) :
    ¬ GapSVP.WorstCaseQuantumHard n (fun _ => 1 / 2) := by
  intro h
  obtain ⟨_, hbad⟩ := h.1.exists
  norm_num at hbad

/-- Non-vacuity witness at rank `0`: every rank-`0` lattice is `⊥` with `λ₁(⊥) = 0`, so the
constant `IsHybridQPTOn` solver `fun _ => PMF.pure true` refutes
`GapSVP.WorstCaseQuantumHard (fun _ => 0) γ` for every `γ`. -/
theorem not_gapSVP_worstCaseQuantumHard_rank_zero (γ : ℕ → ℝ) :
    ¬ GapSVP.WorstCaseQuantumHard (fun _ => 0) γ := by
  intro hHard
  refine hHard.2 (fun _ => PMF.pure true) (const true).isHybridQPTOn ?_
  refine (hHard.1.mono fun κ hγκ B _ distSq _ => ?_).frequently
  have hbot : intLattice B = ⊥ := Submodule.eq_bot_of_subsingleton
  have hcorrect : GapSVP.IsCorrect (γ κ) (intLattice B) (Real.sqrt (distSq : ℝ)) true := by
    refine ⟨fun _ => rfl, fun hno => absurd hno ?_⟩
    rw [GapSVP.IsNo, hbot, ZLattice.minimum_bot, not_lt]
    exact mul_nonneg (zero_le_one.trans hγκ) (Real.sqrt_nonneg _)
  rw [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, ite_eq_left hcorrect, ENNReal.toReal_one]
  norm_num

/-- Input-reading non-vacuity witness across arbitrary positive rank schedules `n`: the certified
`IsHybridQPTOn` LLL decider `LLL.lllGapSVPDecide` solves `GapSVP_{(√2) ^ (n κ - 1)}` with
probability `1` on every full-rank integer lattice, refuting `GapSVP.WorstCaseQuantumHard`
whenever `(√2) ^ (n κ - 1) ≤ γ κ` (in particular at dimension `1`, factor `1`). -/
theorem not_gapSVP_worstCaseQuantumHard_of_lll_factor {n : ℕ → ℕ} {γ : ℕ → ℝ}
    (hn : ∀ κ, 1 ≤ n κ) (hγ : ∀ κ, Real.sqrt 2 ^ (n κ - 1) ≤ γ κ) :
    ¬ GapSVP.WorstCaseQuantumHard n γ := by
  intro hHard
  have hQPT : IsHybridQPTOn GapSVPInput.enc encBool
      (fun inp => PMF.pure (LLL.lllGapSVPDecide inp)) :=
    LLL.computableInPolyTime_lllGapSVPDecide.isHybridQPTOn
  refine hHard.2 (fun inp => PMF.pure (LLL.lllGapSVPDecide inp)) hQPT ?_
  refine Frequently.of_forall fun κ B hB distSq hd => ?_
  have hlll : ∀ {m : ℕ}, 1 ≤ m → ∀ (M : Matrix (Fin m) (Fin m) ℤ), M.det ≠ 0 →
      GapSVP.IsCorrect (Real.sqrt 2 ^ (m - 1)) (intLattice M) (Real.sqrt (distSq : ℝ))
        (LLL.lllGapSVPDecide ⟨κ, RowTable.ofMatrix M, distSq⟩) := by
    intro m hm M hM
    cases m with
    | zero => omega
    | succ k => exact LLL.isCorrect_lllGapSVPDecide hM κ hd.le
  have hcorrect : GapSVP.IsCorrect (γ κ) (intLattice B) (Real.sqrt (distSq : ℝ))
      (LLL.lllGapSVPDecide ⟨κ, RowTable.ofMatrix B, distSq⟩) :=
    (hlll (hn κ) B hB).mono (hγ κ) (Real.sqrt_nonneg _)
  rw [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, ite_eq_left hcorrect, ENNReal.toReal_one]
  norm_num

/-- Dimension-`1`, factor-`1` specialization of `not_gapSVP_worstCaseQuantumHard_of_lll_factor`. -/
theorem not_gapSVP_worstCaseQuantumHard_dim_one :
    ¬ GapSVP.WorstCaseQuantumHard (fun _ => 1) (fun _ => 1) :=
  not_gapSVP_worstCaseQuantumHard_of_lll_factor (fun _ => le_rfl) fun _ => by norm_num

/-! ### 3. Monotonicity, Disjointness, and Classical Projections -/

/-- Monotonicity and classical projection of `WorstCaseQuantumSIVPHard`. -/
example {n : ℕ → ℕ} (h : WorstCaseQuantumSIVPHard n fun κ => ((κ + 1 : ℕ) : ℝ) ^ 2) :
    WorstCaseSIVPHard n fun κ => ((κ + 1 : ℕ) : ℝ) :=
  (h.anti (Eventually.of_forall fun κ => by exact_mod_cast Nat.succ_pos κ |>.nat_succ_le)
    (Eventually.of_forall fun κ =>
      le_self_pow₀ (by exact_mod_cast Nat.succ_pos κ |>.nat_succ_le)
        two_ne_zero)).worstCaseSIVPHard

/-- Monotonicity, promise disjointness, and classical projection of
`GapSVP.WorstCaseQuantumHard`. -/
example {n : ℕ → ℕ} (h : GapSVP.WorstCaseQuantumHard n fun κ => ((κ + 1 : ℕ) : ℝ) ^ 2) :
    GapSVP.WorstCaseHard n (fun κ => ((κ + 1 : ℕ) : ℝ)) ∧
    ∀ᶠ κ in atTop, ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) (d : ℝ),
      ¬ (GapSVP.IsYes L d ∧ GapSVP.IsNo ((κ + 1 : ℕ) : ℝ) L d) := by
  have h' : GapSVP.WorstCaseQuantumHard n fun κ => ((κ + 1 : ℕ) : ℝ) :=
    h.anti (Eventually.of_forall fun κ => by exact_mod_cast Nat.succ_pos κ |>.nat_succ_le)
      (Eventually.of_forall fun κ =>
        le_self_pow₀ (by exact_mod_cast Nat.succ_pos κ |>.nat_succ_le) two_ne_zero)
  exact ⟨h'.worstCaseHard, h'.eventually_disjoint⟩

/-! ### 4. Concrete Prime Schedule, Channel Bridge, and Zero-Coin Compiler Witnesses -/

private def testPrimeQ (κ : ℕ) : ℕ :=
  Cslib.bertrandPrime (2 * ((κ + 2) * (κ + 2)))

private instance (κ : ℕ) : Fact (Nat.Prime (testPrimeQ κ)) :=
  ⟨(Cslib.bertrandPrime_spec (B := 2 * ((κ + 2) * (κ + 2))) (by positivity)).1⟩

/-- Concrete 2-qubit+ `UniformChannelCircuitFamily` executing Hadamard, mid-circuit `.measure`,
classically controlled `.condGate`, and `.reset` on wire `1`. -/
private def testChannelDist : UniformChannelCircuitFamily where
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

/-- Concrete zero-coin `QuantumLWESolverCircuit` for `n = 1, q = 2, g = 0, m = 1`, exercising
`exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver`. -/
private def trivialZeroCoinSolver :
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

/-- Exact fixed-width `UniformCircuitFamily` compilation witness for `trivialZeroCoinSolver` and
decision-law agreement for `testChannelDist`. -/
private theorem witness_channel_bridge_and_zeroCoin_compiler :
    NativeQuantum.test
        (UniformOracleCircuitFamily.ofCircuitFamily testChannelDist.toCircuitFamily)
        1 [true, false] =
      PrimeLWE.channelDistinguisherLaw testChannelDist 1 [true, false] ∧
    ∃ F : UniformCircuitFamily,
      quantumTorusLWESolverPMF F 2 1 2 0 1 [([1], 0)] =
        trivialZeroCoinSolver.evalPMF 2 [([1], 0)] := by
  obtain ⟨F, hF⟩ := PrimeLWE.exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver
    (const 1) (const 2) (const 1) trivialZeroCoinSolver (fun _ => rfl)
  exact ⟨by rw [PrimeLWE.nativeQuantum_test_ofCircuitFamily,
      PrimeLWE.channelDistinguisherLaw_eq_toCircuitFamily], ⟨F, hF 2 [([1], 0)]⟩⟩

/-- Concrete instantiation of all six classical and post-quantum `PrimeDecisionLWE`,
`PrimeSearchLWE`, and `QuantumPrimeDecisionLWE` contrapositive hardness theorems in the
computational regime `n κ = κ`, `m κ = 4 * (κ + 2)`, `q κ = testPrimeQ κ ≤ 4 * (κ + 2)^2`, and
`alphaSq κ = 1 / (κ + 2)^2`, together with `negligible_uniformCircuitFamily` and
`negligible_channelCircuitFamily` on `testChannelDist`. -/
private theorem test_regevDecisionLWE_concrete_schedule
    (hSIVP : WorstCaseQuantumSIVPHard id
      fun κ => (κ : ℝ) * ((κ : ℝ) + 2) * Real.log ((κ : ℝ) + 2))
    (hGap : GapSVP.WorstCaseQuantumHard id fun κ => 16 * (κ : ℝ) * ((κ : ℝ) + 2)) :
    let m : ℕ → ℕ := fun κ => 4 * (κ + 2)
    let alphaSq : ℕ → ℚ := fun κ => 1 / ((κ + 2 : ℕ) : ℚ) ^ 2
    let noise : (κ : ℕ) → PMF (ZMod (testPrimeQ κ)) :=
      fun κ => roundedGaussian (testPrimeQ κ) √(alphaSq κ : ℝ)
    PrimeLWE.PrimeDecisionLWE id m testPrimeQ noise ∧
    PrimeLWE.PrimeSearchLWE id m testPrimeQ noise ∧
    PrimeLWE.QuantumPrimeDecisionLWE id m testPrimeQ noise ∧
    Negligible (fun κ => Game.advantage
      ((PrimeLWE.realEnsemble id m testPrimeQ noise κ).bind
        (PrimeLWE.quantumDistinguisherLaw testChannelDist.toCircuitFamily κ))
      ((PrimeLWE.uniformEnsemble id m testPrimeQ κ).bind
        (PrimeLWE.quantumDistinguisherLaw testChannelDist.toCircuitFamily κ))) ∧
    Negligible (fun κ => Game.advantage
      ((PrimeLWE.realEnsemble id m testPrimeQ noise κ).bind
        (PrimeLWE.channelDistinguisherLaw testChannelDist κ))
      ((PrimeLWE.uniformEnsemble id m testPrimeQ κ).bind
        (PrimeLWE.channelDistinguisherLaw testChannelDist κ))) := by
  intro m alphaSq noise
  have hk2 : ComputableInPolyTime (fun κ => κ + 2) encUnary encUnary := by realize_ppt
  have _ : ComputableInPolyTime (fun κ => ((κ + 2 : ℕ) : ℚ)) encUnary encRat :=
    rat_natCast.comp (unary_to_binary.comp hk2)
  have hq_pt : ComputableInPolyTime testPrimeQ encUnary encUnary :=
    unary_bertrandPrime (by realize_ppt)
  have hm_pt : ComputableInPolyTime m encUnary encUnary := by realize_ppt [m]
  have hα_pt : ComputableInPolyTime alphaSq encUnary encRat := by realize_ppt [alphaSq]
  have hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ id κ := fun c =>
    (Nat.eventually_add_mul_log_add_le 0 c 1 Nat.one_lt_two).mono fun _ h => by
      simpa only [zero_add, id_eq] using h
  have hsqrt (κ : ℕ) : √((alphaSq κ : ℚ) : ℝ) = 1 / ((κ : ℝ) + 2) := by
    simp [alphaSq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (κ : ℝ) + 2)]
  have hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1 := Eventually.of_forall fun κ =>
    div_le_one_of_le₀ (by
      have h2 : (2 : ℚ) ≤ ((κ + 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ κ + 2)
      nlinarith) (by positivity)
  have hαq : ∀ᶠ κ in atTop, 2 * √((id κ : ℕ) : ℝ) ≤ √(alphaSq κ : ℝ) * (testPrimeQ κ : ℝ) :=
    Eventually.of_forall fun κ => by
      have hlo : 2 * ((κ : ℝ) + 2) ^ 2 < (testPrimeQ κ : ℝ) := by
        have h := (Cslib.bertrandPrime_spec (B := 2 * ((κ + 2) * (κ + 2))) (by positivity)).2.1
        dsimp only [testPrimeQ]
        exact_mod_cast (by nlinarith :
          2 * (κ + 2) ^ 2 < Cslib.bertrandPrime (2 * ((κ + 2) * (κ + 2))))
      have hsk : √(κ : ℝ) ≤ (κ : ℝ) + 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      rw [hsqrt, one_div_mul_eq_div, le_div_iff₀ (by positivity), id_eq]
      nlinarith
  have hγ_sivp : ∀ C : ℝ, ∀ᶠ κ in atTop,
      C * ((id κ : ℕ) : ℝ) * √(Real.log ((κ : ℝ) + 2)) ≤
        √(alphaSq κ : ℝ) * ((κ : ℝ) * ((κ : ℝ) + 2) * Real.log ((κ : ℝ) + 2)) := fun C => by
    have htend : Tendsto (fun κ : ℕ => √(Real.log ((κ : ℝ) + 2))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp <| Real.tendsto_log_atTop.comp <|
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    filter_upwards [htend.eventually_ge_atTop C] with κ hC
    rw [hsqrt, id_eq, show 1 / ((κ : ℝ) + 2) * ((κ : ℝ) * ((κ : ℝ) + 2) * Real.log ((κ : ℝ) + 2)) =
        √(Real.log ((κ : ℝ) + 2)) * (κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) by
      field_simp [show (κ : ℝ) + 2 ≠ 0 by positivity]
      rw [Real.sq_sqrt (Real.log_nonneg (by linarith))]]
    gcongr
  have hγ_gap : ∀ᶠ κ in atTop,
      16 * ((id κ : ℕ) : ℝ) ≤ √(alphaSq κ : ℝ) * (16 * (κ : ℝ) * ((κ : ℝ) + 2)) :=
    Eventually.of_forall fun κ => by
      rw [hsqrt, id_eq]
      exact le_of_eq (by field_simp [show (κ : ℝ) + 2 ≠ 0 by positivity])
  have _ := primeDecisionLWE_of_gapSVP_worstCaseQuantumHard id' hq_pt hm_pt hα_pt hn_grow hα hαq
    hγ_gap hGap
  have _ := primeSearchLWE_of_worstCaseQuantumSIVPHard id' (unary_to_binary.comp' hq_pt) hm_pt
    hα_pt hn_grow hα hαq hγ_sivp hSIVP
  have hQGap := quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard id' hq_pt hm_pt hα_pt hn_grow
    hα hαq hγ_gap hGap
  have hQSIVP := quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard id' hq_pt hm_pt hα_pt hn_grow
    hα hαq hγ_sivp hSIVP
  exact ⟨primeDecisionLWE_of_worstCaseQuantumSIVPHard id' hq_pt hm_pt hα_pt hn_grow hα hαq
      hγ_sivp hSIVP,
    primeSearchLWE_of_gapSVP_worstCaseQuantumHard id' (unary_to_binary.comp' hq_pt) hm_pt hα_pt
      hn_grow hα hαq hγ_gap hGap,
    hQSIVP,
    hQGap.negligible_uniformCircuitFamily testChannelDist.toCircuitFamily,
    hQSIVP.negligible_channelCircuitFamily testChannelDist⟩

/-! ### 5. End-to-End Witnesses for Regev (2009) Rank-Indexed Headlines (`#23186`) -/

section RankHeadlines

open Cslib.Crypto.LWE.TorusGrid Cslib.Crypto.PrimeLWE Cslib.ProbComp
open scoped NNReal

private theorem testPrimeQ_rankSchedule_bounds :
    let m : ℕ → ℕ := fun n => 4 * (n + 2)
    let p : ℕ → ℕ := fun n => n + 1
    let alphaSq : ℕ → ℚ := fun n => 1 / ((n + 2 : ℕ) : ℚ) ^ 2
    ComputableInPolyTime testPrimeQ encUnary encUnary ∧
    ComputableInPolyTime m encUnary encUnary ∧
    ComputableInPolyTime p encUnary encUnary ∧
    ComputableInPolyTime alphaSq encUnary encRat ∧
    (∀ᶠ n in atTop, 0 < p n) ∧
    (∀ᶠ n in atTop, alphaSq n ≤ 1) ∧
    (∀ᶠ n : ℕ in atTop, 2 * √(n : ℝ) ≤ √(alphaSq n : ℝ) * (testPrimeQ n : ℝ)) := by
  intro m p alphaSq
  have hk2 : ComputableInPolyTime (fun n => n + 2) encUnary encUnary := unary_add' id' (const 2)
  have _ : ComputableInPolyTime (fun n => ((n + 2 : ℕ) : ℚ)) encUnary encRat :=
    rat_natCast.comp (unary_to_binary.comp hk2)
  have hq_pt : ComputableInPolyTime testPrimeQ encUnary encUnary :=
    unary_bertrandPrime (by realize_ppt)
  have hsqrt (n : ℕ) : √((alphaSq n : ℚ) : ℝ) = 1 / ((n : ℝ) + 2) := by
    simp [alphaSq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
  refine ⟨hq_pt, by realize_ppt [m], by realize_ppt [p], by realize_ppt [alphaSq],
    Eventually.of_forall fun n => Nat.succ_pos n,
    Eventually.of_forall fun n => div_le_one_of_le₀ (by
      have h2 : (2 : ℚ) ≤ ((n + 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      nlinarith) (by positivity),
    Eventually.of_forall fun n => ?_⟩
  have hlo : 2 * ((n : ℝ) + 2) ^ 2 < (testPrimeQ n : ℝ) := by
    have h := (Cslib.bertrandPrime_spec (B := 2 * ((n + 2) * (n + 2))) (by positivity)).2.1
    dsimp only [testPrimeQ]
    exact_mod_cast (by nlinarith : 2 * (n + 2) ^ 2 < Cslib.bertrandPrime (2 * ((n + 2) * (n + 2))))
  have hsk : √(n : ℝ) ≤ (n : ℝ) + 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  rw [hsqrt, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- End-to-end non-vacuity witness on the rank-indexed polynomial-modulus prime schedule
`testPrimeQ`, instantiating fine-grid torus `Ψ_α` (`DGS`, constructive `O(n √(log n) / α)` `SIVP`,
fixed-constant `16 * n / α` `GapSVP`) for `testChannelDist`, discretized `Ψ̄_α` (`DGS`, `SIVP`,
`GapSVP`) for both `testChannelDist` and an embedded classical input-reading `IsPPTOn` solver
`W_cls` (with exact pointwise law agreement), and post-quantum/classical `Decision-LWE` hardness
from `WorstCaseQuantumSIVPHard` and `GapSVP.WorstCaseQuantumHard`. -/
private theorem witness_regev2009_all_five_gaps_closed :
    let m : ℕ → ℕ := fun n => 4 * (n + 2)
    let p : ℕ → ℕ := fun n => n + 1
    let alphaSq : ℕ → ℚ := fun n => 1 / ((n + 2 : ℕ) : ℚ) ^ 2
    let g : ℕ → ℕ := fun n => sweepGridDepth (m n) (p n) (alphaSq n)
    let noise : (n : ℕ) → PMF (ZMod (testPrimeQ n)) :=
      fun n => roundedGaussian (testPrimeQ n) √(alphaSq n : ℝ)
    let W_cls : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ) :=
      fun _ xs => pure ((xs.getD 0 ([], 0)).1.map Int.ofNat)
    let γSIVP : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)
    let γGap : ℕ → ℝ := fun n => 16 * (n : ℝ) * ((n : ℝ) + 2)
    -- Gaps 1-4 (fine-grid torus `Ψ_α` + single width + `1/poly` + mid-circuit quantum channel):
    (∃ C : ℝ, 0 < C ∧ ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ n in atTop,
        ((p n : ℝ)⁻¹ ≤ channelTorusLWEAvgProb testChannelDist n n (testPrimeQ n) (g n) (m n)
            (alphaSq n)) →
        ∀ (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨n, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (C * (n : ℝ) * √(Real.log ((n : ℝ) + 2)) / √(alphaSq n : ℝ))
                (intLattice B) (intColCast B U hB)}).toReal) ∧
    -- Gaps 1-4 (discretized `Ψ̄_α` + fixed-constant `16 n / α` `GapSVP` + classical `IsPPTOn`):
    (∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ n in atTop,
        ((p n : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin n → ZMod (testPrimeQ n))).bind fun s' =>
            (PMF.pi fun _ : Fin (m n) => discreteLWESample (testPrimeQ n) s' (noise n)).bind
              fun X => (ProbComp.eval (W_cls n (List.ofFn fun i => lweSampleToList (X i)))).map
                fun raw => decide (∀ j : Fin n,
                  (raw.getD j.val 0 : ZMod (testPrimeQ n)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin n) (Fin n) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨n, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (16 * (n : ℝ) / √(alphaSq n : ℝ))
              (intLattice B) √(dSq : ℝ) b}).toReal) ∧
    -- Gap 5 (post-quantum & classical Decision-LWE from `WorstCaseQuantumSIVPHard` and `GapSVP`):
    (WorstCaseQuantumSIVPHard id γSIVP →
      QuantumPrimeDecisionLWE id m testPrimeQ noise ∧ PrimeDecisionLWE id m testPrimeQ noise) ∧
    (GapSVP.WorstCaseQuantumHard id γGap →
      QuantumPrimeDecisionLWE id m testPrimeQ noise ∧ PrimeDecisionLWE id m testPrimeQ noise) := by
  intro m p alphaSq g noise W_cls γSIVP γGap
  obtain ⟨hq_pt, hm_pt, hp_pt, hα_pt, hp_pos, hα, hαq⟩ := testPrimeQ_rankSchedule_bounds
  have hq_bin := unary_to_binary.comp' hq_pt
  have hg_pt : ComputableInPolyTime g encUnary encUnary :=
    computableInPolyTime_sweepGridDepth hm_pt hp_pt hα_pt
  have hcls_ppt : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin)
      (fun x => W_cls x.1 x.2) := by
    have hhead : ComputableInPolyTime
        (fun x : ℕ × List (List ℕ × ℕ) => (x.2.getD 0 ([], 0)).1)
        (encProd encUnary encLWESamples) (encList encNat) := by realize_ppt
    exact (mapWithInput hhead (intBin_natCast.comp (snd _ encNat))).isPPTOn
  obtain ⟨F_cls, hF_cls⟩ := exists_quantumTorusLWESolver_of_isPPTOn id' hq_bin (const 0) hm_pt
    hcls_ppt
  have hsqrt (n : ℕ) : √((alphaSq n : ℚ) : ℝ) = 1 / ((n : ℝ) + 2) := by
    simp [alphaSq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
  have hγSIVP : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) * √(Real.log ((n : ℝ) + 2)) ≤ √(alphaSq n : ℝ) * γSIVP n := fun C => by
    have htend : Tendsto (fun n : ℕ => √(Real.log ((n : ℝ) + 2))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp <| Real.tendsto_log_atTop.comp <|
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    filter_upwards [htend.eventually_ge_atTop C] with n hC
    rw [hsqrt, show 1 / ((n : ℝ) + 2) * γSIVP n =
        √(Real.log ((n : ℝ) + 2)) * (n : ℝ) * √(Real.log ((n : ℝ) + 2)) by
      dsimp only [γSIVP]
      field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
      rw [Real.sq_sqrt (Real.log_nonneg (by linarith))]]
    gcongr
  have hγGap : ∀ᶠ n : ℕ in atTop, 16 * (n : ℝ) ≤ √(alphaSq n : ℝ) * γGap n :=
    Eventually.of_forall fun n => by
      rw [hsqrt]
      dsimp only [γGap]
      exact le_of_eq (by field_simp [show (n : ℝ) + 2 ≠ 0 by positivity])
  have _ := exists_hybridQPT_dgs_of_quantumTorusLWE_rank hq_bin hm_pt hp_pt hα_pt hp_pos hα hαq
    hg_pt (invErr := id) id' (Eventually.of_forall fun _ => le_rfl)
    testChannelDist.toCircuitFamily
  have _ := exists_hybridQPT_dgs_of_quantumAvgSearchLWE_rank hq_bin hm_pt hp_pt hα_pt hp_pos hα hαq
    (invErr := id) id' testChannelDist.toCircuitFamily
  have _ := exists_hybridQPT_sivp_of_quantumAvgSearchLWE_rank hq_bin hm_pt hp_pt hα_pt hp_pos hα hαq
    testChannelDist.toCircuitFamily
  have _ := exists_hybridQPT_gapSVP_of_quantumTorusLWE_rank hq_bin hm_pt hp_pt hα_pt hp_pos hα hαq
    hg_pt (Eventually.of_forall fun _ => le_rfl) testChannelDist.toCircuitFamily
  obtain ⟨A_gap, hA_gap, hev_gap⟩ := exists_hybridQPT_gapSVP_of_quantumAvgSearchLWE_rank hq_bin
    hm_pt hp_pt hα_pt hp_pos hα hαq F_cls
  refine ⟨?_, ⟨A_gap, hA_gap, hev_gap.mono fun n hn hcls => hn ?_⟩,
    fun hS =>
      let hq := quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard_rank hq_pt hm_pt hα_pt
        hα hαq hγSIVP hS
      ⟨hq, hq.toPrimeDecisionLWE⟩,
    fun hG =>
      let hq := quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard_rank hq_pt hm_pt
        hα_pt hα hαq hγGap hG
      ⟨hq, hq.toPrimeDecisionLWE⟩⟩
  · simp_rw [channelTorusLWEAvgProb_eq_toCircuitFamily]
    exact exists_hybridQPT_sivp_of_quantumTorusLWE_rank hq_bin hm_pt hp_pt hα_pt hp_pos hα hαq
      hg_pt (Eventually.of_forall fun _ => le_rfl) testChannelDist.toCircuitFamily
  · refine hcls.trans_eq (congrArg (fun μ : PMF Bool => (μ true).toReal) ?_)
    refine congrArg (PMF.bind _) (funext fun s' => congrArg (PMF.bind _) (funext fun X => ?_))
    refine (hF_cls n (List.ofFn fun i => lweSampleToList (X i))
      (Fact.out : (testPrimeQ n).Prime).pos (List.length_ofFn ..) (fun pair hpair => ?_) s').symm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hpair
    refine ⟨List.length_ofFn .., fun x hx => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact ((X i).1 j).val_lt
    · simpa only [lweSampleToList, pow_zero, mul_one] using (X i).2.val_lt

end RankHeadlines

end CslibFrontierTests.Crypto.QuantumLatticeHardness
