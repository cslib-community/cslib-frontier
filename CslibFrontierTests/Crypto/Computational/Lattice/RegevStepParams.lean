/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Crypto.Computational.Lattice.RegevStepParams
import CslibFrontier.Crypto.Computational.Lattice.SampleDPolyTime
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltrationClosure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases

/-!
External `module` usability client and boundary/sharpness tests for
`CslibFrontier.Crypto.Computational.Lattice.RegevStepParams` (ahead of the iterative quantum `DGS`
caller for `#1213`):

* exact schedule evaluations on a skewed, negative-determinant 2-D lattice `B = !![1, 2; 3, 0]`
  (`det B = -6`, `S = 2` halving steps plus final jump, strict `max < widthSq 0 < 2 * max`) and an
  `S = 0` regime where `initWidthSq ≤ preFinalWidthSq`;
* unconditional end-to-end instantiation of `closeTo_eval_sampleDComp_ofPrecision`,
  `exists_gaussianStatePrepFamily`, `qftDualSamplingError_le_expBound`, and
  `closeTo_measure_qftNDCodes_truncatedLatticeGaussian_exp` (with concrete total error `< 1 / 5` at
  `n = 2`, `invStepEps = 10`, and `≤ 3 / 4` at the tight `α * q = 2 * √n` 1-D boundary
  `B = !![-3]`, `q = 4`, `alphaSq = 1 / 4`, `invStepEps = 4`);
* composition of `ComputableInPolyTime` certificates into `AffineShiftInstance` and
  `GaussianStatePrepInstance` using only the exported `module` surface (no `import all`);
* degenerate boundary checks (`n = 0`, `q = 0`, `invStepEps = 0`, `targetWidthSq = 0`) and
  sharpness witnesses showing (a) `α * q < 2 * √n` breaks `step_ratio_ge` on a halving step, and
  (b) constant `δ = 1 / 4` fails `qftDualSamplingExpBound ≤ 1` on `B = !![1]`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Quantum
open Cslib.ForMathlib.ZLattice (smoothingParameter_halfPow_le_of_gramSchmidt)
open InnerProductSpace Module ProbabilityTheory ZLattice
open LinearMap.BilinForm (dualSubmodule)
open NormedSpace (normalize norm_normalize)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Real RealInnerProductSpace _root_.Matrix
open scoped RegevScheduleInput RegevStepInput RegevStepParams

namespace CslibFrontierTests.Crypto.Computational.Lattice.RegevStepParams

/-! ### 1. Exact 2-D skewed-lattice schedule and `S = 0` boundary -/

private def skewB : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 0]

private theorem maxColSqNorm_skewB :
    intTableMaxColSqNorm (RowTable.ofMatrix skewB) = 10 := by
  have hc0 : intTableColSqNorm (RowTable.ofMatrix skewB) 0 = 10 := by
    rw [intTableColSqNorm_eq_sum_sq]
    decide
  have hc1 : intTableColSqNorm (RowTable.ofMatrix skewB) 1 = 4 := by
    rw [intTableColSqNorm_eq_sum_sq]
    decide
  refine le_antisymm (intTableMaxColSqNorm_le _ fun j hj => ?_) ?_
  · change j < 2 at hj
    interval_cases j <;> omega
  · exact hc0 ▸ intTableColSqNorm_le_max (RowTable.ofMatrix skewB) (by decide : 0 < 2)

private def skewSched : RegevScheduleInput :=
  ⟨RowTable.ofMatrix skewB, 6, 1 / 4, 2880, 20⟩

private theorem skewSched_values :
    skewSched.initWidthSq = 19440 ∧
      skewSched.preFinalWidthSq = 6480 ∧
      skewSched.stepCount = 2 ∧
      skewSched.widthSq 0 = 25920 ∧
      skewSched.widthSq 1 = 12960 ∧
      skewSched.widthSq 2 = 6480 ∧
      skewSched.widthSq 3 = 2880 := by
  have hcl3 : Nat.clog 2 3 = 2 := by decide
  have hinit : skewSched.initWidthSq = 19440 := by
    simp only [RegevScheduleInput.initWidthSq, skewSched, RowTable.numRows_ofMatrix,
      maxColSqNorm_skewB, show 2 + 1 = 3 from rfl, hcl3]
    norm_num
  have hpre : skewSched.preFinalWidthSq = 6480 := by
    simp only [RegevScheduleInput.preFinalWidthSq, skewSched, RowTable.numRows_ofMatrix]
    norm_num
  have hS : skewSched.stepCount = 2 := by
    rw [RegevScheduleInput.stepCount, hinit, hpre, show (19440 : ℚ) / 6480 = 3 by norm_num,
      show ⌈(3 : ℚ)⌉₊ = 3 by norm_num, hcl3]
  refine ⟨hinit, hpre, hS, ?_, ?_, ?_, ?_⟩
  · norm_num [RegevScheduleInput.widthSq, hS, hpre]
  · norm_num [RegevScheduleInput.widthSq, hS, hpre]
  · simp [RegevScheduleInput.widthSq, hS, hpre]
  · rw [RegevScheduleInput.widthSq, hS]
    simp [skewSched]

/-- `S = 2` halving schedule with strict `max initWidthSq preFinalWidthSq < widthSq 0`. -/
example :
    max skewSched.initWidthSq skewSched.preFinalWidthSq < skewSched.widthSq 0 ∧
      skewSched.widthSq 0 < 2 * max skewSched.initWidthSq skewSched.preFinalWidthSq ∧
      skewSched.widthSq 1 = skewSched.widthSq 0 / 2 ∧
      skewSched.widthSq 2 = skewSched.widthSq 1 / 2 ∧
      skewSched.widthSq 3 = 2880 := by
  obtain ⟨hi, hp, -, h0, h1, h2, h3⟩ := skewSched_values
  rw [hi, hp, h0, h1, h2, h3]
  norm_num

/-- `S = 0` regime when `initWidthSq ≤ preFinalWidthSq`: single final jump only. -/
example :
    let s : RegevScheduleInput := ⟨RowTable.ofMatrix skewB, 6, 1 / 4, 10000, 20⟩
    s.stepCount = 0 ∧ s.widthSq 0 = 22500 ∧ s.widthSq 1 = 10000 := by
  intro s
  have hcl3 : Nat.clog 2 3 = 2 := by decide
  have hinit : s.initWidthSq = 19440 := by
    simp only [RegevScheduleInput.initWidthSq, s, RowTable.numRows_ofMatrix,
      maxColSqNorm_skewB, show 2 + 1 = 3 from rfl, hcl3]
    norm_num
  have hpre : s.preFinalWidthSq = 22500 := by
    simp only [RegevScheduleInput.preFinalWidthSq, s, RowTable.numRows_ofMatrix]
    norm_num
  have hceil : ⌈(19440 : ℚ) / 22500⌉₊ ≤ 1 := Nat.ceil_le.mpr (by norm_num)
  have hS : s.stepCount = 0 := by
    rw [RegevScheduleInput.stepCount, hinit, hpre]
    exact Nat.clog_of_right_le_one hceil 2
  refine ⟨hS, by simp [RegevScheduleInput.widthSq, hS, hpre], ?_⟩
  rw [RegevScheduleInput.widthSq, hS]
  simp [s]

/-! ### 2. End-to-end 2-D and tight 1-D downstream instantiations -/

private theorem skewB_smoothing_le :
    smoothingParameter (intLattice skewB) ((1 / 2 : ℝ) ^ 4) ≤ √90 := by
  have hB : skewB.det ≠ 0 := by decide
  have hli : LinearIndependent ℝ (intCol skewB) :=
    (linearIndependent_intCol_iff_det_ne_zero skewB).mpr hB
  have : IsZLattice ℝ (intLattice skewB) := isZLattice_intLattice hB
  have hcl3 : Nat.clog 2 (2 + 1) = 2 := by decide
  refine smoothingParameter_halfPow_le_of_gramSchmidt hli (L := intLattice skewB) rfl 4
    (Real.sqrt_nonneg _) fun j => ?_
  have hcol : ‖intCol skewB j‖ ≤ √10 := by
    rw [Real.le_sqrt (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases j <;> norm_num [intCol, skewB]
  have hgs : ‖gramSchmidt ℝ (intCol skewB) j‖ ≤ √10 :=
    (norm_gramSchmidt_le ℝ (intCol skewB) j).trans hcol
  rw [hcl3, show ((4 + 2 + 3 : ℕ) : ℝ) = 9 by norm_num, show (90 : ℝ) = 9 * 10 by norm_num,
    Real.sqrt_mul (by norm_num)]
  exact mul_le_mul_of_nonneg_left hgs (Real.sqrt_nonneg _)

/-- End-to-end 2-D `SampleD` base-case instantiation at `skewSched.widthSq 0`. -/
example :
    CloseTo
      ((Cslib.ProbComp.eval (sampleDComp
        (SampleDInput.ofPrecision (RowTable.ofMatrix skewB) [0, 0] (skewSched.widthSq 0) 20))).map
        fun z => (⟨∑ j : Fin 2, z.getD j.val 0 • intCol skewB j,
          Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ : intLattice skewB))
      (discreteGaussian (intLattice skewB) √(skewSched.widthSq 0 : ℝ)
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr
          (skewSched.widthSq_pos (by decide) (by decide) (by norm_num [skewSched])
            (by norm_num [skewSched]) 0)))
        (WithLp.toLp 2 fun r : Fin 2 => (([0, 0] : List ℚ).getD r.val 0 : ℝ)))
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ 20)) := by
  have hB : skewB.det ≠ 0 := by decide
  have : DiscreteTopology (Submodule.span ℤ (Set.range
      fun j : Fin 2 => WithLp.toLp 2 fun r : Fin 2 => (skewB r j : ℝ))) :=
    inferInstanceAs (DiscreteTopology (intLattice skewB))
  exact closeTo_eval_sampleDComp_ofPrecision (RowTable.ofMatrix skewB) [0, 0]
    (skewSched.widthSq 0) 20 skewB rfl rfl
    (fun r c => RowTable.entry_ofMatrix_of_lt skewB r.isLt c.isLt)
    ((linearIndependent_intCol_iff_det_ne_zero skewB).mpr hB)
    (skewSched.widthSq_pos (by decide) (by decide) (by norm_num [skewSched])
      (by norm_num [skewSched]) 0)
    (skewSched.sampleD_width_le_sqrt_widthSq_zero rfl hB (by decide)
      (by norm_num [skewSched]) (by norm_num [skewSched]))

private theorem skewSched_regime :
    2 * √((2 : ℕ) : ℝ) ≤ √(skewSched.alphaSq : ℝ) * (skewSched.modulus : ℝ) ∧
      2 * √((2 : ℕ) : ℝ) / √(skewSched.alphaSq : ℝ) *
        smoothingParameter (intLattice skewB) ((1 / 2 : ℝ) ^ 4) ≤
        √(skewSched.targetWidthSq : ℝ) := by
  have h4 : √(skewSched.alphaSq : ℝ) = 1 / 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num [skewSched]) (by norm_num)).mpr (by norm_num [skewSched])
  refine ⟨?_, ?_⟩
  · rw [h4]
    simp only [skewSched, Nat.cast_ofNat]
    nlinarith [Real.sq_sqrt zero_le_two]
  · rw [h4]
    have hle := mul_le_mul_of_nonneg_left skewB_smoothing_le
      (show (0 : ℝ) ≤ 2 * √((2 : ℕ) : ℝ) / (1 / 2) by positivity)
    refine hle.trans (le_of_sq_le_sq ?_ (Real.sqrt_nonneg _))
    rw [Real.sq_sqrt (by norm_num [skewSched]), mul_pow, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num [skewSched]

/-- End-to-end 2-D skewed-lattice instantiation of `regevStepParams` at every step `k ≤ 2`,
discharging `RegevScheduleInput.two_mul_bddRadius_lt_minimum`, `regevStepParams_noWrap`,
`qftDualSamplingError_le_expBound`, `exists_gaussianStatePrepFamily`, and
`regevStepParams_totalError_le` with combined error strictly below `1 / 5`. -/
example (k : ℕ) (hk : k ≤ skewSched.stepCount) :
    let inp := skewSched.stepInput k 10
    let p := regevStepParams inp
    let B₀ := scaledDualBasis skewB
    let s₀ := |(skewB.det : ℝ)| / (√2 * √(inp.nextWidthSq : ℝ))
    let d₀ := |(skewB.det : ℝ)| * √(skewSched.alphaSq : ℝ) * (skewSched.modulus : ℝ) /
      (√2 * √(skewSched.widthSq k : ℝ))
    2 * d₀ < ZLattice.minimum (intLattice B₀) ∧
      2 * (p.gridScale : ℝ) * (‖matR B₀‖ * (p.uRadius : ℝ) + d₀) < ((2 ^ p.bitWidth : ℕ) : ℝ) ∧
      1 / (p.invEps : ℝ) +
        (2 * gaussianStatePrepError p.prepU + 2 * gaussianStatePrepError p.prepZ) +
        2 * qftTruncationExpBound B₀ p.gridScale (2 ^ p.bitWidth)
          (p.windowWidth : ℝ) s₀ (p.uRadius : ℝ) d₀ +
        qftDualSamplingExpBound B₀ p.gridScale (2 ^ p.bitWidth)
          (p.windowWidth : ℝ) s₀ (p.dualRadius : ℝ) (p.delta : ℝ) < 1 / 5 ∧
      qftDualSamplingError B₀ p.gridScale (2 ^ p.bitWidth)
          (p.windowWidth : ℝ) s₀ (p.dualRadius : ℝ) (p.delta : ℝ) ≤ 1 / 40 ∧
      (∃ W gates, (∀ g ∈ gates, g.WellFormed W) ∧
        ‖Circuit.run (Circuit.ofDyadicCodes W gates) (inputState W []) -
          truncatedGaussianState W (p.prepZ.sSq : ℝ) p.bitWidth‖ ≤ 1 / 160) := by
  intro inp p B₀ s₀ d₀
  have hB : skewB.det ≠ 0 := by decide
  obtain ⟨hαq, htarget_sm⟩ := skewSched_regime
  have hnext : 0 < inp.nextWidthSq :=
    skewSched.widthSq_pos (by decide) (by decide) (by norm_num [skewSched])
      (by norm_num [skewSched]) (k + 1)
  obtain ⟨hd_eq, hds, -⟩ := skewSched.step_radius_div_width_ge rfl hB (by decide)
    (by norm_num [skewSched]) hαq k 10
  have hd_min := skewSched.two_mul_bddRadius_lt_minimum rfl hB (by decide)
    (by norm_num [skewSched]) (by norm_num [skewSched]) (by norm_num : (0 : ℝ) < (1 / 2) ^ 4)
    (by norm_num) htarget_sm hk
  have hnw := regevStepParams_noWrap (inp := inp) rfl hd_eq.le
  have htot := regevStepParams_totalError_le (inp := inp) rfl hB hnext hds
  have hexp8 : Real.exp (-4 * ((2 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ 8 :=
    Real.exp_le_half_pow 8 (by norm_num)
  have hdual_exp := regevStepParams_qftDualSamplingExpBound_le (inp := inp) rfl hB hnext
  have hE10 : ((max 1 inp.invStepEps : ℕ) : ℝ) = 10 := by
    change ((max 1 10 : ℕ) : ℝ) = 10
    norm_num
  have hdual_40 : qftDualSamplingExpBound B₀ p.gridScale (2 ^ p.bitWidth)
      (p.windowWidth : ℝ) s₀ (p.dualRadius : ℝ) (p.delta : ℝ) ≤ 1 / 40 := by
    refine hdual_exp.trans_eq ?_
    rw [hE10]
    norm_num
  have hs0_pos : 0 < s₀ :=
    div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hB))
      (mul_pos (Real.sqrt_pos.mpr two_pos) (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hnext)))
  have hdual_err := (qftDualSamplingError_le_expBound (det_scaledDualBasis_ne_zero hB)
    (regevStepParams_gridScale_spec (inp := inp) rfl hB).1 (Nat.two_pow_pos _)
    (Nat.cast_pos.mpr (regevStepParams_windowWidth_bounds inp).1) hs0_pos
    (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (regevStepParams_delta_bounds inp).1.le)
    (hdual_40.trans (by norm_num))).trans hdual_40
  obtain ⟨width, gates, -, -, -, -, -, -, -, hwf, hacc⟩ := exists_gaussianStatePrepFamily
  obtain ⟨-, -, -, htailU, hquadU⟩ := regevStepParams_prepU_spec inp
  obtain ⟨-, hdepthZ, htailZ, -, hquadZ⟩ := regevStepParams_prepZ_spec inp
  have hsSqZ := (regevStepParams_prepZ_sSq_ofMatrix (inp := inp) rfl hB hnext).2.2
  have hprepZ_err : gaussianStatePrepError p.prepZ ≤ 1 / 160 := by
    refine (regevStepParams_prepError_le inp).2.1.trans_eq ?_
    have hn2 : ((max 1 inp.basisB.numRows : ℕ) : ℝ) = 2 := by
      change ((max 1 2 : ℕ) : ℝ) = 2
      norm_num
    rw [hn2, hE10]
    norm_num
  have hrun := hacc p.prepZ hsSqZ (htailZ ▸ htailU) (hquadZ ▸ hquadU)
    (hdepthZ ▸ regevStepParams_bitWidth_pos inp)
  rw [hdepthZ] at hrun
  refine ⟨hd_min, hnw, ?_, hdual_err, ⟨width p.prepZ, gates p.prepZ, hwf _,
    hrun.trans hprepZ_err⟩⟩
  dsimp only at htot
  rw [hE10, Nat.cast_ofNat] at htot
  rw [Nat.cast_ofNat] at hexp8
  linarith

private theorem negThree_smoothing_le :
    smoothingParameter (intLattice (!![-3] : Matrix (Fin 1) (Fin 1) ℤ)) ((1 / 2 : ℝ) ^ 1) ≤ 9 := by
  let B : Matrix (Fin 1) (Fin 1) ℤ := !![-3]
  have hB : B.det ≠ 0 := by decide
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have hli := (linearIndependent_intCol_iff_det_ne_zero B).mpr hB
  refine smoothingParameter_halfPow_le_of_gramSchmidt hli (L := intLattice B) rfl 1
    (by norm_num) fun j => ?_
  fin_cases j
  have hcol : ‖intCol B 0‖ ≤ 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_le_left (by norm_num)]
    norm_num [intCol, B]
  have hgs := (norm_gramSchmidt_le ℝ (intCol B) 0).trans hcol
  have hcl : Nat.clog 2 (1 + 1) = 1 := by decide
  rw [hcl]
  have hs5 : √((1 + 1 + 3 : ℕ) : ℝ) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  change √((1 + 1 + 3 : ℕ) : ℝ) * ‖gramSchmidt ℝ (intCol B) 0‖ ≤ 9
  nlinarith [norm_nonneg (gramSchmidt ℝ (intCol B) 0)]

/-- Direct instantiation of `closeTo_measure_qftNDCodes_truncatedLatticeGaussian_exp` on the tight
`α * q = 2 * √n` 1-D negative-determinant lattice `B = !![-3]` (`q = 4`, `alphaSq = 1 / 4`,
`invStepEps = 4`), giving `CloseTo` distance at most `3 / 4 < 1`. -/
example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-3]
    let B₀ := scaledDualBasis B
    let hB₀ : B₀.det ≠ 0 := det_scaledDualBasis_ne_zero (by decide : B.det ≠ 0)
    let sched : RegevScheduleInput := ⟨RowTable.ofMatrix B, 4, 1 / 4, 1600, 0⟩
    let inp := sched.stepInput sched.stepCount 4
    let p := regevStepParams inp
    let s₀ := |(B.det : ℝ)| / (√2 * √(inp.nextWidthSq : ℝ))
    let d₀ := |(B.det : ℝ)| * √(sched.alphaSq : ℝ) * (sched.modulus : ℝ) /
      (√2 * √(sched.widthSq sched.stepCount : ℝ))
    letI : IsZLattice ℝ (intLattice B₀) := isZLattice_intLattice hB₀
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) (intLattice B₀)) :=
      discreteTopology_dualSubmodule (intLattice B₀)
    let C := Circuit.ofDyadicCodes (1 * p.bitWidth) (qftNDCodes p.bitWidth 1)
    let ψ := normalize (truncatedLatticeGaussianVec B₀ p.gridScale p.bitWidth
      (p.windowWidth : ℝ) s₀ (p.uRadius : ℝ) d₀)
    have hψ : ‖C.eval ψ‖ = 1 := by
      rw [Circuit.norm_eval, norm_normalize
        (truncatedLatticeGaussianVec_ne_zero B₀ p.gridScale p.bitWidth _ _
          (Nat.cast_nonneg _) (by positivity))]
    CloseTo
      ((Cslib.Quantum.measure (C.eval ψ) hψ).map
        (qftDualDecode B₀ hB₀ p.gridScale (2 ^ p.bitWidth) ∘ bitsEquivZModVec p.bitWidth 1))
      (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) (intLattice B₀))
        (1 / (√2 * s₀)) (by
          have : 0 < s₀ := by
            dsimp only [s₀, inp, RegevScheduleInput.stepInput, sched, B]
            rw [RegevScheduleInput.widthSq_stepCount_succ]
            norm_num
          positivity) 0)
      (ENNReal.ofReal (3 / 4)) := by
  intro B B₀ hB₀ sched inp p s₀ d₀ C ψ hψ
  have hB : B.det ≠ 0 := by decide
  have h4 : √(sched.alphaSq : ℝ) = 1 / 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num [sched]) (by norm_num)).mpr (by norm_num [sched])
  have hαq : 2 * √((1 : ℕ) : ℝ) ≤ √(sched.alphaSq : ℝ) * (sched.modulus : ℝ) := by
    rw [h4, Nat.cast_one, Real.sqrt_one]
    norm_num [sched]
  have hsm := negThree_smoothing_le
  have htarget_sm : 2 * √((1 : ℕ) : ℝ) / √(sched.alphaSq : ℝ) *
      smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ 1) ≤ √(sched.targetWidthSq : ℝ) := by
    have h2 : √(sched.targetWidthSq : ℝ) = 40 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num [sched]) (by norm_num)).mpr (by norm_num [sched])
    rw [h4, h2, Nat.cast_one, Real.sqrt_one]
    linarith
  have hnext : 0 < inp.nextWidthSq := by
    dsimp only [inp, RegevScheduleInput.stepInput]
    rw [RegevScheduleInput.widthSq_stepCount_succ]
    norm_num [sched]
  have hs0_pos : 0 < s₀ :=
    div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hB))
      (mul_pos (Real.sqrt_pos.mpr two_pos) (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hnext)))
  have hd_min := sched.two_mul_bddRadius_lt_minimum rfl hB (by decide)
    (by norm_num [sched]) (by norm_num [sched]) (by norm_num : (0 : ℝ) < (1 / 2) ^ 1)
    (by norm_num) htarget_sm le_rfl
  have hδ := regevStepParams_delta_bounds inp
  have hδ_lt : (p.delta : ℝ) < 1 / 2 := by
    have h : (p.delta : ℝ) ≤ 1 / 4 := by simpa using (Rat.cast_le (K := ℝ)).mpr hδ.2
    linarith
  have hclose := closeTo_measure_qftNDCodes_truncatedLatticeGaussian_exp hB₀ p.bitWidth
    (Nat.cast_pos.mpr (regevStepParams_windowWidth_bounds inp).1) hs0_pos
    (Nat.cast_nonneg p.uRadius) (by positivity : 0 ≤ d₀) hd_min.le
    (Nat.cast_nonneg p.dualRadius) (Rat.cast_nonneg.mpr hδ.1.le) hδ_lt
    (regevStepParams_gridScale_spec (inp := inp) rfl hB).2
  obtain ⟨-, hds, -⟩ := sched.step_radius_div_width_ge rfl hB (by decide)
    (by norm_num [sched]) hαq sched.stepCount 4
  have htr := regevStepParams_qftTruncationExpBound_le (inp := inp) rfl hB hnext d₀
  have hdual := regevStepParams_qftDualSamplingExpBound_le (inp := inp) rfl hB hnext
  have hzt : (2 : ℝ) ^ 1 * Real.exp (-3 * π * d₀ ^ 2 / (2 * s₀ ^ 2)) ≤
      Real.exp (-8 * ((1 : ℕ) : ℝ)) := two_pow_mul_exp_zTail_le 1 hds
  have hexp8 : Real.exp (-8 * ((1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ 8 :=
    Real.exp_le_half_pow 8 (by norm_num)
  have hsq : √(3 * (2 : ℝ) ^ 1 * Real.exp (-3 * π * d₀ ^ 2 / (2 * s₀ ^ 2))) ≤ 1 / 8 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  refine hclose.mono (ENNReal.ofReal_le_ofReal ?_)
  have hE4 : ((max 1 inp.invStepEps : ℕ) : ℝ) = 4 := by
    change ((max 1 4 : ℕ) : ℝ) = 4
    norm_num
  dsimp only at htr hdual
  rw [hE4] at htr hdual
  linarith

/-! ### 3. External `ComputableInPolyTime` composition -/

/-- Composing `RegevScheduleInput.stepInput` and `regevStepParams` directly produces a
polynomial-time `AffineShiftInstance` and `GaussianStatePrepInstance` pair from the exported
`module` API alone. -/
example :
    ComputableInPolyTime
      (fun q : RegevScheduleInput × ℕ =>
        let p := regevStepParams (q.1.stepInput q.2 8)
        ((⟨p.bitWidth, (p.gridScale : ℤ), q.1.basisB⟩ : AffineShiftInstance), p.prepZ))
      (encProd RegevScheduleInput.enc encUnary)
      (encProd encAffineShiftInstance encGaussianStatePrepInstance) := by
  have hsched := fst RegevScheduleInput.enc encUnary
  have hk := snd RegevScheduleInput.enc encUnary
  have hp := computableInPolyTime_regevStepParams.comp
    (RegevScheduleInput.computableInPolyTime_stepInput hsched hk (const 8))
  exact (encAffineShiftInstance_mk_polyTime
    (RegevStepParams.enc_bitWidth_polyTime hp)
    (intBin_natCast.comp (RegevStepParams.enc_gridScale_polyTime hp))
    (RegevScheduleInput.enc_basisB_polyTime hsched)).prod
    (RegevStepParams.enc_prepZ_polyTime hp)

/-- `RegevScheduleInput.enc` distinguishes distinct `precBits` records. -/
example :
    RegevScheduleInput.enc ⟨RowTable.ofMatrix skewB, 6, 1 / 4, 2880, 20⟩ ≠
      RegevScheduleInput.enc ⟨RowTable.ofMatrix skewB, 6, 1 / 4, 2880, 21⟩ := fun h => by
  have := congrArg RegevScheduleInput.precBits (RegevScheduleInput.enc.injective h)
  norm_num at this

/-! ### 4. Degenerate boundaries and sharpness witnesses -/

/-- Degenerate `n = 0`, `q = 0`, `targetWidthSq = 0`, and `invStepEps = 0` boundaries. -/
example :
    let B0 : Matrix (Fin 0) (Fin 0) ℤ := default
    let s0 : RegevScheduleInput := ⟨RowTable.ofMatrix B0, 4, 1 / 4, 1, 0⟩
    let sq0 : RegevScheduleInput := ⟨RowTable.ofMatrix skewB, 0, 1 / 4, 1, 0⟩
    let st0 : RegevScheduleInput := ⟨RowTable.ofMatrix skewB, 4, 1 / 4, 0, 0⟩
    let p0 := regevStepParams ⟨RowTable.ofMatrix B0, -1, 1, 0⟩
    s0.stepCount = 0 ∧ sq0.stepCount = 0 ∧ st0.stepCount = 0 ∧
      p0.invEps = 4 ∧ 1 ≤ p0.bitWidth ∧ 0 < p0.delta ∧ p0.delta ≤ 1 / 4 ∧
      1 ≤ p0.prepU.sSq ∧ 1 ≤ p0.prepZ.sSq := by
  intro B0 s0 sq0 st0 p0
  have hB0 : B0.det ≠ 0 := by decide
  have hδ := regevStepParams_delta_bounds ⟨RowTable.ofMatrix B0, -1, 1, 0⟩
  have hU := regevStepParams_prepU_spec ⟨RowTable.ofMatrix B0, -1, 1, 0⟩
  have hZ := regevStepParams_prepZ_sSq_ofMatrix
    (inp := ⟨RowTable.ofMatrix B0, -1, 1, 0⟩) rfl hB0 one_pos
  refine ⟨by simp [s0, RegevScheduleInput.stepCount, RegevScheduleInput.preFinalWidthSq],
    by simp [sq0, RegevScheduleInput.stepCount, RegevScheduleInput.preFinalWidthSq],
    by simp [st0, RegevScheduleInput.stepCount, RegevScheduleInput.preFinalWidthSq],
    by simp [p0], regevStepParams_bitWidth_pos _, hδ.1, hδ.2, hU.2.1, hZ.2.2⟩

/-- Sharpness of `2 * √n ≤ √alphaSq * q` in `RegevScheduleInput.step_ratio_ge`: at `n = 1`,
`q = 3`, `alphaSq = 1 / 4` (`α * q = 3 / 2 < 2`), the halving step `k = 0 < stepCount` violates
`√2 * √n / (α * q) ≤ √(widthSq 1) / √(widthSq 0)`. -/
example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![1]
    let s : RegevScheduleInput := ⟨RowTable.ofMatrix B, 3, 1 / 4, 1, 0⟩
    √(s.widthSq 1 : ℝ) / √(s.widthSq 0 : ℝ) <
      √2 * √(s.basisB.numRows : ℝ) / (√(s.alphaSq : ℝ) * (s.modulus : ℝ)) := by
  intro B s
  have hpre : s.preFinalWidthSq = 9 / 8 := by
    simp only [s, RegevScheduleInput.preFinalWidthSq, RowTable.numRows_ofMatrix]
    norm_num
  have hinit_ge : (18 : ℚ) ≤ s.initWidthSq := by
    unfold RegevScheduleInput.initWidthSq
    have hmax : 1 ≤ max 1 (intTableMaxColSqNorm s.basisB) := le_max_left _ _
    have hP : 1 ≤ s.precBits + Nat.clog 2 (s.basisB.numRows + 1) + 5 := by omega
    have hnat : 18 ≤ 2 * s.modulus ^ 2 *
        (s.precBits + Nat.clog 2 (s.basisB.numRows + 1) + 5) *
        max 1 (intTableMaxColSqNorm s.basisB) := by
      have hq : 2 * s.modulus ^ 2 = 18 := by decide
      rw [hq]
      nlinarith [Nat.mul_le_mul hP hmax]
    exact_mod_cast hnat
  have hS : 0 < s.stepCount := by
    refine (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr ?_
    rw [pow_zero]
    refine Nat.lt_ceil.mpr ?_
    rw [hpre]
    push_cast
    linarith
  have hw0 : (0 : ℝ) < (s.widthSq 0 : ℝ) :=
    Rat.cast_pos.mpr (s.widthSq_pos (by decide) (by decide) (by norm_num [s]) (by norm_num [s]) 0)
  have hw1 : (s.widthSq 1 : ℝ) = (s.widthSq 0 : ℝ) / 2 := by
    exact_mod_cast s.widthSq_succ_of_lt hS
  have hlhs : √(s.widthSq 1 : ℝ) / √(s.widthSq 0 : ℝ) = 1 / √2 := by
    rw [hw1, Real.sqrt_div hw0.le]
    have hs0 : √(s.widthSq 0 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hw0).ne'
    field_simp [hs0]
  have hrhs : √2 * √(s.basisB.numRows : ℝ) / (√(s.alphaSq : ℝ) * (s.modulus : ℝ)) =
      2 * √2 / 3 := by
    simp only [s, RowTable.numRows_ofMatrix, Nat.cast_one, Real.sqrt_one, mul_one, Nat.cast_ofNat]
    rw [show √((1 / 4 : ℚ) : ℝ) = 1 / 2 from
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
    ring
  rw [hlhs, hrhs, div_lt_div_iff₀ (Real.sqrt_pos.mpr two_pos) (by norm_num)]
  nlinarith [Real.sq_sqrt zero_le_two]

/-- Why `regevStepParams` selects an adaptive `δ ≤ 1 / 4` instead of constant `δ = 1 / 4`: on
`B = !![1]` at `s₀ = 1 / √2`, for every `M, Q, T` and every `R ≥ 1`, `δ = 1 / 4` forces
`qftDualSamplingExpBound > 1`. -/
example (M Q : ℕ) (T R : ℝ) (hR : 1 ≤ R) :
    1 < qftDualSamplingExpBound (!![1] : Matrix (Fin 1) (Fin 1) ℤ) M Q T (1 / √2) R (1 / 4) := by
  have hinv : (matR (!![1] : Matrix (Fin 1) (Fin 1) ℤ))⁻¹ = 1 := by
    have h1 : matR (!![1] : Matrix (Fin 1) (Fin 1) ℤ) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [matR]
    rw [h1, inv_one]
  have hnorm1 : (1 : ℝ) ≤ ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ := by
    have h := Matrix.l2_opNorm_mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => (1 : ℝ))
    have hv : ‖(WithLp.toLp 2 fun _ : Fin 1 => (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      norm_num
    rw [Matrix.one_mulVec, hv, mul_one] at h
    exact h
  unfold qftDualSamplingExpBound
  dsimp only
  rw [hinv]
  have hs2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [one_div_pow, Real.sq_sqrt zero_le_two]
  have hlip : 1 < 2 * π * (1 / √2) ^ 2 *
      (2 * R * (‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ * (1 / 4)) +
        (‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ * (1 / 4)) ^ 2) := by
    rw [hs2]
    have hη : (1 / 4 : ℝ) ≤ ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ * (1 / 4) := by linarith
    have hq : (9 / 16 : ℝ) ≤ 2 * R * (‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ * (1 / 4)) +
        (‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ * (1 / 4)) ^ 2 := by nlinarith
    nlinarith [Real.pi_gt_three]
  have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ 1 * Real.exp (-3 * π * (1 / √2) ^ 2 * R ^ 2 / 2) := by positivity
  have h2 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ 1 * Real.exp (-3 * π * T ^ 2 * (1 / 4) ^ 2 / 2) := by
    positivity
  have h3 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ 1 * Real.exp (-3 * π * (Q : ℝ) ^ 2 /
      (8 * T ^ 2 * (M : ℝ) ^ 2 * max 1 ‖matR (!![1] : Matrix (Fin 1) (Fin 1) ℤ)‖ ^ 2)) := by
    positivity
  have h4 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ 1 * Real.exp (-3 * π * T ^ 2 / 8) := by positivity
  have h5 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ 1 * Real.exp (-3 * π * (M : ℝ) ^ 2 * (1 / √2) ^ 2 / 8) := by
    positivity
  have h6 : (0 : ℝ) ≤ 2 * (2 * √2) ^ 1 * Real.exp (-3 * π * (Q : ℝ) ^ 2 /
      (64 * max (1 / √2) (T * ‖matR (!![1] : Matrix (Fin 1) (Fin 1) ℤ)‖) ^ 2 *
        (M : ℝ) ^ 2)) := by
    positivity
  linarith

end CslibFrontierTests.Crypto.Computational.Lattice.RegevStepParams
