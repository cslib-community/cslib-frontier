/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete and boundary tests for `BDDFromLWE`

External `module` client verifying non-vacuity, concrete evaluations, boundary guards, and
`IsPPTOn` instantiation for `CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE`:

* Dual-basis inversion (`intTableDualBasis`) and `dualSecret_intLatticeBasis` on the skewed
  non-unimodular lattice `B = !![2, 3; 0, 3]` (`det B = 6`) at `q = 5` with negative coordinate
  `c₀ = ![-7, 11]`, plus injectivity and singular-matrix totality.
* Automatic logarithmic round count `dualLiftRounds` on `B = !![1, 3; 0, 1]` at `dSq = 1 / 4` and
  `q = 2` (`K = 2`), where both `K = 0` and `K = 1` fail direct rounding, plus falsification at the
  excluded `q = 1` boundary and degenerate `dSq ≤ 0` checks.
* Explicit smoothing-parameter satisfaction (`η_{1/1000}(intLattice !![2]) ≤ 8`), idealized `PMF`
  (`δ_samp = 0`) single-round bound, concrete fair-coin `ProbComp` sampler with `δ_samp < 1`
  yielding a strictly positive `regevModQOracle_succProb_ge` lower bound, secret rerandomization,
  and `bddFromLWE_isSolution_prob_ge` / `bddFromLWE_avgLWE_succProb_ge` recovery (via the
  `PrimeLWE.searchGame` bridge) with negative coordinates.
* Concrete input-reading `IsPPTOn` instantiation of `bddFromLWE`, `rerandomizeLWESolver`, and
  `wordSolverToListSolver`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BDDFromLWE

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open ProbabilityTheory Turing.MultiTapeTM ZLattice
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### 1. Dual basis inversion and `dualSecret` on a non-unimodular skewed basis -/

private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 0, 3]
    let c₀ : Fin 2 → ℤ := ![-7, 11]
    ∃ hB : B.det ≠ 0,
      intTableDualBasis (RowTable.ofMatrix B) =
        ⟨2, 2, [[1 / 2, 0], [-(1 / 2), 1 / 3]]⟩ ∧
      dualLatticeVec B c₀ = WithLp.toLp 2 ![-(7 / 2 : ℝ), 43 / 6] ∧
      dualSecret (intLattice B) (intLatticeBasis B hB) 5
        ⟨dualLatticeVec B c₀, dualLatticeVec_mem_dual hB c₀⟩ = ![3, 1] ∧
      dualLatticeVec B c₀ ≠ dualLatticeVec B ![-7, 12] := by
  intro B c₀
  have hB : B.det ≠ 0 := by decide
  have hinvQ : (B.map (Int.cast : ℤ → ℚ))⁻¹ = !![1 / 2, -(1 / 2); 0, 1 / 3] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hinvR : (matR B)⁻¹ = !![(1 / 2 : ℝ), -(1 / 2); 0, 1 / 3] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, matR, Matrix.mul_apply]
  refine ⟨hB, ?_, ?_, ?_, ?_⟩
  · rw [intTableDualBasis_ofMatrix hB, hinvQ]
    simp [RowTable.ofMatrix, List.ofFn_succ]
  · ext i
    fin_cases i <;> simp [dualLatticeVec, hinvR, c₀, Matrix.mulVec, dotProduct] <;> norm_num
  · rw [dualSecret_intLatticeBasis]
    funext j
    fin_cases j <;> decide
  · intro heq
    have hc := congrFun (dualLatticeVec_injective hB heq) 1
    simp [c₀] at hc

-- Totality of `intTableDualBasis` on a singular matrix and concrete `shiftLWESamples` check.
private example :
    let S := intTableDualBasis (RowTable.ofMatrix !![(1 : ℤ), 0; 0, 0])
    S.numRows = 2 ∧ S.numCols = 2 ∧ S.entry 1 1 = 0 ∧
      shiftLWESamples 5 [2, 3] [([1, 4], 2), ([3, 1], 0)] = [([1, 4], 1), ([3, 1], 4)] := by
  decide

/-! ### 2. Automatic round count `dualLiftRounds` and boundary guards -/

private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 3; 0, 1]
    let e₀ : Fin 2 → ℝ := ![1 / 2, 0]
    intTableFrobSq (RowTable.ofMatrix B) = 11 ∧
      dualLiftRounds (RowTable.ofMatrix B) (1 / 4) = 2 ∧
      1 / 2 ≤ |((matR B)ᵀ *ᵥ e₀) 1| ∧
      1 / 2 ≤ |((matR B)ᵀ *ᵥ e₀) 1| / (2 : ℝ) ^ 1 ∧
      (∀ j : Fin 2, |((matR B)ᵀ *ᵥ e₀) j| / (2 : ℝ) ^ 2 < 1 / 2) ∧
      ¬ (|((matR B)ᵀ *ᵥ e₀) 1| / (1 : ℝ) ^ 2 < 1 / 2) ∧
      dualLiftRounds (RowTable.ofMatrix B) 0 = 1 ∧
      dualLiftRounds (RowTable.ofMatrix B) (-1) = 1 := by
  intro B e₀
  have hfrob : intTableFrobSq (RowTable.ofMatrix B) = 11 := by decide
  have hlog12 : Nat.log 2 12 = 3 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have hK : dualLiftRounds (RowTable.ofMatrix B) (1 / 4) = 2 := by
    rw [dualLiftRounds, hfrob]
    have hnum : (1 / 4 : ℚ).num = 1 := by norm_num
    have hden : (1 / 4 : ℚ).den = 4 := by norm_num
    rw [hnum, hden]
    change Nat.log 2 12 / 2 + 1 = 2
    rw [hlog12]
  have he : ‖WithLp.toLp 2 e₀‖ ^ 2 ≤ ((1 / 4 : ℚ) : ℝ) := by
    simp [EuclideanSpace.norm_sq_eq, e₀, Fin.sum_univ_two]
    norm_num
  refine ⟨hfrob, hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [B, matR, e₀, Matrix.mulVec, dotProduct]
  · simp [B, matR, e₀, Matrix.mulVec, dotProduct]
    norm_num
  · intro j
    simpa only [hK, Nat.cast_ofNat] using dualLiftRounds_lt_half (q := 2) le_rfl B e₀ he j
  · simp [B, matR, e₀, Matrix.mulVec, dotProduct]
  · simp [dualLiftRounds]
  · simp [dualLiftRounds]

/-! ### 3. Smoothing parameter, idealized `PMF`, and concrete fair-coin `ProbComp` witness -/

private lemma smoothingParameter_twoZ_le :
    smoothingParameter (intLattice !![(2 : ℤ)]) (1 / 1000) ≤ 8 := by
  let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
  have hB : B.det ≠ 0 := by decide
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  refine smoothingParameter_le_of_dual_mass_le (intLattice B) (by norm_num) ?_
  refine gaussianMass_dual_sub_one_le_of_gap (intLattice B) 8 (by norm_num) (1 / 2)
    (by norm_num) (fun w hw => ?_) (1 / 1000) (by norm_num) ?_
  · obtain ⟨c, hc, -⟩ := existsUnique_dualLatticeVec_of_mem_dual hB w.property
    have hc0 : c 0 ≠ 0 := by
      intro h0
      apply hw
      apply Subtype.ext
      rw [hc]
      ext i
      fin_cases i
      simp [dualLatticeVec, h0, Matrix.mulVec, dotProduct]
    have hnorm : ‖(w : EuclideanSpace ℝ (Fin 1))‖ = |(c 0 : ℝ)| / 2 := by
      rw [hc, EuclideanSpace.norm_eq]
      simp [dualLatticeVec, B]
      ring
    have habs : (1 : ℝ) ≤ |(c 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
    linarith
  · rw [finrank_euclideanSpace_fin, pow_one]
    have harg : -3 * Real.pi * (8 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4 ≤ -((12 : ℕ) : ℝ) := by
      push_cast
      nlinarith [Real.pi_gt_three]
    have hexp := (Real.exp_le_exp.mpr harg).trans (Real.exp_le_half_pow 12 le_rfl)
    linarith [show (2 : ℝ) * (1 / 2 : ℝ) ^ (12 : ℕ) ≤ (1 / 1000 : ℝ) / (1 + 1 / 1000) by norm_num]

private lemma twoZ_smoothing_and_dist :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    Real.sqrt 2 * (2 : ℕ) * smoothingParameter (intLattice B) (1 / 1000) ≤ 24 ∧
      ‖WithLp.toLp 2 (fun i : Fin 1 => ((![-(29 / 20 : ℚ)] : Fin 1 → ℚ) i : ℝ)) -
        dualLatticeVec B ![-3]‖ = 1 / 20 ∧
      (1 / 20 : ℝ) ≤ (1 : ℝ) * (2 : ℕ) / (Real.sqrt 2 * 24) := by
  intro B
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · have hs := smoothingParameter_twoZ_le
    push_cast
    nlinarith [smoothingParameter_nonneg (intLattice B) (1 / 1000)]
  · rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, dualLatticeVec, B, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp only [matR, Matrix.map_apply, Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_fin_one]
    norm_num
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith

private lemma closeTo_uniform_zmod2 (χ : PMF (ZMod 2)) :
    CloseTo (PMF.uniformOfFintype (ZMod 2)) χ (ENNReal.ofReal (1 / 2)) := by
  refine closeTo_of_dist_le_ofReal ?_
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  have hsum := congrArg ENNReal.toReal χ.tsum_coe
  rw [tsum_fintype, huniv, Finset.sum_pair hne,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at hsum
  have h0 : 0 ≤ (χ 0).toReal := ENNReal.toReal_nonneg
  have h1 : 0 ≤ (χ 1).toReal := ENNReal.toReal_nonneg
  have hu0 : (PMF.uniformOfFintype (ZMod 2) 0).toReal = 1 / 2 := by
    simp [PMF.uniformOfFintype_apply]
  have hu1 : (PMF.uniformOfFintype (ZMod 2) 1).toReal = 1 / 2 := by
    simp [PMF.uniformOfFintype_apply]
  have habs : |(1 / 2 : ℝ) - (χ 0).toReal| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsame : |(1 / 2 : ℝ) - (χ 1).toReal| = |(1 / 2 : ℝ) - (χ 0).toReal| := by
    rw [show (1 / 2 : ℝ) - (χ 1).toReal = -((1 / 2 : ℝ) - (χ 0).toReal) by linarith, abs_neg]
  rw [PMF.dist_eq, huniv, Finset.sum_pair hne, hu0, hu1, hsame]
  linarith

private noncomputable def unifBitSample : ProbComp (List ℕ × ℕ) := do
  let a ← ProbComp.sampleModNat 1 2
  let b ← ProbComp.sampleModNat 1 2
  return ([a], b)

private lemma eval_sampleModNat_one_two :
    ProbComp.eval (ProbComp.sampleModNat 1 2) =
      (PMF.uniformOfFintype (ZMod 2)).map ZMod.val := by
  rw [ProbComp.eval_sampleModNat]
  change (PMF.uniformOfFintype (ZMod 2)).map (fun x : ZMod 2 => x.val % 2) = _
  exact congrArg (PMF.map · _) (funext fun x => Nat.mod_eq_of_lt (ZMod.val_lt x))

private lemma closeTo_unifBitSample_lwe (s : Fin 1 → ZMod 2) (χ : PMF (ZMod 2)) :
    CloseTo (ProbComp.eval unifBitSample)
      ((discreteLWESample 2 s χ).map lweSampleToList) (ENNReal.ofReal (1 / 2)) := by
  have heq1 : PMF.uniformOfFintype (Fin 1 → ZMod 2) =
      (PMF.uniformOfFintype (ZMod 2)).map (fun x _ => x) :=
    (PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) (ZMod 2)).symm).symm
  have hev : ProbComp.eval unifBitSample =
      ((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun a =>
        (PMF.uniformOfFintype (ZMod 2)).map fun b => (a, b)).map lweSampleToList := by
    simp only [unifBitSample, ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleModNat_one_two,
      heq1, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, lweSampleToList]
    rfl
  rw [hev]
  refine (CloseTo.bind_right (PMF.uniformOfFintype (Fin 1 → ZMod 2)) fun a _ => ?_).map
    lweSampleToList
  have hshift := congrArg (PMF.map fun z : ZMod 2 => (a, z))
    (PMF.uniformOfFintype_map_equiv (Equiv.addLeft (∑ i : Fin 1, a i * s i)))
  simp only [PMF.map_comp, Function.comp_def, Equiv.coe_addLeft] at hshift
  rw [← hshift]
  exact (closeTo_uniform_zmod2 χ).map fun y => (a, (∑ i : Fin 1, a i * s i) + y)

-- Concrete fair-coin `ProbComp` sampler witness with `δ_samp = 1 / 2 + 3 / 1000 < 1`, yielding
-- strictly positive bounds `494 / 1000` (`regevModQOracle_succProb_ge`) and `997 / 1000`
-- (`idealRegevModQ_succProb_ge`) at `B = !![2], q = 2, r = 24, α = 1, ε = 1 / 1000, c₀ = ![-3]`.
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    let t₀ : Fin 1 → ℚ := ![-(29 / 20)]
    let c₀ : Fin 1 → ℤ := ![-3]
    let W : List (List ℕ × ℕ) → ProbComp (List ℤ) := fun _ => pure [-3]
    ∃ hB : B.det ≠ 0,
      (494 / 1000 : ℝ) ≤
        (PMF.toOuterMeasure (ProbComp.eval
          (regevModQOracle 1 (fun _ => unifBitSample) W (List.ofFn t₀)))
          {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = (c₀ j : ZMod 2)}).toReal ∧
      (997 / 1000 : ℝ) ≤
        (((PMF.pi fun _ : Fin 1 =>
          regevSampleRounded (intLattice B) (intLatticeBasis B hB) 2 24 (1 / Real.sqrt 2)
            (by norm_num) (WithLp.toLp 2 fun i => (t₀ i : ℝ))).bind
          fun _ => PMF.pure ([-3] : List ℤ)).toOuterMeasure
          {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = (c₀ j : ZMod 2)}).toReal := by
  intro B t₀ c₀ W
  have hB : B.det ≠ 0 := by decide
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  obtain ⟨hη, hnorm, hle⟩ := twoZ_smoothing_and_dist
  have hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      (1 : ℝ) * (2 : ℕ) / (Real.sqrt 2 * 24) := hnorm.trans_le hle
  have hideal := idealRegevModQ_succProb_ge (m := 1) (q := 2) (δ_lwe := 0) B hB
    (by norm_num) one_pos (by norm_num) hη (WithLp.toLp 2 fun i => (t₀ i : ℝ)) c₀ hdist
    (fun _ => PMF.pure [-3]) fun _ _ => by simp [PMF.toOuterMeasure_pure_apply, c₀]
  let tVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun i => (t₀ i : ℝ))
  let x₀ := (⟨dualLatticeVec B c₀, dualLatticeVec_mem_dual hB c₀⟩ :
    LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) (intLattice B))
  have hregev := (closeTo_regevSampleRounded (intLattice B) (intLatticeBasis B hB) 2 24
    (1 / Real.sqrt 2) (by norm_num) (by positivity) x₀ (tVec - x₀) (1 / 1000) (by norm_num)
    (smoothingParameter_regev_le (by decide) (by norm_num) (by positivity) (norm_nonneg _)
      (by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 2 * 24)).mp hdist
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith) hη)).map lweSampleToList
  rw [show (x₀ : EuclideanSpace ℝ (Fin 1)) + (tVec - x₀) = tVec by abel] at hregev
  have hsamp := ((closeTo_unifBitSample_lwe _ _).trans hregev.symm).mono
    (δ := ENNReal.ofReal (1 / 2 + 3 / 1000)) <| by
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  have hprob := regevModQOracle_succProb_ge (m := 1) (q := 2) (δ_lwe := 0) B hB
    (by norm_num) one_pos (by norm_num) (by norm_num) hη t₀ c₀ hdist (fun _ => unifBitSample)
    hsamp W fun _ _ => by simp [W, PMF.toOuterMeasure_pure_apply, c₀]
  refine ⟨hB, ?_, ?_⟩
  · norm_num at hprob ⊢
    linarith
  · norm_num at hideal ⊢
    linarith

/-! ### 4. Full `bddFromLWE` recovery and concrete input-reading `IsPPTOn` witness -/

private lemma dualLiftRounds_twoZ :
    dualLiftRounds (RowTable.ofMatrix !![(2 : ℤ)]) (1 / 400) = 1 := by
  have hfrob : intTableFrobSq (RowTable.ofMatrix !![(2 : ℤ)]) = 4 := by decide
  have hnum : (1 / 400 : ℚ).num = 1 := by norm_num
  have hden : (1 / 400 : ℚ).den = 400 := by norm_num
  rw [dualLiftRounds, hfrob, hnum, hden]
  norm_num

-- Non-trivial `bddFromLWE_avgLWE_succProb_ge` evaluation at
-- `n = 1, B = !![2], q = 2, K = 1, c₀ = ![-3]` via the `PrimeLWE.searchGame` bridge.
private example (samp : List ℚ → ProbComp (List ℕ × ℕ)) (W : List Bool → ProbComp (List Bool)) :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    let t₀ : Fin 1 → ℚ := ![-(29 / 20)]
    ∃ hB : B.det ≠ 0,
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      (∀ t' : Fin 1 → ℚ,
        let tVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun i => (t' i : ℝ))
        BDD.IsValidInstance
          (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) (intLattice B))
          ((1 : ℝ) * (2 : ℕ) / (Real.sqrt 2 * 24)) tVec →
        CloseTo (ProbComp.eval (samp (List.ofFn t')))
          ((regevSampleRounded (intLattice B) (intLatticeBasis B hB) 2 24 (1 / Real.sqrt 2)
            (by norm_num) tVec).map lweSampleToList)
          (ENNReal.ofReal (1 / 100))) →
      (∀ β ∈ Set.Icc (1 / Real.sqrt 2) (1 : ℝ),
        (9 / 10 : ℝ) ≤ (Game.succProbability
          (PrimeLWE.searchGame 1 1 2 (roundedGaussian 2 β) W) : ℝ)) →
      (3 / 4 : ℝ) ≤
        ((ProbComp.eval (bddFromLWE 2 1 samp
          (rerandomizeLWESolver 1 2 6 (wordSolverToListSolver 2 W))
          ⟨0, RowTable.ofMatrix B, List.ofFn t₀, 1 / 400⟩)).toOuterMeasure {[-3]}).toReal := by
  intro B t₀
  have hB : B.det ≠ 0 := by decide
  refine ⟨hB, fun hsamp hW => ?_⟩
  obtain ⟨hη, hnorm, hle⟩ := twoZ_smoothing_and_dist
  let c₀ : Fin 1 → ℤ := ![-3]
  let e₀ : Fin 1 → ℝ := fun i => (t₀ i : ℝ) - dualLatticeVec B c₀ i
  have hK := dualLiftRounds_twoZ
  have hsq : ‖WithLp.toLp 2 e₀‖ ^ 2 ≤ ((1 / 400 : ℚ) : ℝ) := by
    rw [show ‖WithLp.toLp 2 e₀‖ = 1 / 20 from hnorm]
    norm_num
  have hprob := bddFromLWE_avgLWE_succProb_ge (q := 2) (m := 1) (width := 6) (κ := 0) le_rfl B hB
    t₀ c₀ e₀ (1 / 400) (r := 24) (α := 1) (ε := 1 / 1000) (δ_samp := 1 / 100) (δ_lwe := 1 / 10)
    (by norm_num) one_pos (by norm_num) (by norm_num) hη (hnorm.trans_le hle)
    hsq
    (fun i => by simp [e₀]) samp hsamp (wordSolverToListSolver 2 W) fun β hβ =>
      (by linarith [hW β hβ] : 1 - (1 / 10 : ℝ) ≤ _).trans
        (succProb_wordSolverToListSolver_ge_primeSearchGame (roundedGaussian 2 β) W)
  have hlist : List.ofFn c₀ = [-3] := by decide
  rw [hlist, hK] at hprob
  norm_num at hprob ⊢
  linarith

-- Concrete `bddFromLWE_isSolution_prob_ge` witness for `BDD.IsSolution` event monotonicity.
private example (samp : List ℚ → ProbComp (List ℕ × ℕ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    let t₀ : Fin 1 → ℚ := ![-(29 / 20)]
    let Ldual :=
      LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) (intLattice B)
    let x₀ := dualLatticeVec B ![-3]
    ∃ hB : B.det ≠ 0,
      (∀ t' : Fin 1 → ℚ,
        let tVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun i => (t' i : ℝ))
        BDD.IsValidInstance Ldual ((1 : ℝ) * (2 : ℕ) / (Real.sqrt 2 * 24)) tVec →
        CloseTo (ProbComp.eval (samp (List.ofFn t')))
          ((regevSampleRounded (intLattice B) (intLatticeBasis B hB) 2 24 (1 / Real.sqrt 2)
            (by norm_num) tVec).map lweSampleToList)
          (ENNReal.ofReal (1 / 100))) →
      (∀ (s : Fin 1 → ZMod 2) (β : ℝ), β ∈ Set.Icc (1 / Real.sqrt 2) (1 : ℝ) →
        (9 / 10 : ℝ) ≤ (((PMF.pi fun _ : Fin 1 =>
          discreteLWESample 2 s (roundedGaussian 2 β)).bind fun X =>
          ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
          {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j}).toReal) →
      (4 / 5 : ℝ) ≤
        (PMF.toOuterMeasure (ProbComp.eval
          (bddFromLWE 2 1 samp W ⟨0, RowTable.ofMatrix B, List.ofFn t₀, 1 / 400⟩))
          {raw | dualLatticeVec B (fun j => raw.getD j.val 0) = x₀ ∧
            BDD.IsSolution Ldual ((1 : ℝ) * (2 : ℕ) / (Real.sqrt 2 * 24))
              (WithLp.toLp 2 fun i => (t₀ i : ℝ))
              (dualLatticeVec B (fun j => raw.getD j.val 0))}).toReal := by
  intro B t₀ Ldual x₀
  have hB : B.det ≠ 0 := by decide
  refine ⟨hB, fun hsamp hW => ?_⟩
  obtain ⟨hη, hnorm, hle⟩ := twoZ_smoothing_and_dist
  have hK := dualLiftRounds_twoZ
  have hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - x₀‖ ^ 2 ≤ ((1 / 400 : ℚ) : ℝ) := by
    rw [hnorm]
    norm_num
  have hprob := bddFromLWE_isSolution_prob_ge (q := 2) (m := 1) (κ := 0) le_rfl B hB t₀ (1 / 400)
    (x₀ := x₀) (r := 24) (α := 1) (ε := 1 / 1000) (δ_samp := 1 / 100) (δ_lwe := 1 / 10)
    (by norm_num) one_pos (by norm_num) (by norm_num) hη
    ⟨dualLatticeVec_mem_dual hB ![-3], hnorm.trans_le hle⟩ hsq
    samp hsamp W fun s β hβ => by linarith [hW s β hβ]
  rw [hK] at hprob
  norm_num at hprob ⊢
  linarith

-- Concrete input-reading `IsPPTOn` instantiation for `bddFromLWE` composed with
-- `rerandomizeLWESolver` and `wordSolverToListSolver`.
private noncomputable def toySample (t : List ℚ) : ProbComp (List ℕ × ℕ) := do
  let b ← ProbComp.sampleModNat 2 5
  return ([t.length], b)

private def toyWordSolver (w : List Bool) : ProbComp (List Bool) :=
  pure (w.take 4)

private example :
    IsPPTOn BDDInput.enc (encList encIntBin)
      (fun inp => bddFromLWE 5 3 toySample
        (rerandomizeLWESolver 1 5 4 (wordSolverToListSolver 5 toyWordSolver)) inp) := by
  have hsamp : IsPPTOn (encProd BDDInput.enc (encList encRat)) encLWESample
      (fun p => toySample p.2) :=
    (isPPTOn_sampleModNat (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 5)).bind_with
      (by realize_ppt : ComputableInPolyTime
        (fun p : (BDDInput × List ℚ) × ℕ => ([p.1.2.length], p.2))
        (encProd (encProd BDDInput.enc (encList encRat)) encNat) encLWESample).isPPTOn
  have hword : IsPPTOn (encProd BDDInput.enc encBits) encBits (fun p => toyWordSolver p.2) :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : BDDInput × List Bool => p.2.take 4)
      (encProd BDDInput.enc encBits) encBits).isPPTOn
  have hlist := isPPTOn_wordSolverToListSolver (W := fun _ => toyWordSolver)
    (ComputableInPolyTime.const 5) hword
  have hrerand := isPPTOn_rerandomizeLWESolver
    (W := fun _ => wordSolverToListSolver 5 toyWordSolver)
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 4)
    hlist
  exact isPPTOn_bddFromLWE (samp := fun _ => toySample)
    (W := fun _ => rerandomizeLWESolver 1 5 4 (wordSolverToListSolver 5 toyWordSolver))
    (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 3)
    (ComputableInPolyTime.id' (encIn := BDDInput.enc)) hsamp hrerand

end CslibFrontierTests.Crypto.BDDFromLWE
