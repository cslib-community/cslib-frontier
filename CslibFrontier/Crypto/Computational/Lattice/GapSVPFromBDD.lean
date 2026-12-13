/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.Lattice.BDD
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.Data.Matrix.RowTable
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.SIS.MR07Samplers
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD

/-!
# Strict-PPT `GapSVP` to `BDD` Reduction (Finite-Parameter Step toward `#1213`)

This module provides a finite-parameter strict probabilistic polynomial-time (`IsPPTOn`)
intermediate step toward `#1213` (not a registered asymptotic cited endpoint; cf.
`CslibFrontier/Crypto/Computational/SIS/MR07Reduction.lean`). It defines a `k`-trial fine-grid
Gaussian distance test (`Cslib.Crypto.gapSVPOfBDD`) mapping finite `GapSVP_γ` inputs to `BDD`
queries, with an unconditional strict-PPT (`IsPPTOn`) certificate, concrete per-instance
NO-instance completeness, and unconditional YES-instance soundness against arbitrary (possibly
adversarial) `BDD` algorithms.

## Scope and deviations

* **Finite-parameter step (not an asymptotic endpoint):** `gapSVPOfBDD_no_prob_ge` and
  `gapSVPOfBDD_yes_prob_ge` state concrete per-instance bounds for a fixed full-rank integer basis
  `B : Matrix (Fin n) (Fin n) ℤ`, rational squared threshold `dSq > 0`, and trial count `k : ℕ`,
  leaving the asymptotic `#1213` promise-problem reduction open.
* **Fine-grid discretization:** Rather than sampling continuous Gaussians over `ℝⁿ`, each trial
  samples from the discrete Gaussian on the fine grid `(1 / dSq.den) ℤⁿ` via
  `MR07.sampleGridGaussian` at width `s = 8 √dSq`, incurring an explicit per-trial `CloseTo`
  discrepancy of at most `1 / (64 * (k + 1))`.
* **Approximation-factor mapping:** NO-instance completeness assumes `γ ≥ 16 √n` and queries `A`
  on length-`n` rational target vectors at squared radius `64 n dSq` (`d' = 8 √n √dSq`), so
  `2 d' < λ₁(L(B))` whenever `GapSVP.IsNo γ (intLattice B) √dSq`; this maps `GapSVP_γ` to
  `BDD_{γ / (16 √n)}` (relative decoding radius `d' / λ₁(L(B)) < 8 √n / γ ≤ 1 / 2`).
* **Non-triviality regime:** At `k = 4`, YES-instance soundness gives `≥ 1 - (2 / 3) ^ 4 =
  65 / 81 ≥ 3 / 4` for all `n ≥ 1`, while the NO-instance lower bound
  `1 - k * (δ_BDD + (1 / 4) ^ n + 1 / (64 * (k + 1)))` is negative at `n = 1, k = 4`
  (`4 * (1 / 4 + 1 / 320) > 1`), becomes strictly positive for `n ≥ 2` at small `δ_BDD` (e.g.,
  `39 / 80` at `n = 2, k = 4, δ_BDD = 1 / 16`), and exceeds `2 / 3` for `n ≥ 4, k = 4,
  δ_BDD ≤ 1 / 16` (`231 / 320 > 2 / 3`).

## Construction

Given a `BDD` algorithm `A : BDDInput → ProbComp (List ℤ)`, a trial count `k : ℕ`, and a
`GapSVPInput` `(secParam, basisB, distSq)` with dimension `n = basisB.numRows`:

1. Set the fine grid modulus `M = distSq.den` (`M ≥ 1`), Gaussian squared width `s² = 64 · distSq`
   (`s = 8 √distSq`, ensuring `M · s ≥ 8` whenever `distSq > 0`), and explicit polytime unary
   sampler parameters so that each trial's grid-sampling `CloseTo` discrepancy is at most
   `1 / (64 * (k + 1))`.
2. In each independent trial:
   - Draw `(u, y) ← sampleGridGaussian ⟨n, M, basisB, 64 · distSq, 0, tail, prec, maxTrials⟩`,
     realizing `u / M = (-r) mod P(B)` and `y = r + u / M ∈ L(B)` for `r ~ D_{(1 / M) ℤⁿ, s, 0}`.
   - Query `x ← A ⟨secParam, basisB, u / M, 64 · n · distSq⟩` on a length-`n` target vector with
     radius `d' = 8 √n √distSq = s √n`.
   - Vote `false` (`NO`) if `x` matches `y` in its first `n` coordinates, and `true` (`YES`)
     otherwise.
3. Repeat `k` independent trials (`gapSVPOfBDD`) and output `false` (`NO`) iff all `k` trials vote
   `NO` (else `true` = `YES`).

## Main definitions

* `Cslib.Crypto.gapSVPOfBDD`: finite-parameter `k`-trial fine-grid Gaussian distance test from
  `GapSVP_γ` inputs to `BDD` (step toward `#1213`).

## Main results

* `Cslib.Crypto.closeTo_discreteGaussian_shift`: shifting a centered discrete Gaussian
  `D_{L, s, 0}` by a lattice vector `v ∈ L` moves it by at most
  `√(exp (2π ‖v‖² / s²) - 1) / 2` in `CloseTo`, with no smoothing-parameter hypothesis.
* `Cslib.Crypto.isPPTOn_gapSVPOfBDD`: unconditional strict-PPT certificate for `gapSVPOfBDD`
  from any strict-PPT `BDD` solver `A` and polytime unary trial schedule `k`.
* `Cslib.Crypto.gapSVPOfBDD_no_prob_ge`: finite-parameter NO-instance completeness step toward
  `#1213`: when `16 √n ≤ γ`, `GapSVP.IsNo γ (intLattice B) √dSq`, and `A` solves valid length-`n`,
  radius-`8 √n √dSq` `BDD` instances (mapping `GapSVP_γ` to `BDD_{γ / (16 √n)}`) with probability
  `≥ 1 - δ_BDD`, `gapSVPOfBDD` outputs `false` (`NO`) with probability at least
  `1 - k * (δ_BDD + (1 / 4) ^ n + 1 / (64 * (k + 1)))` (negative at `n = 1, k = 4`; non-trivial
  for `n ≥ 2` and `> 2 / 3` for `n ≥ 4, k = 4, δ_BDD ≤ 1 / 16`).
* `Cslib.Crypto.gapSVPOfBDD_yes_prob_ge`: finite-parameter unconditional YES-instance soundness
  step toward `#1213`: for *any* `A : BDDInput → ProbComp (List ℤ)` (without correctness or
  efficiency assumptions), whenever `1 ≤ n` and `GapSVP.IsYes (intLattice B) √dSq`, `gapSVPOfBDD`
  outputs `true` (`YES`) with probability at least `1 - (2 / 3) ^ k` (in particular,
  `≥ 65 / 81 ≥ 3 / 4` at `k = 4`).

## References

Cited only as general background on lattice problems and worst-case to average-case reductions
(exact section and lemma locators were not locally inspected against the primary PDFs, and this
fine-grid `GapSVP → BDD` distance test is not attributed to `[Regev2009]`):

* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Module ProbabilityTheory Turing.MultiTapeTM ComputableInPolyTime ZLattice
open scoped BDDInput GapSVPInput GridSampleInput IntTable BigOperators ENNReal NNReal
  RealInnerProductSpace _root_.Matrix

attribute [local irreducible] BDDInput.enc GapSVPInput.enc GridSampleInput.enc IntTable.enc
  encRat encIntBin encNat encUnary

/-! ### 1. Shifted Discrete-Gaussian Statistical Closeness -/

private theorem gaussianWeight_sub_sq_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : ℝ) (hs : 0 < s) (x v : E) :
    gaussianWeight s (x - v) ^ 2 / gaussianWeight s x =
      Real.exp (2 * Real.pi * ‖v‖ ^ 2 / s ^ 2) * gaussianWeight s (x - (2 : ℝ) • v) := by
  unfold gaussianWeight
  rw [sq, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
  congr 1
  simp only [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0]
  ring

private theorem amgm_abs_sub_le {a b lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    |a - b| ≤
      (1 / (2 * lam)) * (b ^ 2 / a) + (1 / (2 * lam) + lam / 2) * a - (1 / lam) * b := by
  have hsq : 0 ≤ (|a - b| - lam * a) ^ 2 := sq_nonneg _
  have hsq_abs : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs (a - b)
  have hden : 0 < 2 * lam * a := by positivity
  rw [show (1 / (2 * lam)) * (b ^ 2 / a) + (1 / (2 * lam) + lam / 2) * a - (1 / lam) * b =
      ((a - b) ^ 2 + lam ^ 2 * a ^ 2) / (2 * lam * a) by
    field_simp [ha.ne', hlam.ne']
    ring]
  rw [le_div_iff₀ hden]
  nlinarith

/-- Shifting a centered discrete Gaussian `D_{L, s, 0}` by a lattice vector `v ∈ L` changes the
distribution by at most `√(exp (2π ‖v‖² / s²) - 1) / 2` in `CloseTo`, proved directly via the
exact chi-squared second moment on `L` without any smoothing-parameter or full-rank hypothesis. -/
theorem closeTo_discreteGaussian_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (v : L) :
    CloseTo (ZLattice.discreteGaussian L s hs 0) (ZLattice.discreteGaussian L s hs (v : E))
      (ENNReal.ofReal (Real.sqrt (Real.exp (2 * Real.pi * ‖(v : E)‖ ^ 2 / s ^ 2) - 1) / 2)) := by
  by_cases hv : (v : E) = 0
  · rw [hv]
    exact (CloseTo.refl _).mono zero_le
  set c : ℝ := Real.exp (2 * Real.pi * ‖(v : E)‖ ^ 2 / s ^ 2) - 1
  have hv_norm : 0 < ‖(v : E)‖ := norm_pos_iff.mpr hv
  have hexp_arg : 0 < 2 * Real.pi * ‖(v : E)‖ ^ 2 / s ^ 2 := by positivity
  have hc_pos : 0 < c := sub_pos.mpr (Real.one_lt_exp_iff.mpr hexp_arg)
  set lam : ℝ := Real.sqrt c
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hc_pos
  have hlam_sq : lam ^ 2 = c := Real.sq_sqrt hc_pos.le
  set μ₀ := ZLattice.discreteGaussian L s hs 0
  set μᵥ := ZLattice.discreteGaussian L s hs (v : E)
  set Z : ℝ := ZLattice.gaussianMass L s 0
  have hZ_pos : 0 < Z := ZLattice.gaussianMass_pos L s hs 0
  have hZv : ZLattice.gaussianMass L s (v : E) = Z := by
    simpa only [zero_add] using ZLattice.gaussianMass_add L s 0 v
  have hZ2v : ZLattice.gaussianMass L s (((2 : ℤ) • v : L) : E) = Z := by
    simpa only [zero_add] using ZLattice.gaussianMass_add L s 0 ((2 : ℤ) • v)
  have h2v_coe : (((2 : ℤ) • v : L) : E) = (2 : ℝ) • (v : E) := by
    change (2 : ℤ) • (v : E) = (2 : ℝ) • (v : E)
    rw [← Int.cast_smul_eq_zsmul ℝ]
    norm_num
  let a : L → ℝ := fun z => (μ₀ z).toReal
  let b : L → ℝ := fun z => (μᵥ z).toReal
  let w₂ : L → ℝ := fun z =>
    Real.exp (2 * Real.pi * ‖(v : E)‖ ^ 2 / s ^ 2) *
      (gaussianWeight s ((z : E) - (((2 : ℤ) • v : L) : E)) / Z)
  have ha_eq (z : L) : a z = gaussianWeight s ((z : E) - 0) / Z :=
    ZLattice.discreteGaussian_apply_toReal L s hs 0 z
  have hb_eq (z : L) : b z = gaussianWeight s ((z : E) - (v : E)) / Z := by
    dsimp only [b, μᵥ]
    rw [ZLattice.discreteGaussian_apply_toReal, hZv]
  have hw₂_eq (z : L) : b z ^ 2 / a z = w₂ z := by
    rw [ha_eq z, hb_eq z]
    simp only [sub_zero, w₂, h2v_coe]
    have hg0 : gaussianWeight s (z : E) ≠ 0 := (gaussianWeight_pos s _).ne'
    have hZ0 : Z ≠ 0 := hZ_pos.ne'
    calc
      (gaussianWeight s ((z : E) - (v : E)) / Z) ^ 2 / (gaussianWeight s (z : E) / Z) =
          (gaussianWeight s ((z : E) - (v : E)) ^ 2 / gaussianWeight s (z : E)) / Z := by
        field_simp [hg0, hZ0]
      _ = Real.exp (2 * Real.pi * ‖(v : E)‖ ^ 2 / s ^ 2) *
            (gaussianWeight s ((z : E) - (2 : ℝ) • (v : E)) / Z) := by
        rw [gaussianWeight_sub_sq_div s hs (z : E) (v : E), mul_div_assoc]
  have ha_sum : Summable a :=
    (funext ha_eq).symm ▸ (ZLattice.summable_gaussianWeight L s hs 0).div_const Z
  have hb_sum : Summable b :=
    (funext hb_eq).symm ▸ (ZLattice.summable_gaussianWeight L s hs (v : E)).div_const Z
  have hw₂_sum : Summable w₂ :=
    ((ZLattice.summable_gaussianWeight L s hs (((2 : ℤ) • v : L) : E)).div_const Z).mul_left _
  have ha_tsum : ∑' z : L, a z = 1 := by
    rw [tsum_congr ha_eq, tsum_div_const]
    exact div_self hZ_pos.ne'
  have hb_tsum : ∑' z : L, b z = 1 := by
    rw [tsum_congr hb_eq, tsum_div_const,
      show (∑' z : L, gaussianWeight s ((z : E) - (v : E))) = Z from hZv]
    exact div_self hZ_pos.ne'
  have hw₂_tsum : ∑' z : L, w₂ z = 1 + lam ^ 2 := by
    dsimp only [w₂]
    rw [tsum_mul_left, tsum_div_const,
      show (∑' z : L, gaussianWeight s ((z : E) - (((2 : ℤ) • v : L) : E))) = Z from hZ2v,
      div_self hZ_pos.ne', mul_one]
    linarith [hlam_sq]
  let g : L → ℝ := fun z =>
    (1 / (2 * lam)) * w₂ z + (1 / (2 * lam) + lam / 2) * a z - (1 / lam) * b z
  have hg_sum : Summable g :=
    ((hw₂_sum.mul_left _).add (ha_sum.mul_left _)).sub (hb_sum.mul_left _)
  have hpt (z : L) : |a z - b z| ≤ g z := by
    have haz : 0 < a z := by
      rw [ha_eq z]
      exact div_pos (gaussianWeight_pos _ _) hZ_pos
    simpa only [g, hw₂_eq z] using amgm_abs_sub_le (b := b z) haz hlam_pos
  have habs_sum : Summable fun z : L => |a z - b z| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hg_sum
  have htsum_le : ∑' z : L, |a z - b z| ≤ lam := by
    have hle := habs_sum.tsum_le_tsum hpt hg_sum
    have hg_val : ∑' z : L, g z = lam := by
      dsimp only [g]
      rw [Summable.tsum_sub ((hw₂_sum.mul_left _).add (ha_sum.mul_left _)) (hb_sum.mul_left _),
        Summable.tsum_add (hw₂_sum.mul_left _) (ha_sum.mul_left _),
        tsum_mul_left (a := 1 / (2 * lam)) (f := w₂),
        tsum_mul_left (a := 1 / (2 * lam) + lam / 2) (f := a),
        tsum_mul_left (a := 1 / lam) (f := b),
        hw₂_tsum, ha_tsum, hb_tsum]
      field_simp [hlam_pos.ne']
      ring
    exact hle.trans_eq hg_val
  rw [closeTo_iff_tsum_tsub_le]
  have h2 : 2 * ∑' z : L, (μ₀ z - μᵥ z) = ∑' z : L, ENNReal.ofReal |a z - b z| := by
    rw [two_mul]
    conv_lhs =>
      rhs
      rw [PMF.tsum_tsub_comm μ₀ μᵥ]
    rw [← tsum_add]
    exact tsum_congr fun z =>
      (PMF.ofReal_abs_toReal_sub (μ₀.apply_ne_top z) (μᵥ.apply_ne_top z)).symm
  have hsum_enn : 2 * ∑' z : L, (μ₀ z - μᵥ z) ≤ 2 * ENNReal.ofReal (lam / 2) := by
    rw [h2, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) habs_sum]
    have hmul : (2 : ℝ≥0∞) * ENNReal.ofReal (lam / 2) = ENNReal.ofReal lam := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [hmul]
    exact ENNReal.ofReal_le_ofReal htsum_le
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hsum_enn

/-! ### 2. Grid-Sampler Parameter Schedules & Quantitative Bounds -/

private def gapSVPTail (n k : ℕ) : ℕ :=
  Nat.clog 2 (48 * (n + 1) * (k + 1) + 1) + 2

private def gapSVPPrec (n k : ℕ) : ℕ :=
  let t := gapSVPTail n k
  Nat.clog 2 (48 * (n + 1) * (k + 1) * (8 * t + 24) + 1) + 4

private def gapSVPMaxTrials (n k : ℕ) : ℕ :=
  let t := gapSVPTail n k
  16 * (2 * t + 6) * t

private noncomputable def gapSVPGridErr (n k : ℕ) : ℝ :=
  let t := gapSVPTail n k
  let prec := gapSVPPrec n k
  let maxTrials := gapSVPMaxTrials n k
  let ε : ℝ := 1 / 400
  (n : ℝ) *
    ((1 - 1 / (16 * (2 * (t : ℝ) + 6))) ^ maxTrials
      + (8 * (t : ℝ) + 24) / (2 : ℝ) ^ prec
      + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (t : ℝ) ^ 2)))

private theorem gapSVP_hprec_ok (n k : ℕ) :
    8 * (2 * gapSVPTail n k + 6) ≤ 2 ^ gapSVPPrec n k := by
  set t := gapSVPTail n k
  have h1 : 1 ≤ 48 * (n + 1) * (k + 1) := Nat.succ_le_of_lt (by positivity)
  have hclog : 48 * (n + 1) * (k + 1) * (8 * t + 24) + 1 ≤
      2 ^ Nat.clog 2 (48 * (n + 1) * (k + 1) * (8 * t + 24) + 1) :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have hprec_eq : 2 ^ gapSVPPrec n k =
      16 * 2 ^ Nat.clog 2 (48 * (n + 1) * (k + 1) * (8 * t + 24) + 1) := by
    unfold gapSVPPrec
    rw [pow_add]
    ring
  rw [hprec_eq]
  have hmul : 8 * t + 24 ≤ 48 * (n + 1) * (k + 1) * (8 * t + 24) :=
    Nat.le_mul_of_pos_left _ h1
  omega

private theorem gapSVPGridErr_nonneg (n k : ℕ) : 0 ≤ gapSVPGridErr n k := by
  unfold gapSVPGridErr
  have hd : (1 : ℝ) ≤ 16 * (2 * (gapSVPTail n k : ℝ) + 6) := by
    linarith [Nat.cast_nonneg (α := ℝ) (gapSVPTail n k)]
  have hbase : 0 ≤ 1 - 1 / (16 * (2 * (gapSVPTail n k : ℝ) + 6)) := by
    have : 1 / (16 * (2 * (gapSVPTail n k : ℝ) + 6)) ≤ 1 := div_le_one_of_le₀ hd (by positivity)
    linarith
  positivity

private theorem gapSVPGridErr_le (n k : ℕ) :
    gapSVPGridErr n k ≤ 1 / (64 * ((k : ℝ) + 1)) := by
  unfold gapSVPGridErr
  set t := gapSVPTail n k
  set prec := gapSVPPrec n k
  set maxTrials := gapSVPMaxTrials n k
  have ht_ge2 : 2 ≤ t := by
    dsimp only [t, gapSVPTail]
    omega
  have htR_ge2 : (2 : ℝ) ≤ t := by exact_mod_cast ht_ge2
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2t_ge : 192 * (n : ℝ) * ((k : ℝ) + 1) ≤ (2 : ℝ) ^ t := by
    have hclog : 48 * (n + 1) * (k + 1) + 1 ≤
        2 ^ Nat.clog 2 (48 * (n + 1) * (k + 1) + 1) :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have hclogR : 48 * ((n : ℝ) + 1) * ((k : ℝ) + 1) + 1 ≤
        (2 : ℝ) ^ Nat.clog 2 (48 * (n + 1) * (k + 1) + 1) := by exact_mod_cast hclog
    have hpow : (2 : ℝ) ^ t = 4 * (2 : ℝ) ^ Nat.clog 2 (48 * (n + 1) * (k + 1) + 1) := by
      dsimp only [t, gapSVPTail]
      rw [pow_add]
      ring
    rw [hpow]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hclogR, hkpos, hn0]
  have hn_div_2t : (n : ℝ) / (2 : ℝ) ^ t ≤ 1 / (192 * ((k : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h2t_ge]
  have ht1 : (n : ℝ) * (1 - 1 / (16 * (2 * (t : ℝ) + 6))) ^ maxTrials ≤
      1 / (192 * ((k : ℝ) + 1)) := by
    set d : ℝ := 16 * (2 * (t : ℝ) + 6)
    have hd_pos : 0 < d := by positivity
    have h1 : 1 - 1 / d ≤ Real.exp (-(1 / d)) := by linarith [Real.add_one_le_exp (-(1 / d))]
    have hbase0 : 0 ≤ 1 - 1 / d := by
      have : (1 : ℝ) ≤ d := by
        dsimp only [d]
        linarith only [htR_ge2]
      have : 1 / d ≤ 1 := div_le_one_of_le₀ this hd_pos.le
      linarith only [this]
    have hpow : (1 - 1 / d) ^ maxTrials ≤ Real.exp (-(t : ℝ)) := by
      calc
        (1 - 1 / d) ^ maxTrials ≤ (Real.exp (-(1 / d))) ^ maxTrials :=
          pow_le_pow_left₀ hbase0 h1 maxTrials
        _ = Real.exp ((maxTrials : ℝ) * (-(1 / d))) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp (-(t : ℝ)) := by
          congr 1
          dsimp only [maxTrials, gapSVPMaxTrials, d, t]
          push_cast
          field_simp
    calc
      (n : ℝ) * (1 - 1 / d) ^ maxTrials ≤ (n : ℝ) * (1 / (2 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left
          (hpow.trans ((Real.exp_le_half_pow t le_rfl).trans_eq (by rw [one_div_pow])))
          (Nat.cast_nonneg n)
      _ = (n : ℝ) / (2 : ℝ) ^ t := by ring
      _ ≤ 1 / (192 * ((k : ℝ) + 1)) := hn_div_2t
  have ht2 : (n : ℝ) * ((8 * (t : ℝ) + 24) / (2 : ℝ) ^ prec) ≤ 1 / (768 * ((k : ℝ) + 1)) := by
    set argN : ℕ := 48 * (n + 1) * (k + 1) * (8 * t + 24) + 1
    have hclogR : (argN : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 argN := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) argN
    have hpow : (2 : ℝ) ^ prec = 16 * (2 : ℝ) ^ Nat.clog 2 argN := by
      dsimp only [prec, gapSVPPrec, argN]
      rw [pow_add]
      ring
    have harg_eq : (argN : ℝ) = 48 * ((n : ℝ) + 1) * ((k : ℝ) + 1) * (8 * (t : ℝ) + 24) + 1 := by
      dsimp only [argN]
      push_cast
      ring
    have h2prec_ge : 768 * (n : ℝ) * ((k : ℝ) + 1) * (8 * (t : ℝ) + 24) ≤ (2 : ℝ) ^ prec := by
      have hpos_t : 0 ≤ ((k : ℝ) + 1) * (8 * (t : ℝ) + 24) := by positivity
      linarith only [hclogR, hpow, harg_eq, hpos_t]
    have hdiv : (n : ℝ) * ((8 * (t : ℝ) + 24) / (2 : ℝ) ^ prec) =
        ((n : ℝ) * (8 * (t : ℝ) + 24)) / (2 : ℝ) ^ prec := by ring
    rw [hdiv, div_le_div_iff₀ (by positivity) (by positivity)]
    have hrew : (n : ℝ) * (8 * (t : ℝ) + 24) * (768 * ((k : ℝ) + 1)) =
        768 * (n : ℝ) * ((k : ℝ) + 1) * (8 * (t : ℝ) + 24) := by ring
    linarith only [h2prec_ge, hrew]
  have ht3 : (n : ℝ) * ((1 + (1 / 400 : ℝ)) / (1 - 1 / 400) *
      (2 * Real.exp (-Real.pi * (t : ℝ) ^ 2))) ≤ 1 / (192 * ((k : ℝ) + 1)) := by
    have hfrac : (1 + (1 / 400 : ℝ)) / (1 - 1 / 400) ≤ 3 / 2 := by norm_num
    have hexp_le : Real.exp (-Real.pi * (t : ℝ) ^ 2) ≤ (1 / 3 : ℝ) * (1 / (2 : ℝ) ^ t) := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsq : 2 * (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith only [htR_ge2]
      have harg : -Real.pi * (t : ℝ) ^ 2 ≤ -((t : ℝ) + 2) := by
        nlinarith only [hpi3, htR_ge2, hsq]
      have h1 : Real.exp (-Real.pi * (t : ℝ) ^ 2) ≤ Real.exp (-((t : ℝ) + 2)) :=
        Real.exp_le_exp.mpr harg
      have hsplit : Real.exp (-((t : ℝ) + 2)) = Real.exp (-2 : ℝ) * Real.exp (-(t : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        Real.exp (-Real.pi * (t : ℝ) ^ 2) ≤ Real.exp (-2 : ℝ) * Real.exp (-(t : ℝ)) := by
          rw [← hsplit]
          exact h1
        _ ≤ (1 / 3 : ℝ) * (1 / (2 : ℝ) ^ t) :=
          mul_le_mul Real.exp_neg_two_le_one_third
            ((Real.exp_le_half_pow t le_rfl).trans_eq (by rw [one_div_pow]))
            (Real.exp_pos _).le (by norm_num)
    have hinner : (1 + (1 / 400 : ℝ)) / (1 - 1 / 400) * (2 * Real.exp (-Real.pi * (t : ℝ) ^ 2)) ≤
        1 / (2 : ℝ) ^ t := by
      calc
        (1 + (1 / 400 : ℝ)) / (1 - 1 / 400) * (2 * Real.exp (-Real.pi * (t : ℝ) ^ 2)) ≤
            (3 / 2 : ℝ) * (2 * ((1 / 3 : ℝ) * (1 / (2 : ℝ) ^ t))) :=
          mul_le_mul hfrac (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
            (by positivity) (by norm_num)
        _ = 1 / (2 : ℝ) ^ t := by ring
    calc
      (n : ℝ) * ((1 + (1 / 400 : ℝ)) / (1 - 1 / 400) * (2 * Real.exp (-Real.pi * (t : ℝ) ^ 2))) ≤
          (n : ℝ) * (1 / (2 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n)
      _ = (n : ℝ) / (2 : ℝ) ^ t := by ring
      _ ≤ 1 / (192 * ((k : ℝ) + 1)) := hn_div_2t
  have hcomb :
      1 / (192 * ((k : ℝ) + 1)) + 1 / (768 * ((k : ℝ) + 1)) + 1 / (192 * ((k : ℝ) + 1)) ≤
        1 / (64 * ((k : ℝ) + 1)) := by
    field_simp [hkpos.ne']
    norm_num
  have hdist :
      (n : ℝ) *
        ((1 - 1 / (16 * (2 * (t : ℝ) + 6))) ^ maxTrials
          + (8 * (t : ℝ) + 24) / (2 : ℝ) ^ prec
          + (1 + (1 / 400 : ℝ)) / (1 - 1 / 400) * (2 * Real.exp (-Real.pi * (t : ℝ) ^ 2))) =
      (n : ℝ) * (1 - 1 / (16 * (2 * (t : ℝ) + 6))) ^ maxTrials +
        (n : ℝ) * ((8 * (t : ℝ) + 24) / (2 : ℝ) ^ prec) +
        (n : ℝ) * ((1 + (1 / 400 : ℝ)) / (1 - 1 / 400) *
          (2 * Real.exp (-Real.pi * (t : ℝ) ^ 2))) := by ring
  linarith [ht1, ht2, ht3, hcomb, hdist]

private theorem gapSVP_grid_scale_ge_eight {dSq : ℚ} (hdSq : 0 < dSq) :
    (8 : ℝ) ≤ (dSq.den : ℝ) * Real.sqrt ((64 * dSq : ℚ) : ℝ) := by
  have hnum_pos : (0 : ℤ) < dSq.num := Rat.num_pos.mpr hdSq
  have hnum1 : (1 : ℝ) ≤ (dSq.num : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ dSq.num by omega)
  have hden1 : (1 : ℝ) ≤ (dSq.den : ℝ) := by exact_mod_cast dSq.den_pos
  have hden0 : (dSq.den : ℝ) ≠ 0 := by positivity
  have hcast : (dSq : ℝ) = (dSq.num : ℝ) / (dSq.den : ℝ) := Rat.cast_def dSq
  have hsq : (8 : ℝ) ^ 2 ≤ ((dSq.den : ℝ) * Real.sqrt ((64 * dSq : ℚ) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast (show (0 : ℚ) ≤ 64 * dSq by positivity))]
    push_cast
    rw [hcast]
    have heq : (dSq.den : ℝ) ^ 2 * (64 * ((dSq.num : ℝ) / (dSq.den : ℝ))) =
        64 * (dSq.num : ℝ) * (dSq.den : ℝ) := by
      field_simp [hden0]
    rw [heq]
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

private theorem gapSVP_dualMass_intReal_le {dSq : ℚ} (hdSq : 0 < dSq) :
    ZLattice.gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal)
        (1 / ((dSq.den : ℝ) * Real.sqrt ((64 * dSq : ℚ) : ℝ))) 0 - 1 ≤
      1 / 400 := by
  set s' : ℝ := (dSq.den : ℝ) * Real.sqrt ((64 * dSq : ℚ) : ℝ)
  have hs8 : (8 : ℝ) ≤ s' := gapSVP_grid_scale_ge_eight hdSq
  refine ZLattice.gaussianMass_dual_sub_one_le_of_gap intLatticeReal s' (by linarith) 1 one_pos
    (fun _ hw => ZLattice.one_le_norm_of_mem_dualSubmodule_intLatticeReal hw)
    (1 / 400) (by norm_num) ?_
  rw [Module.finrank_self, pow_one, one_pow, mul_one]
  have harg : -3 * Real.pi * s' ^ 2 / 4 ≤ -((10 : ℕ) : ℝ) := by
    cast_nlinarith [Real.pi_gt_three]
  have hexp : Real.exp (-3 * Real.pi * s' ^ 2 / 4) ≤ (1 / 2 : ℝ) ^ (10 : ℕ) :=
    (Real.exp_le_exp.mpr harg).trans (Real.exp_le_half_pow 10 le_rfl)
  linarith [show (2 : ℝ) * (1 / 2 : ℝ) ^ (10 : ℕ) ≤ (1 / 400 : ℝ) / (1 + 1 / 400) by norm_num]

/-! ### 3. Reduction Algorithm & Strict-PPT Certificate -/

private noncomputable def gapSVPOfBDDTrial (A : BDDInput → ProbComp (List ℤ)) (k : ℕ)
    (inp : GapSVPInput) : ProbComp Bool := do
  let n := inp.basisB.numRows
  let M := inp.distSq.den
  let tail := gapSVPTail n k
  let prec := gapSVPPrec n k
  let maxTrials := gapSVPMaxTrials n k
  let gsInp : GridSampleInput :=
    ⟨n, M, inp.basisB, 64 * inp.distSq, List.replicate n 0, tail, prec, maxTrials⟩
  let (u, y) ← sampleGridGaussian gsInp
  let target : List ℚ := (List.range n).map fun i => Rat.divInt (u.getD i 0) (M : ℤ)
  let dPrimeSq : ℚ := 64 * (n : ℚ) * inp.distSq
  let x ← A ⟨inp.secParam, inp.basisB, target, dPrimeSq⟩
  pure (!((List.range n).all fun i => decide (x.getD i 0 = y.getD i 0)))

/-- Finite-parameter step toward `#1213` (not a registered asymptotic endpoint): `k`-trial
fine-grid `(1 / dSq.den) ℤⁿ` Gaussian distance test mapping `GapSVP_γ` inputs to length-`n` `BDD`
queries at squared radius `64 n dSq`. Outputs `false` (`NO`) iff every trial votes `NO`, and
`true` (`YES`) if at least one trial votes `YES`. -/
noncomputable def gapSVPOfBDD (A : BDDInput → ProbComp (List ℤ)) (k : ℕ)
    (inp : GapSVPInput) : ProbComp Bool :=
  (fun c => decide (0 < c)) <$> OracleComp.countTrue k (gapSVPOfBDDTrial A k inp)

@[local fun_prop]
private theorem computableInPolyTime_gapSVPTail {α : Type} {encIn : α ↪ List Bool}
    {n k : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => gapSVPTail (n a) (k a)) encIn encUnary := by
  realize_ppt [gapSVPTail]

@[local fun_prop]
private theorem computableInPolyTime_gapSVPPrec {α : Type} {encIn : α ↪ List Bool}
    {n k : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => gapSVPPrec (n a) (k a)) encIn encUnary := by
  realize_ppt [gapSVPPrec]

@[local fun_prop]
private theorem computableInPolyTime_gapSVPMaxTrials {α : Type} {encIn : α ↪ List Bool}
    {n k : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => gapSVPMaxTrials (n a) (k a)) encIn encUnary := by
  realize_ppt [gapSVPMaxTrials]

/-- Finite-parameter step toward `#1213`: unconditional strict-PPT certificate for `gapSVPOfBDD`.
If `A` is `IsPPTOn BDDInput.enc (encList encIntBin)` and `k` is computable in polynomial time in
unary from `GapSVPInput.enc`, then `fun inp => gapSVPOfBDD A (k inp) inp` is
`IsPPTOn GapSVPInput.enc encBool`. -/
theorem isPPTOn_gapSVPOfBDD {A : BDDInput → ProbComp (List ℤ)}
    (hA : IsPPTOn BDDInput.enc (encList encIntBin) A)
    {k : GapSVPInput → ℕ} (hk : ComputableInPolyTime k GapSVPInput.enc encUnary) :
    IsPPTOn GapSVPInput.enc encBool (fun inp => gapSVPOfBDD A (k inp) inp) := by
  have _ := isPPTOn_sampleGridGaussian
  have htrial : IsPPTOn GapSVPInput.enc encBool (fun inp => gapSVPOfBDDTrial A (k inp) inp) := by
    realize_ppt [gapSVPOfBDDTrial]
  exact (htrial.countTrue hk).map (by realize_ppt)

/-! ### 4. Shared Ideal-Trial `CloseTo` Bridge & Repetition Law -/

private noncomputable def gridSplitOf {n M : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (hM : 0 < M) (r : gridLattice n M) : GridRep B M × intLattice B :=
  let c := mkGridRep B hB M hM (-r.val) (Submodule.neg_mem _ r.property)
  have hy : r.val + c.toVec ∈ intLattice B := by
    have heq : r.val + c.toVec = -(-r.val - modParallelepiped B (-r.val)) := by
      rw [← mkGridRep_toVec B hB M hM (-r.val) (Submodule.neg_mem _ r.property)]
      abel
    exact heq ▸ Submodule.neg_mem _ (sub_modParallelepiped_mem hB (-r.val))
  (c, ⟨r.val + c.toVec, hy⟩)

private theorem gridSplitOf_fst_toVec {n M : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (hM : 0 < M) (r : gridLattice n M) :
    (gridSplitOf B hB hM r).1.toVec = modParallelepiped B (-r.val) :=
  mkGridRep_toVec B hB M hM (-r.val) (Submodule.neg_mem _ r.property)

private noncomputable def trialCont (A : BDDInput → ProbComp (List ℤ))
    (κ n M : ℕ) (TB : IntTable) (dSq : ℚ) (uy : List ℤ × List ℤ) : PMF Bool :=
  let target : List ℚ := (List.range n).map fun i => Rat.divInt (uy.1.getD i 0) (M : ℤ)
  let dPrimeSq : ℚ := 64 * (n : ℚ) * dSq
  (ProbComp.eval (A ⟨κ, TB, target, dPrimeSq⟩)).map fun x =>
    !((List.range n).all fun i => decide (x.getD i 0 = uy.2.getD i 0))

private theorem closeTo_eval_gapSVPOfBDDTrial_ideal
    (A : BDDInput → ProbComp (List ℤ)) {n : ℕ} (k κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq) :
    let s : ℝ := Real.sqrt ((64 * dSq : ℚ) : ℝ)
    have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (show (0 : ℚ) < 64 * dSq by positivity))
    CloseTo (ProbComp.eval (gapSVPOfBDDTrial A k ⟨κ, RowTable.ofMatrix B, dSq⟩))
      ((ZLattice.discreteGaussian (gridLattice n dSq.den) s hs 0).bind fun r =>
        trialCont A κ n dSq.den (RowTable.ofMatrix B) dSq
          (gridPairToLists (gridSplitOf B hB dSq.den_pos r)))
      (ENNReal.ofReal (gapSVPGridErr n k)) := by
  intro s hs
  set M := dSq.den
  have hM : 0 < M := dSq.den_pos
  set gsInp : GridSampleInput :=
    ⟨n, M, RowTable.ofMatrix B, 64 * dSq, List.replicate n 0,
      gapSVPTail n k, gapSVPPrec n k, gapSVPMaxTrials n k⟩
  have htail1 : 1 ≤ gsInp.tail := by
    dsimp only [gsInp, gapSVPTail]
    omega
  have hgs_close := closeTo_eval_sampleGridGaussian_idealGridSample gsInp B rfl rfl
    (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt) hB
    (show (0 : ℚ) < 64 * dSq by positivity) hM
    (le_trans (by norm_num) (gapSVP_grid_scale_ge_eight hdSq))
    htail1
    (by norm_num : (0 : ℝ) ≤ 1 / 400) (by norm_num : (1 / 400 : ℝ) ≤ 1 / 2)
    (gapSVP_dualMass_intReal_le hdSq) (gapSVP_hprec_ok n k)
  have htVec0 : (WithLp.toLp 2 fun i : Fin n => ((List.replicate n (0 : ℚ)).getD i.val 0 : ℝ)) =
      (0 : EuclideanSpace ℝ (Fin n)) := by
    ext i
    simp [List.getD_eq_getElem?_getD]
  have hclose_lists : CloseTo (ProbComp.eval (sampleGridGaussian gsInp))
      ((idealGridSample B hB M hM s hs 0).map gridPairToLists)
      (ENNReal.ofReal (gapSVPGridErr n k)) := by
    have hmap := hgs_close.map (gridPairToLists (B := B) (q := M))
    have hlhs : ((ProbComp.eval (sampleGridGaussian gsInp)).map (decodeGridPair B M)).map
        gridPairToLists = ProbComp.eval (sampleGridGaussian gsInp) := by
      rw [PMF.map_comp]
      conv_rhs => rw [← PMF.map_id (ProbComp.eval (sampleGridGaussian gsInp))]
      refine PMF.map_congr_on_support _ _ _ fun p hp => ?_
      obtain ⟨gy, hlist, hdec⟩ := mem_support_sampleGridGaussian_exists_gridRep gsInp B rfl rfl
        (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt) hB hM hp
      rw [Function.comp_apply, id_eq, hdec, hlist]
    rw [hlhs] at hmap
    simpa only [gsInp, htVec0, gapSVPGridErr] using hmap
  have heval_trial : ProbComp.eval (gapSVPOfBDDTrial A k ⟨κ, RowTable.ofMatrix B, dSq⟩) =
      (ProbComp.eval (sampleGridGaussian gsInp)).bind
        (trialCont A κ n M (RowTable.ofMatrix B) dSq) := by
    unfold gapSVPOfBDDTrial trialCont
    simp only [RowTable.numRows_ofMatrix, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  rw [heval_trial]
  have hbind := hclose_lists.bind_left (trialCont A κ n M (RowTable.ofMatrix B) dSq)
  have hideal_eq : ((idealGridSample B hB M hM s hs 0).map gridPairToLists).bind
      (trialCont A κ n M (RowTable.ofMatrix B) dSq) =
      (ZLattice.discreteGaussian (gridLattice n M) s hs 0).bind fun r =>
        trialCont A κ n M (RowTable.ofMatrix B) dSq
          (gridPairToLists (gridSplitOf B hB hM r)) := by
    rw [idealGridSample_eq_map B hB M hM s hs 0 (gridSplitOf B hB hM)
      (gridSplitOf_fst_toVec B hB hM) (fun _ => rfl), PMF.map_comp, PMF.bind_map]
    rfl
  rwa [hideal_eq] at hbind

private theorem eval_gapSVPOfBDD_false (A : BDDInput → ProbComp (List ℤ)) (k : ℕ)
    (inp : GapSVPInput) :
    ProbComp.eval (gapSVPOfBDD A k inp) false =
      ProbComp.eval (gapSVPOfBDDTrial A k inp) false ^ k := by
  have heval : ProbComp.eval (gapSVPOfBDD A k inp) =
      (ProbComp.eval (OracleComp.replicate k (gapSVPOfBDDTrial A k inp))).map
        fun l => decide (0 < l.count true) := by
    unfold gapSVPOfBDD OracleComp.countTrue
    rw [ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp]
    rfl
  have hset : (fun l : List Bool => decide (0 < l.count true)) ⁻¹' {false} =
      {l : List Bool | ∀ b ∈ l, (!b) = true} := by
    ext l
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, decide_eq_false_iff_not,
      not_lt, Nat.le_zero, List.count_eq_zero]
    constructor
    · intro h b hb
      cases b with
      | false => rfl
      | true => exact (h hb).elim
    · intro h ht
      have := h true ht
      simp at this
  have hsingle : {b : Bool | (!b) = true} = {false} := by
    ext b
    cases b <;> simp
  calc
    ProbComp.eval (gapSVPOfBDD A k inp) false =
        (ProbComp.eval (gapSVPOfBDD A k inp)).toOuterMeasure {false} :=
      (PMF.toOuterMeasure_apply_singleton _ false).symm
    _ = (ProbComp.eval (OracleComp.replicate k (gapSVPOfBDDTrial A k inp))).toOuterMeasure
          {l : List Bool | ∀ b ∈ l, (!b) = true} := by
      rw [heval, PMF.toOuterMeasure_map_apply, hset]
    _ = (ProbComp.eval (gapSVPOfBDDTrial A k inp)).toOuterMeasure {b | (!b) = true} ^ k :=
      ProbComp.toOuterMeasure_replicate_forall (gapSVPOfBDDTrial A k inp) (fun b => !b) k
    _ = ProbComp.eval (gapSVPOfBDDTrial A k inp) false ^ k := by
      rw [hsingle, PMF.toOuterMeasure_apply_singleton]

private theorem gridPairToLists_coord_spec {n M : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (hM : 0 < M) (gy : GridRep B M × intLattice B) (i : Fin n) :
    ((gridPairToLists gy).1.getD i.val 0 : ℝ) / (M : ℝ) = gy.1.toVec i ∧
    ((gridPairToLists gy).2.getD i.val 0 : ℝ) = (gy.2 : EuclideanSpace ℝ (Fin n)) i := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  obtain ⟨m, hm⟩ := (mem_intLattice_iff B gy.2.val).mp gy.2.property
  let r' : List ℤ := List.ofFn fun j : Fin n => (M : ℤ) * (B *ᵥ m) j - gy.1.val j
  have hrVec : ((M : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 (fun j : Fin n => (r'.getD j.val 0 : ℝ)) =
      gy.2.val - gy.1.toVec := by
    ext j
    have hj : j.val < r'.length := by simp [r', j.isLt]
    have hcoord : gy.2.val j = ((B *ᵥ m) j : ℝ) :=
      congrArg (fun w : EuclideanSpace ℝ (Fin n) => w j) hm
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, GridRep.toVec,
      List.getD_eq_getElem _ _ hj, r', List.getElem_ofFn, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, hcoord]
    field_simp [hM0]
  have hspec := gridReduceInt_spec (RowTable.ofMatrix B) B rfl rfl
    (fun a b => RowTable.entry_ofMatrix_of_lt B a.isLt b.isLt) hB hM r'
  obtain ⟨gy', hlist, hfst, hsnd⟩ := gridReduceInt_exists_gridRep (RowTable.ofMatrix B) B rfl rfl
    (fun a b => RowTable.entry_ofMatrix_of_lt B a.isLt b.isLt) hB hM r'
  have hmod : modParallelepiped B (-(gy.2.val - gy.1.toVec)) = gy.1.toVec := by
    have hneg : -(gy.2.val - gy.1.toVec) = gy.1.toVec + (-gy.2.val) := by abel
    rw [hneg, modParallelepiped_add_mem hB (Submodule.neg_mem _ gy.2.property),
      gy.1.modParallelepiped_toVec]
  rw [hrVec, hmod] at hfst
  have hgy1 : gy'.1 = gy.1 := GridRep.ext_toVec hM hfst
  have hgy2 : gy'.2 = gy.2 := Subtype.ext <| by
    rw [hsnd, hrVec, hfst, sub_add_cancel]
  have hgy_eq : gridPairToLists gy = gridReduceInt n M (RowTable.ofMatrix B) r' := by
    rw [← Prod.ext hgy1 hgy2, hlist]
  obtain ⟨_, _, hu_eq, hy_eq, _⟩ := hspec
  rw [hrVec, hmod] at hu_eq
  rw [hrVec, hu_eq, sub_add_cancel] at hy_eq
  rw [hgy_eq]
  refine ⟨?_, congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) hy_eq⟩
  have hi := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) hu_eq
  simpa only [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul] using hi

private theorem gridPairToLists_fst_ratVec {n M : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (hM : 0 < M) (gy : GridRep B M × intLattice B) :
    (WithLp.toLp 2 fun i : Fin n =>
      ((((List.range n).map fun j => Rat.divInt ((gridPairToLists gy).1.getD j 0) (M : ℤ)).getD
        i.val 0 : ℚ) : ℝ)) = gy.1.toVec := by
  ext i
  have hi : i.val < ((List.range n).map fun j =>
      Rat.divInt ((gridPairToLists gy).1.getD j 0) (M : ℤ)).length := by
    simp [i.isLt]
  change ((((List.range n).map fun j =>
      Rat.divInt ((gridPairToLists gy).1.getD j 0) (M : ℤ)).getD i.val 0 : ℚ) : ℝ) = gy.1.toVec i
  rw [List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_range, Rat.divInt_eq_div]
  push_cast
  exact (gridPairToLists_coord_spec hB hM gy i).1

private theorem gridPairToLists_snd_coord {n M : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (hM : 0 < M) (gy : GridRep B M × intLattice B) (i : Fin n) :
    (((gridPairToLists gy).2.getD i.val 0 : ℤ) : ℝ) = (gy.2 : EuclideanSpace ℝ (Fin n)) i :=
  (gridPairToLists_coord_spec hB hM gy i).2

/-! ### 5. NO-Instance Completeness & Unconditional YES-Instance Soundness -/

private theorem sqrt_64_mul_rat (dSq : ℚ) :
    Real.sqrt ((64 * dSq : ℚ) : ℝ) = 8 * Real.sqrt (dSq : ℝ) := by
  push_cast
  rw [Real.sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Finite-parameter step toward `#1213` (not a registered asymptotic endpoint): per-instance
NO-instance completeness for the fine-grid `(1 / dSq.den) ℤⁿ` distance test `gapSVPOfBDD`.
Whenever `16 √n ≤ γ`, `GapSVP.IsNo γ (intLattice B) √dSq`, and `A` solves every valid length-`n`
`BDD` instance on `(intLattice B, 8 √n √dSq)` (mapping `GapSVP_γ` to `BDD_{γ / (16 √n)}`) with
probability at least `1 - δ_BDD`, `gapSVPOfBDD A k ⟨κ, RowTable.ofMatrix B, dSq⟩` outputs `false`
(`NO`) with probability at least `1 - k * (δ_BDD + (1 / 4) ^ n + 1 / (64 * (k + 1)))`. At `k = 4`,
this bound is negative for `n = 1` and non-trivial for `n ≥ 2` (exceeding `2 / 3` for
`n ≥ 4, δ_BDD ≤ 1 / 16`). -/
theorem gapSVPOfBDD_no_prob_ge
    (A : BDDInput → ProbComp (List ℤ)) {n : ℕ} (k κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq) {γ δ_BDD : ℝ}
    (hγ : 16 * Real.sqrt n ≤ γ)
    (hno : GapSVP.IsNo γ (intLattice B) (Real.sqrt (dSq : ℝ)))
    (hA_succ : ∀ target : List ℚ, target.length = n →
      let tVec : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)
      let d' : ℝ := 8 * Real.sqrt n * Real.sqrt (dSq : ℝ)
      BDD.IsValidInstance (intLattice B) d' tVec →
      1 - δ_BDD ≤
        ((ProbComp.eval (A ⟨κ, RowTable.ofMatrix B, target, 64 * (n : ℚ) * dSq⟩)).toOuterMeasure
          {x : List ℤ | BDD.IsSolution (intLattice B) d' tVec
            (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}).toReal) :
    1 - (k : ℝ) * (δ_BDD + (1 / 4 : ℝ) ^ n + 1 / (64 * ((k : ℝ) + 1))) ≤
      (ProbComp.eval (gapSVPOfBDD A k ⟨κ, RowTable.ofMatrix B, dSq⟩) false).toReal := by
  set d : ℝ := Real.sqrt (dSq : ℝ)
  set s : ℝ := Real.sqrt ((64 * dSq : ℚ) : ℝ)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by exact_mod_cast hdSq)
  have hs_eq : s = 8 * d := sqrt_64_mul_rat dSq
  have hs_pos : 0 < s := by linarith
  set d' : ℝ := 8 * Real.sqrt n * d
  have hd'_eq : d' = s * Real.sqrt n := by
    rw [hs_eq]
    ring
  have h2d'_lt : 2 * d' < ZLattice.minimum (intLattice B) := by
    have hmul : 2 * d' ≤ γ * d := by
      dsimp only [d']
      have := mul_le_mul_of_nonneg_right hγ hd_pos.le
      linarith
    exact hmul.trans_lt hno
  set M := dSq.den
  have hM : 0 < M := dSq.den_pos
  set μ₀ := ZLattice.discreteGaussian (gridLattice n M) s hs_pos 0
  let idealCont : gridLattice n M → PMF Bool := fun r =>
    trialCont A κ n M (RowTable.ofMatrix B) dSq (gridPairToLists (gridSplitOf B hB hM r))
  -- Step 1: For short `r` (`‖r‖ ≤ d'`), the ideal trial votes `true` (`YES`) with prob `≤ δ_BDD`.
  have hshort_true : ∀ r : gridLattice n M, ‖(r : EuclideanSpace ℝ (Fin n))‖ ≤ d' →
      idealCont r true ≤ ENNReal.ofReal δ_BDD := by
    intro r hr
    set gy := gridSplitOf B hB hM r
    set target := (List.range n).map fun i => Rat.divInt ((gridPairToLists gy).1.getD i 0) (M : ℤ)
    have ht_eq : (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)) = gy.1.toVec :=
      gridPairToLists_fst_ratVec hB hM gy
    have hy_sol : BDD.IsSolution (intLattice B) d' gy.1.toVec gy.2.val := by
      refine ⟨gy.2.property, ?_⟩
      have hdiff : gy.1.toVec - gy.2.val = -(r : EuclideanSpace ℝ (Fin n)) := by
        change gy.1.toVec - (r.val + gy.1.toVec) = -r.val
        abel
      rw [hdiff, norm_neg]
      exact hr
    have hval : BDD.IsValidInstance (intLattice B) d'
        (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)) := by
      rw [ht_eq]
      exact ⟨gy.2.val, hy_sol.mem, hy_sol.dist_le⟩
    have hsucc := hA_succ target (by simp [target]) hval
    set ν := ProbComp.eval (A ⟨κ, RowTable.ofMatrix B, target, 64 * (n : ℚ) * dSq⟩)
    set Sol : Set (List ℤ) := {x : List ℤ | BDD.IsSolution (intLattice B) d'
      (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ))
      (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}
    set Match : Set (List ℤ) := {x : List ℤ |
      ((List.range n).all fun i => decide (x.getD i 0 = (gridPairToLists gy).2.getD i 0)) = true}
    have hsub : Sol ⊆ Match := by
      intro x hx
      dsimp only [Sol, Set.mem_ofPred_eq] at hx
      rw [ht_eq] at hx
      have hxeq : (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ)) = gy.2.val :=
        BDD.unique_of_lt_half_minimum h2d'_lt hx hy_sol
      simp only [Match, Set.mem_ofPred_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro i hi
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨i, hi⟩) hxeq
      rw [← gridPairToLists_snd_coord hB hM gy ⟨i, hi⟩] at hcoord
      exact Int.cast_injective hcoord
    have hmatch_ge : 1 - δ_BDD ≤ (ν.toOuterMeasure Match).toReal :=
      hsucc.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono ν hsub)
    have hcompl_le : (ν.toOuterMeasure Matchᶜ).toReal ≤ δ_BDD := by
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl ν Match
      linarith
    have hpre : (fun x : List ℤ =>
        !((List.range n).all fun i => decide (x.getD i 0 = (gridPairToLists gy).2.getD i 0))) ⁻¹'
        {true} = Matchᶜ := by
      ext x
      simp [Match]
    have htrue_eq : idealCont r true = ν.toOuterMeasure Matchᶜ := by
      dsimp only [idealCont, trialCont, gy, target, ν]
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hpre]
    rw [htrue_eq, ← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top ν Matchᶜ)]
    exact ENNReal.ofReal_le_ofReal hcompl_le
  -- Step 2: Bound the ideal trial error probability `(μ₀.bind idealCont) true`.
  have htail : μ₀.toOuterMeasure {r : gridLattice n M | d' < ‖(r : EuclideanSpace ℝ (Fin n))‖} ≤
      ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
    have : IsZLattice ℝ (gridLattice n M) := isZLattice_gridLattice hM
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have hlt := ZLattice.discreteGaussian_zero_norm_gt_sqrt_lt (gridLattice n M) s hs_pos
    rw [hfin, ← hd'_eq] at hlt
    exact hlt.le
  have hideal_true : ((μ₀.bind idealCont) true).toReal ≤ δ_BDD + (1 / 4 : ℝ) ^ n := by
    have hδ0 : 0 ≤ δ_BDD := by
      have hz : (WithLp.toLp 2 fun i : Fin n =>
          ((List.replicate n (0 : ℚ)).getD i.val 0 : ℝ)) = 0 := by
        ext i
        simp [List.getD_eq_getElem?_getD]
      have h0 : BDD.IsValidInstance (intLattice B) d'
          (WithLp.toLp 2 fun i : Fin n => ((List.replicate n (0 : ℚ)).getD i.val 0 : ℝ)) := by
        refine ⟨0, (intLattice B).zero_mem, ?_⟩
        rw [hz, sub_zero, norm_zero]
        positivity
      have h1 := hA_succ (List.replicate n (0 : ℚ)) List.length_replicate h0
      have h2 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one
        (ProbComp.eval (A ⟨κ, RowTable.ofMatrix B, List.replicate n (0 : ℚ), 64 * (n : ℚ) * dSq⟩))
        {x : List ℤ | BDD.IsSolution (intLattice B) d'
          (WithLp.toLp 2 fun i : Fin n => ((List.replicate n (0 : ℚ)).getD i.val 0 : ℝ))
          (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}
      linarith
    have hbind_le : (μ₀.bind idealCont) true ≤
        ENNReal.ofReal δ_BDD + ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
      rw [PMF.bind_apply]
      calc
        ∑' r : gridLattice n M, μ₀ r * idealCont r true ≤
            ∑' r : gridLattice n M,
              (μ₀ r * ENNReal.ofReal δ_BDD +
                ({r : gridLattice n M |
                  d' < ‖(r : EuclideanSpace ℝ (Fin n))‖}).indicator μ₀ r) := by
          refine tsum_le_tsum fun r => ?_
          by_cases hr : ‖(r : EuclideanSpace ℝ (Fin n))‖ ≤ d'
          · refine le_trans (mul_le_mul_of_nonneg_left (hshort_true r hr) zero_le) ?_
            exact le_self_add
          · have hgt : d' < ‖(r : EuclideanSpace ℝ (Fin n))‖ := lt_of_not_ge hr
            rw [Set.indicator_of_mem hgt]
            exact le_trans (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)) le_add_self
        _ = (∑' r : gridLattice n M, μ₀ r * ENNReal.ofReal δ_BDD) +
              μ₀.toOuterMeasure {r : gridLattice n M | d' < ‖(r : EuclideanSpace ℝ (Fin n))‖} := by
          rw [tsum_add, PMF.toOuterMeasure_apply]
        _ ≤ ENNReal.ofReal δ_BDD + ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
          rw [ENNReal.tsum_mul_right, μ₀.tsum_coe, one_mul]
          exact add_le_add le_rfl htail
    rw [← ENNReal.ofReal_add hδ0 (by positivity)] at hbind_le
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbind_le
  -- Step 3: Transfer through `CloseTo` from ideal to real trial, then amplify over `k`.
  have hclose := closeTo_eval_gapSVPOfBDDTrial_ideal A k κ B hB hdSq
  have hdiff := hclose.abs_toReal_sub_le (gapSVPGridErr_nonneg n k) {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hdiff
  have hreal_true :
      (ProbComp.eval (gapSVPOfBDDTrial A k ⟨κ, RowTable.ofMatrix B, dSq⟩) true).toReal ≤
      δ_BDD + (1 / 4 : ℝ) ^ n + 1 / (64 * ((k : ℝ) + 1)) := by
    linarith [(abs_le.mp hdiff).2, hideal_true, gapSVPGridErr_le n k]
  set p : ℝ := δ_BDD + (1 / 4 : ℝ) ^ n + 1 / (64 * ((k : ℝ) + 1))
  have hreal_false : 1 - p ≤
      (ProbComp.eval (gapSVPOfBDDTrial A k ⟨κ, RowTable.ofMatrix B, dSq⟩) false).toReal := by
    have hsum := Cslib.Probability.PMF.toReal_true_add_toReal_false
      (ProbComp.eval (gapSVPOfBDDTrial A k ⟨κ, RowTable.ofMatrix B, dSq⟩))
    linarith
  have hpow_eq : (ProbComp.eval (gapSVPOfBDD A k ⟨κ, RowTable.ofMatrix B, dSq⟩) false).toReal =
      (ProbComp.eval (gapSVPOfBDDTrial A k ⟨κ, RowTable.ofMatrix B, dSq⟩) false).toReal ^ k := by
    rw [eval_gapSVPOfBDD_false, ENNReal.toReal_pow]
  rw [hpow_eq]
  rcases le_or_gt p 1 with hp1 | hp1
  · have hbern : 1 - (k : ℝ) * p ≤ (1 - p) ^ k := by
      simpa only [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p) k
    exact hbern.trans (pow_le_pow_left₀ (by linarith) hreal_false k)
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      have hneg : 1 - (k : ℝ) * p ≤ 0 := by nlinarith
      exact hneg.trans (pow_nonneg ENNReal.toReal_nonneg k)

private theorem shift_bound_le_quarter {s d vnorm : ℝ} (hs : s = 8 * d) (hd : 0 < d)
    (hv : vnorm ≤ d) (hv0 : 0 ≤ vnorm) :
    Real.sqrt (Real.exp (2 * Real.pi * vnorm ^ 2 / s ^ 2) - 1) / 2 ≤ 1 / 4 := by
  have hs_pos : 0 < s := by linarith
  have harg_le : 2 * Real.pi * vnorm ^ 2 / s ^ 2 ≤ 1 / 8 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hvsq : vnorm ^ 2 ≤ d ^ 2 := by nlinarith
    have hnum : 2 * Real.pi * vnorm ^ 2 ≤ 8 * d ^ 2 := by nlinarith
    rw [hs, mul_pow, div_le_iff₀ (by positivity)]
    linarith
  have hexp_le : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
    have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have hsub_le : Real.exp (2 * Real.pi * vnorm ^ 2 / s ^ 2) - 1 ≤ 1 / 4 := by
    have h2 : Real.exp (2 * Real.pi * vnorm ^ 2 / s ^ 2) ≤ Real.exp (1 / 8 : ℝ) :=
      Real.exp_le_exp.mpr harg_le
    linarith
  have hsqrt : Real.sqrt (Real.exp (2 * Real.pi * vnorm ^ 2 / s ^ 2) - 1) ≤ 1 / 2 := by
    calc
      Real.sqrt (Real.exp (2 * Real.pi * vnorm ^ 2 / s ^ 2) - 1) ≤ Real.sqrt (1 / 4) :=
        Real.sqrt_le_sqrt hsub_le
      _ = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Finite-parameter step toward `#1213` (not a registered asymptotic endpoint): unconditional
per-instance YES-instance soundness for the fine-grid `(1 / dSq.den) ℤⁿ` distance test
`gapSVPOfBDD`. For *any* `BDD` algorithm `A : BDDInput → ProbComp (List ℤ)` (with no correctness
or efficiency hypothesis), whenever `1 ≤ n`, `B.det ≠ 0`, `0 < dSq`, and
`GapSVP.IsYes (intLattice B) √dSq`, `gapSVPOfBDD A k ⟨κ, RowTable.ofMatrix B, dSq⟩` outputs `true`
(`YES`) with probability at least `1 - (2 / 3) ^ k` (at least `65 / 81 ≥ 3 / 4` when `k = 4`). -/
theorem gapSVPOfBDD_yes_prob_ge
    (A : BDDInput → ProbComp (List ℤ)) {n : ℕ} (hn : 1 ≤ n) (k κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq)
    (hyes : GapSVP.IsYes (intLattice B) (Real.sqrt (dSq : ℝ))) :
    1 - (2 / 3 : ℝ) ^ k ≤
      (ProbComp.eval (gapSVPOfBDD A k ⟨κ, RowTable.ofMatrix B, dSq⟩) true).toReal := by
  -- Step 1: Extract a short nonzero lattice vector `v ∈ intLattice B` with `‖v‖ ≤ d`.
  have hL_ne : intLattice B ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).mpr ⟨intCol B ⟨0, hn⟩, Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩, ?_⟩
    intro h0
    have hcol0 : ∀ i : Fin n, B i ⟨0, hn⟩ = 0 := fun i => by
      have hi := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) h0
      exact Int.cast_eq_zero.mp hi
    exact hB (Matrix.det_eq_zero_of_column_eq_zero ⟨0, hn⟩ hcol0)
  obtain ⟨v, hv_mem, hv_ne, hv_norm⟩ := (ZLattice.minimum_le_iff hL_ne).mp hyes
  set d : ℝ := Real.sqrt (dSq : ℝ)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by exact_mod_cast hdSq)
  set s : ℝ := Real.sqrt ((64 * dSq : ℚ) : ℝ)
  have hs_eq : s = 8 * d := sqrt_64_mul_rat dSq
  have hs_pos : 0 < s := by linarith
  set M := dSq.den
  have hM : 0 < M := dSq.den_pos
  let vL : gridLattice n M := ⟨v, intLattice_le_gridLattice hM B hv_mem⟩
  set μ₀ := ZLattice.discreteGaussian (gridLattice n M) s hs_pos 0
  set μᵥ := ZLattice.discreteGaussian (gridLattice n M) s hs_pos v
  let idealCont : gridLattice n M → PMF Bool := fun r =>
    trialCont A κ n M (RowTable.ofMatrix B) dSq (gridPairToLists (gridSplitOf B hB hM r))
  -- Step 2: `r` and `r + v` share the same coset representative `c` and hence the same `BDD`
  -- query, while their target lattice points `y` and `y + v` are distinct, so their NO events are
  -- disjoint.
  have hpair_le_one : ∀ r : gridLattice n M, idealCont r false + idealCont (r + vL) false ≤ 1 := by
    intro r
    set gy₁ := gridSplitOf B hB hM r
    set gy₂ := gridSplitOf B hB hM (r + vL)
    have hc_eq : gy₂.1 = gy₁.1 := by
      refine GridRep.ext_toVec hM ?_
      rw [gridSplitOf_fst_toVec, gridSplitOf_fst_toVec]
      change modParallelepiped B (-(r.val + v)) = modParallelepiped B (-r.val)
      rw [neg_add]
      exact modParallelepiped_add_mem hB (Submodule.neg_mem _ hv_mem)
    have hy_ne : (gy₂.2 : EuclideanSpace ℝ (Fin n)) ≠ (gy₁.2 : EuclideanSpace ℝ (Fin n)) := by
      intro heq
      have hsum : (gy₂.2 : EuclideanSpace ℝ (Fin n)) = (gy₁.2 : EuclideanSpace ℝ (Fin n)) + v := by
        change (r.val + v) + gy₂.1.toVec = (r.val + gy₁.1.toVec) + v
        rw [hc_eq]
        abel
      have hv0 : v = 0 := by
        have h0 :
            (gy₁.2 : EuclideanSpace ℝ (Fin n)) + 0 = (gy₁.2 : EuclideanSpace ℝ (Fin n)) + v := by
          rw [add_zero]
          exact heq.symm.trans hsum
        exact (add_left_cancel h0).symm
      exact hv_ne hv0
    have hidx_ne : ∃ i : Fin n, (gridPairToLists gy₁).2.getD i.val 0 ≠
        (gridPairToLists gy₂).2.getD i.val 0 := by
      by_contra hall
      push Not at hall
      apply hy_ne
      ext i
      rw [← gridPairToLists_snd_coord hB hM gy₂ i, ← gridPairToLists_snd_coord hB hM gy₁ i, hall i]
    set target := (List.range n).map fun i => Rat.divInt ((gridPairToLists gy₁).1.getD i 0) (M : ℤ)
    have htarget_eq : (List.range n).map (fun i =>
        Rat.divInt ((gridPairToLists gy₂).1.getD i 0) (M : ℤ)) = target := by
      refine List.map_congr_left fun i hi => ?_
      have hi' : i < n := List.mem_range.mp hi
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hc1 := (gridPairToLists_coord_spec hB hM gy₁ ⟨i, hi'⟩).1
      have hc2 := (gridPairToLists_coord_spec hB hM gy₂ ⟨i, hi'⟩).1
      rw [hc_eq] at hc2
      have heqR : ((gridPairToLists gy₂).1.getD i 0 : ℝ) = ((gridPairToLists gy₁).1.getD i 0 : ℝ) :=
        div_left_inj₀ hM0 |>.mp (hc2.trans hc1.symm)
      rw [Int.cast_injective heqR]
    set ν := ProbComp.eval (A ⟨κ, RowTable.ofMatrix B, target, 64 * (n : ℚ) * dSq⟩)
    set E₁ : Set (List ℤ) := {x : List ℤ |
      ((List.range n).all fun i => decide (x.getD i 0 = (gridPairToLists gy₁).2.getD i 0)) = true}
    set E₂ : Set (List ℤ) := {x : List ℤ |
      ((List.range n).all fun i => decide (x.getD i 0 = (gridPairToLists gy₂).2.getD i 0)) = true}
    have hdisj : Disjoint E₁ E₂ := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨i, hi_ne⟩ := hidx_ne
      simp only [E₁, E₂, Set.mem_ofPred_eq, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at hx₁ hx₂
      exact hi_ne ((hx₁ i.val i.isLt).symm.trans (hx₂ i.val i.isLt))
    have hpre (y : List ℤ) : (fun x : List ℤ =>
        !((List.range n).all fun i => decide (x.getD i 0 = y.getD i 0))) ⁻¹' {false} =
        {x : List ℤ | ((List.range n).all fun i => decide (x.getD i 0 = y.getD i 0)) = true} := by
      ext x
      simp
    have h1 : idealCont r false = ν.toOuterMeasure E₁ := by
      dsimp only [idealCont, trialCont, gy₁, target, ν]
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hpre]
    have h2 : idealCont (r + vL) false = ν.toOuterMeasure E₂ := by
      dsimp only [idealCont, trialCont, gy₂, ν]
      rw [htarget_eq, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hpre]
    rw [h1, h2]
    calc
      ν.toOuterMeasure E₁ + ν.toOuterMeasure E₂ =
          ∑' x : List ℤ, (E₁.indicator ν x + E₂.indicator ν x) := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_add]
      _ ≤ ∑' x : List ℤ, ν x := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx₁ : x ∈ E₁
        · have hx₂ : x ∉ E₂ := Set.disjoint_left.mp hdisj hx₁
          simp [hx₁, hx₂]
        · by_cases hx₂ : x ∈ E₂
          · simp [hx₁, hx₂]
          · simp [hx₁, hx₂]
      _ = 1 := ν.tsum_coe
  -- Step 3: Average over `μ₀` via `map_add_discreteGaussian`, then apply the shift bound.
  have hsum_le_one :
      ((μ₀.bind idealCont) false).toReal + ((μᵥ.bind idealCont) false).toReal ≤ 1 := by
    have hmap_v : μᵥ = μ₀.map (fun r => r + vL) := by
      simpa only [μ₀, μᵥ, zero_add] using
        (ZLattice.map_add_discreteGaussian (gridLattice n M) s hs_pos 0 vL).symm
    have hbind_sum : (μ₀.bind idealCont) false + (μᵥ.bind idealCont) false ≤ 1 := by
      rw [hmap_v, PMF.bind_map, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
      calc
        ∑' r : gridLattice n M, (μ₀ r * idealCont r false + μ₀ r * idealCont (r + vL) false) =
            ∑' r : gridLattice n M, μ₀ r * (idealCont r false + idealCont (r + vL) false) :=
          tsum_congr fun r => (mul_add _ _ _).symm
        _ ≤ ∑' r : gridLattice n M, μ₀ r * 1 :=
          tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (hpair_le_one r) zero_le
        _ = 1 := by simp [μ₀.tsum_coe]
    have hne1 := PMF.apply_ne_top (μ₀.bind idealCont) false
    have hne2 := PMF.apply_ne_top (μᵥ.bind idealCont) false
    rw [← ENNReal.toReal_add hne1 hne2]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa only [ENNReal.ofReal_one] using hbind_sum)
  have hshift := (closeTo_discreteGaussian_shift (gridLattice n M) s hs_pos vL).mono
    (ENNReal.ofReal_le_ofReal (shift_bound_le_quarter hs_eq hd_pos hv_norm (norm_nonneg v)))
  have hshift_diff := (hshift.bind_left idealCont).abs_toReal_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    {false}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hshift_diff
  have hideal_false : ((μ₀.bind idealCont) false).toReal ≤ 5 / 8 := by
    linarith [(abs_le.mp hshift_diff).2, hsum_le_one]
  -- Step 4: Add `gapSVPGridErr n k ≤ 1 / 64 ≤ 1 / 24`, then raise to the `k`-th power.
  have hclose := closeTo_eval_gapSVPOfBDDTrial_ideal A k κ B hB hdSq
  have hgrid_diff := hclose.abs_toReal_sub_le (gapSVPGridErr_nonneg n k) {false}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hgrid_diff
  have hgrid_le : gapSVPGridErr n k ≤ 1 / 24 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 1 / (64 * ((k : ℝ) + 1)) ≤ 1 / 24 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact (gapSVPGridErr_le n k).trans h1
  have hreal_false :
      (ProbComp.eval (gapSVPOfBDDTrial A k ⟨κ, RowTable.ofMatrix B, dSq⟩) false).toReal ≤
      2 / 3 := by
    linarith [(abs_le.mp hgrid_diff).2, hideal_false, hgrid_le]
  have hpow_le : (ProbComp.eval (gapSVPOfBDD A k ⟨κ, RowTable.ofMatrix B, dSq⟩) false).toReal ≤
      (2 / 3 : ℝ) ^ k := by
    rw [eval_gapSVPOfBDD_false, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hreal_false k
  have hsum := Cslib.Probability.PMF.toReal_true_add_toReal_false
    (ProbComp.eval (gapSVPOfBDD A k ⟨κ, RowTable.ofMatrix B, dSq⟩))
  linarith

/-! ### Checked concrete `k = 4` soundness and non-triviality witnesses -/

private lemma minimum_intLattice_one :
    ZLattice.minimum (intLattice (1 : Matrix (Fin 4) (Fin 4) ℤ)) = 1 := by
  set L := intLattice (1 : Matrix (Fin 4) (Fin 4) ℤ)
  have hcol0_mem : intCol (1 : Matrix (Fin 4) (Fin 4) ℤ) 0 ∈ L :=
    Submodule.subset_span ⟨0, rfl⟩
  have hcol0_norm : ‖intCol (1 : Matrix (Fin 4) (Fin 4) ℤ) 0‖ = 1 := by
    have hsq : ‖intCol (1 : Matrix (Fin 4) (Fin 4) ℤ) 0‖ ^ 2 = 1 := by
      simp [intCol, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    nlinarith [norm_nonneg (intCol (1 : Matrix (Fin 4) (Fin 4) ℤ) 0)]
  have hcol0_ne : intCol (1 : Matrix (Fin 4) (Fin 4) ℤ) 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hcol0_norm
    norm_num at hcol0_norm
  have hL_ne : L ≠ ⊥ := (Submodule.ne_bot_iff L).mpr ⟨_, hcol0_mem, hcol0_ne⟩
  refine le_antisymm ?_ ((ZLattice.le_minimum_iff hL_ne).mpr fun v hv hv0 => ?_)
  · simpa only [hcol0_norm] using ZLattice.minimum_le_norm hcol0_mem hcol0_ne
  · obtain ⟨m, rfl⟩ := (mem_intLattice_iff (1 : Matrix (Fin 4) (Fin 4) ℤ) v).mp hv
    have hm_ne : ∃ i : Fin 4, m i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0
      ext i
      simp [hall i]
    obtain ⟨i, hi⟩ := hm_ne
    have hmi : (1 : ℝ) ≤ (m i : ℝ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |m i| := Int.one_le_abs hi
      have hsq : (1 : ℤ) ≤ m i ^ 2 := by nlinarith [sq_abs (m i)]
      exact_mod_cast hsq
    have hsum : (1 : ℝ) ≤ ∑ j : Fin 4, (m j : ℝ) ^ 2 :=
      hmi.trans (Finset.single_le_sum (f := fun j : Fin 4 => (m j : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have hnorm_sq : 1 ≤ ‖toVecℤ ((1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ m)‖ ^ 2 := by
      simpa only [Matrix.one_mulVec, norm_sq_toVecℤ] using hsum
    nlinarith [norm_nonneg (toVecℤ ((1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ m))]

private example (A : BDDInput → ProbComp (List ℤ)) :
    (3 / 4 : ℝ) ≤
      (ProbComp.eval
        (gapSVPOfBDD A 4 ⟨0, RowTable.ofMatrix (1 : Matrix (Fin 4) (Fin 4) ℤ), 1⟩)
        true).toReal := by
  have hyes : GapSVP.IsYes (intLattice (1 : Matrix (Fin 4) (Fin 4) ℤ))
      (Real.sqrt ((1 : ℚ) : ℝ)) := by
    unfold GapSVP.IsYes
    rw [minimum_intLattice_one]
    norm_num
  have h := gapSVPOfBDD_yes_prob_ge A (by omega) 4 0 (1 : Matrix (Fin 4) (Fin 4) ℤ)
    (by simp) (by norm_num : (0 : ℚ) < 1) hyes
  linarith [show (3 / 4 : ℝ) ≤ 1 - (2 / 3 : ℝ) ^ (4 : ℕ) by norm_num]

private example :
    (2 / 3 : ℝ) <
      (ProbComp.eval
        (gapSVPOfBDD (fun inp => pure (inp.target.map round)) 4
          ⟨0, RowTable.ofMatrix (1 : Matrix (Fin 4) (Fin 4) ℤ), 1 / 1600⟩)
        false).toReal := by
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_d : Real.sqrt ((1 / 1600 : ℚ) : ℝ) = 1 / 40 := by
    rw [show ((1 / 1600 : ℚ) : ℝ) = (1 / 40 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hno : GapSVP.IsNo 32 (intLattice (1 : Matrix (Fin 4) (Fin 4) ℤ))
      (Real.sqrt ((1 / 1600 : ℚ) : ℝ)) := by
    unfold GapSVP.IsNo
    rw [minimum_intLattice_one, hsqrt_d]
    norm_num
  have h := gapSVPOfBDD_no_prob_ge (fun inp => pure (inp.target.map round)) 4 0
    (1 : Matrix (Fin 4) (Fin 4) ℤ) (by simp) (by norm_num : (0 : ℚ) < 1 / 1600)
    (δ_BDD := 1 / 16) (by linarith [hsqrt4]) hno ?_
  · linarith [show (2 / 3 : ℝ) <
      1 - (4 : ℝ) * ((1 / 16 : ℝ) + (1 / 4 : ℝ) ^ (4 : ℕ) + 1 / (64 * ((4 : ℝ) + 1))) by norm_num]
  · intro target hlen tVec d' ⟨x, hx_mem, hdist⟩
    obtain ⟨m, rfl⟩ := (mem_intLattice_iff (1 : Matrix (Fin 4) (Fin 4) ℤ) x).mp hx_mem
    have hround_eq : (WithLp.toLp 2 fun i : Fin 4 => ((target.map round).getD i.val 0 : ℝ)) =
        toVecℤ ((1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ m) := by
      ext i
      have hi : i.val < target.length := by omega
      have hcoord : |((target[i.val] : ℚ) : ℝ) - (m i : ℝ)| ≤ d' := by
        have h1 : |tVec i - (toVecℤ ((1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ m)) i| ≤
            ‖tVec - toVecℤ ((1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ m)‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
            PiLp.norm_apply_le (tVec - toVecℤ ((1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ m)) i
        simpa only [tVec, Matrix.one_mulVec, List.getD_eq_getElem _ _ hi] using h1.trans hdist
      have hd'_val : d' = 2 / 5 := by
        dsimp only [d']
        rw [hsqrt4, hsqrt_d]
        norm_num
      have hq_lt : |target[i.val] - (m i : ℚ)| < 1 / 2 := (Rat.cast_lt (K := ℝ)).mp <| by
        push_cast
        linarith
      have hr : round target[i.val] = m i := by
        rw [round_eq, Int.floor_eq_iff]
        have hab := abs_lt.mp hq_lt
        exact ⟨by linarith, by linarith⟩
      have him : i.val < (target.map round).length := by simp [hi]
      change (((target.map round).getD i.val 0 : ℤ) : ℝ) = ((1 *ᵥ m) i : ℝ)
      rw [List.getD_eq_getElem _ _ him, List.getElem_map, hr, Matrix.one_mulVec]
    have hsol : target.map round ∈
        {x : List ℤ | BDD.IsSolution (intLattice (1 : Matrix (Fin 4) (Fin 4) ℤ)) d' tVec
          (WithLp.toLp 2 fun i : Fin 4 => (x.getD i.val 0 : ℝ))} := by
      simpa only [Set.mem_ofPred_eq, hround_eq] using
        (⟨hx_mem, hdist⟩ : BDD.IsSolution _ d' tVec _)
    rw [ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
    simp only [hsol, ↓reduceIte, ENNReal.toReal_one]
    norm_num

end Cslib.Crypto
