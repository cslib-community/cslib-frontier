/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.GaussianStatePrep
public import CslibFrontier.Crypto.Computational.Lattice.QuantumGaussianSampling.Truncation
public import CslibFrontier.Crypto.Computational.Lattice.ScaledDualLattice
public import CslibFrontier.Crypto.Computational.SIS.MR07Reduction.Shorten
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring

/-!
# Two-stage rational width schedule and parameter selectors for Regev's quantum DGS step

Exact two-stage rational squared-width schedule and deterministic polynomial-time
(`ComputableInPolyTime`) parameter selectors for Regev's iterative quantum discrete Gaussian
sampling (`DGS`) reduction on full-rank integer lattices `intLattice B` (after [Regev2009], using
the smoothing parameter of [MicciancioRegev2007]). This is a finite-parameter intermediate step
toward the `ROADMAP.md` worst-case to average-case LWE landmark (`#1213`), not a registered cited
endpoint in `CslibFrontierResults/`.

## Scope and parameter conventions

* **Two-stage rational schedule (`RegevScheduleInput`):** For `n = basisB.numRows`, modulus `q`,
  squared noise `alphaSq` (`α = √alphaSq`), squared target width `targetWidthSq`, and binary
  `precBits`, `initWidthSq` is
  `2 * q² * (precBits + Nat.clog 2 (n + 1) + 5) * max 1 (intTableMaxColSqNorm basisB)` (matching
  `SampleDInput.ofPrecision` and the `√2 * q`-scaled Gram–Schmidt threshold), `preFinalWidthSq` is
  `targetWidthSq * (alphaSq * q²) / (2 * n)`, and `stepCount` is
  `S = Nat.clog 2 ⌈initWidthSq / preFinalWidthSq⌉₊` (unary, no LLL needed). Then `widthSq k` is
  `preFinalWidthSq * 2 ^ (S - k)` for `k ≤ S` and `targetWidthSq` for `k > S`, so `widthSq 0` lies
  in `[max initWidthSq preFinalWidthSq, 2 * max initWidthSq preFinalWidthSq)`, halves exactly at
  each `k < S` to `preFinalWidthSq`, and jumps to `targetWidthSq` at `k = S`. When `2 * √n ≤ α * q`
  and `2 * √n / α * η_ε(intLattice B) ≤ √targetWidthSq`, every `k ≤ S` satisfies
  `√2 * q * η_ε(intLattice B) ≤ √(widthSq k)`, every step `k → k + 1` has ratio
  `r' / r ≥ √2 * √n / (α * q)` (giving `d₀ / s₀ ≥ √2 * √n` and `z`-ball tail `≤ exp (-8 * n)`), and
  for `0 < ε ≤ 1 / 2` the `q²` factor cancels against `η_ε(intLattice B) > 1 / 2` to yield
  `S ≤ Nat.clog 2 (precBits + 1) + 4 * (IntTable.enc basisB).length + 5`, plus
  `2 * d₀ < ZLattice.minimum (intLattice (scaledDualBasis B))` when `alphaSq ≤ 1 / 4`.
* **Single-step selector (`regevStepParams`):** Using only exact integer/rational arithmetic and
  Frobenius-norm bounds (`intTableMaxColSqNorm`, `detIntTable`, `scaledDualIntTable`, `Nat.ceil`,
  `Nat.sqrt`, `Nat.clog 2`), computes binary `windowWidth` (`T`), `uRadius` (`Ru`), `dualRadius`
  (`R`), `delta` (`δ`), `gridScale` (`M`), unary `bitWidth` (`t`, `Q = 2 ^ t`) and
  `invEps = 4 * E` (`E = max 1 invStepEps`), and `GaussianStatePrepInstance` records `prepU`
  (`sSq = T² / 2`) and `prepZ` (`sSq = M² * (det B)² / (4 * nextWidthSq)`) sharing `depth = t` and
  unary `tail`, `prec`, `quadPoints`.
* **Adaptive `δ ≤ 1 / 4`:** A constant `δ = 1 / 4` cannot keep the Lipschitz term
  `2 * π * s₀² * (2 * R * η + η²)` (`η = ‖(matR B₀)⁻¹‖ * δ`) of `qftDualSamplingExpBound` below `1`
  (on `B = !![1]`, `s₀ = 1 / √2`, `R ≥ 1`, it is at least `9 * π / 16 > 1`). Instead
  `regevStepParams` picks `δ = 1 / invDelta` with binary `invDelta ≥ 4`, ensuring
  `0 < δ ≤ 1 / 4 < 1 / 2` and Lipschitz error `≤ 1 / (8 * E)`. Because `T` and `prepU.sSq` are
  binary and `gaussianStatePrepError_le` is width-independent, `t`, `tail`, `prec`, `quadPoints`,
  and `invEps` stay polynomially bounded in the encoded input length.
* **Error budget and open work:** Gate compilation (`1 / invEps`), `2n`-coordinate state
  preparation, the non-`z`-ball part of `2 * qftTruncationExpBound`, and `qftDualSamplingExpBound`
  are each at most `1 / (4 * E)`; under `√2 * √n ≤ d₀ / s₀` the combined bound is
  `1 / E + 8 * exp (-4 * n)`. Circuit assembly, multi-coordinate state preparation, partial-failure
  `BDD` averaging, iterative pool reuse, and asymptotic `GapSVP`/`SIVP` reductions remain separate
  parts of `#1213`.

## Implementation notes

`regevStepParams` is unexposed so its internal Frobenius-bound and ceiling helpers stay `private`;
downstream `module` clients use its public specification theorems. `RegevScheduleInput.precBits`
uses binary `encNat` (callers holding unary `precBits` convert via `unary_to_binary`).

## Main definitions

* `Cslib.Crypto.RegevScheduleInput`, `Cslib.Crypto.RegevScheduleInput.enc`,
  `Cslib.Crypto.RegevStepInput`, `Cslib.Crypto.RegevStepInput.enc`,
  `Cslib.Crypto.RegevStepParams`, `Cslib.Crypto.RegevStepParams.enc`
* `Cslib.Crypto.RegevScheduleInput.initWidthSq`,
  `Cslib.Crypto.RegevScheduleInput.preFinalWidthSq`,
  `Cslib.Crypto.RegevScheduleInput.stepCount`,
  `Cslib.Crypto.RegevScheduleInput.widthSq`,
  `Cslib.Crypto.RegevScheduleInput.stepInput`
* `Cslib.Crypto.regevStepParams`

## Main results

* `Cslib.Crypto.two_pow_mul_exp_zTail_le`, `Cslib.Crypto.two_mul_scaledDualRadius_lt_minimum`
* `Cslib.Crypto.RegevScheduleInput.widthSq_zero_bounds`,
  `Cslib.Crypto.RegevScheduleInput.widthSq_succ_of_lt`,
  `Cslib.Crypto.RegevScheduleInput.widthSq_succ_le_half`,
  `Cslib.Crypto.RegevScheduleInput.gramSchmidt_le_sqrt_initWidthSq`,
  `Cslib.Crypto.RegevScheduleInput.sampleD_width_le_sqrt_widthSq_zero`,
  `Cslib.Crypto.RegevScheduleInput.smoothing_le_sqrt_widthSq`,
  `Cslib.Crypto.RegevScheduleInput.step_ratio_ge`,
  `Cslib.Crypto.RegevScheduleInput.step_radius_div_width_ge`,
  `Cslib.Crypto.RegevScheduleInput.two_mul_bddRadius_lt_minimum`,
  `Cslib.Crypto.RegevScheduleInput.stepCount_le_of_smoothing`
* `Cslib.Crypto.regevStepParams_prepZ_sSq_ofMatrix`,
  `Cslib.Crypto.regevStepParams_gridScale_spec`, `Cslib.Crypto.regevStepParams_noWrap`,
  `Cslib.Crypto.regevStepParams_prepError_le`,
  `Cslib.Crypto.regevStepParams_qftTruncationExpBound_le`,
  `Cslib.Crypto.regevStepParams_qftDualSamplingExpBound_le`,
  `Cslib.Crypto.regevStepParams_totalError_le`
* `Cslib.Crypto.RegevScheduleInput.computableInPolyTime_stepCount`,
  `Cslib.Crypto.RegevScheduleInput.computableInPolyTime_widthSq`,
  `Cslib.Crypto.RegevScheduleInput.computableInPolyTime_stepInput`,
  `Cslib.Crypto.RegevScheduleInput.exists_poly_stepCount`,
  `Cslib.Crypto.computableInPolyTime_regevStepParams`,
  `Cslib.Crypto.exists_poly_regevStepParams_bounds`

## References

Cited as background (internal section and lemma locators were not inspected and are omitted):

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
-/

public section

namespace Cslib.Crypto

open Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Quantum
open InnerProductSpace Module ZLattice
open LinearMap.BilinForm (dualSubmodule)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators Matrix.Norms.L2Operator Real RealInnerProductSpace _root_.Matrix IntTable

/-! ### 1. Structured inputs, outputs, and framing encodings -/

/-- Input record for the two-stage rational `DGS` width schedule. -/
structure RegevScheduleInput where
  /-- Row-major integer basis matrix `B` whose columns generate `intLattice B`. -/
  basisB : IntTable
  /-- LWE modulus `q` (binary). -/
  modulus : ℕ
  /-- Rational squared upper LWE noise width `α²` (binary). -/
  alphaSq : ℚ
  /-- Rational squared target primal `DGS` width `r_target²` (binary). -/
  targetWidthSq : ℚ
  /-- Initial `SampleD` precision parameter `precBits` (binary). -/
  precBits : ℕ
  deriving DecidableEq, Repr

namespace RegevScheduleInput
/-- Framing encoding of `RegevScheduleInput` (`IntTable.enc`, binary `ℕ` and `ℚ` fields). -/
enc_structure enc : RegevScheduleInput where
  basisB : IntTable.enc, modulus : encNat, alphaSq : encRat, targetWidthSq : encRat,
  precBits : encNat
end RegevScheduleInput

/-- Input record for selecting parameters of one primal quantum `DGS` step on `intLattice B`. -/
structure RegevStepInput where
  /-- Row-major integer basis matrix `B` whose columns generate `intLattice B`. -/
  basisB : IntTable
  /-- Rational squared dual-lattice `BDD` radius (binary; `d₀ = |det B| * √dualDistSq`). -/
  dualDistSq : ℚ
  /-- Rational squared output primal `DGS` width `r'²` (binary). -/
  nextWidthSq : ℚ
  /-- Unary inverse per-step controllable-error budget (clamped to `max 1 invStepEps`). -/
  invStepEps : ℕ
  deriving DecidableEq, Repr

namespace RegevStepInput
/-- Framing encoding of `RegevStepInput` (binary `dualDistSq`, `nextWidthSq`; unary
`invStepEps`). -/
enc_structure enc : RegevStepInput where
  basisB : IntTable.enc, dualDistSq : encRat, nextWidthSq : encRat, invStepEps : encUnary
end RegevStepInput

/-- Selected parameters for one primal quantum `DGS` step on `intLattice B` via
`scaledDualBasis B`. -/
structure RegevStepParams where
  /-- Gaussian window width `T` on the lattice-coordinate register `u` (binary). -/
  windowWidth : ℕ
  /-- Truncation radius `Ru` on the `u` register (binary). -/
  uRadius : ℕ
  /-- Dual-lattice truncation radius `R` (binary). -/
  dualRadius : ℕ
  /-- Rounding-cell radius `δ ∈ (0, 1 / 4]` (binary rational). -/
  delta : ℚ
  /-- Fine-grid integer scaling factor `M` (binary). -/
  gridScale : ℕ
  /-- Per-coordinate register bit width `t`, giving modulus `Q = 2 ^ t` (unary). -/
  bitWidth : ℕ
  /-- 1-D Gaussian state-preparation parameters for each `u` coordinate (`sSq = T² / 2`). -/
  prepU : GaussianStatePrepInstance
  /-- 1-D Gaussian state-preparation parameters for each `z` coordinate
  (`sSq = M² * (det B)² / (4 * nextWidthSq)`). -/
  prepZ : GaussianStatePrepInstance
  /-- Inverse dyadic-to-native gate-compilation error budget (unary). -/
  invEps : ℕ
  deriving DecidableEq, Repr

namespace RegevStepParams
/-- Framing encoding of `RegevStepParams`: binary `windowWidth`, `uRadius`, `dualRadius`, `delta`,
`gridScale`; unary `bitWidth`, `invEps`; `encGaussianStatePrepInstance` for `prepU`, `prepZ`. -/
enc_structure enc : RegevStepParams where
  windowWidth : encNat, uRadius : encNat, dualRadius : encNat, delta : encRat, gridScale : encNat,
  bitWidth : encUnary, prepU : encGaussianStatePrepInstance, prepZ : encGaussianStatePrepInstance,
  invEps : encUnary
end RegevStepParams

open scoped RegevScheduleInput RegevStepInput RegevStepParams

/-! ### 2. Shared analytic and lattice-norm lemmas -/

/-- Exponential decay of the `z`-ball tail term in `qftTruncationExpBound`: whenever
`√2 * √n ≤ d / s`, `2 ^ n * exp (-3 * π * d² / (2 * s²)) ≤ exp (-8 * n)`. -/
theorem two_pow_mul_exp_zTail_le (n : ℕ) {d s : ℝ} (hds : √2 * √(n : ℝ) ≤ d / s) :
    (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2)) ≤ Real.exp (-8 * (n : ℝ)) := by
  have hsq : 2 * (n : ℝ) ≤ (d / s) ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg n)] using
      pow_le_pow_left₀ (by positivity) hds 2
  have harg : -3 * π * d ^ 2 / (2 * s ^ 2) ≤ -9 * (n : ℝ) := by
    have heq : -3 * π * d ^ 2 / (2 * s ^ 2) = -3 * π * (d / s) ^ 2 / 2 := by
      rw [div_pow]
      ring
    rw [heq]
    nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) n]
  refine (mul_le_mul (Real.two_pow_le_exp n) (Real.exp_le_exp.mpr harg)
    (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  exact congrArg Real.exp (by ring)

private theorem half_lt_sqrt_log_two_div_pi {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    (1 / 2 : ℝ) < √(Real.log (2 / ε) / π) := by
  have h4 : (4 : ℝ) ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlog : (1 : ℝ) < Real.log (2 / ε) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  refine (Real.lt_sqrt (by norm_num)).mpr ((lt_div_iff₀ Real.pi_pos).mpr ?_)
  linarith [Real.pi_lt_four]

private theorem nontrivial_euclideanSpace_fin {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h => by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h⟩⟩

/-- Unique-decoding clearance on `intLattice (scaledDualBasis B)` in positive dimension: whenever
`√2 * q * η_ε(intLattice B) ≤ r` and `α < √(log (2 / ε) / π)`,
`2 * (|det B| * α * q / (√2 * r)) < ZLattice.minimum (intLattice (scaledDualBasis B))`. -/
theorem two_mul_scaledDualRadius_lt_minimum {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) (q : ℕ) {α r ε : ℝ}
    (hε : 0 < ε) (hα : α < √(Real.log (2 / ε) / π))
    (hη : √2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r) :
    2 * (|(B.det : ℝ)| * α * (q : ℝ) / (√2 * r)) <
      ZLattice.minimum (intLattice (scaledDualBasis B)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin hn
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let D := dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
  have : DiscreteTopology D := discreteTopology_dualSubmodule (intLattice B)
  have : IsZLattice ℝ D := isZLattice_dualSubmodule (intLattice B)
  have hminD : 0 < ZLattice.minimum D := minimum_pos (ne_bot D)
  have hdet : 0 < |(B.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB)
  rw [minimum_intLattice_scaledDualBasis hB]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using mul_pos hdet hminD
  have hηpos : 0 < smoothingParameter (intLattice B) ε := smoothingParameter_pos (intLattice B) hε
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hη
  have hα_lt : α < smoothingParameter (intLattice B) ε * ZLattice.minimum D :=
    hα.trans_le ((div_le_iff₀ hminD).mp
      (sqrt_log_div_minimum_dual_le_smoothingParameter (intLattice B) hε))
  have hlhs : 2 * (|(B.det : ℝ)| * α * (q : ℝ) / (√2 * r)) =
      |(B.det : ℝ)| * (α * (√2 * (q : ℝ)) / r) := by
    field_simp [h2.ne', hr.ne']
    rw [Real.sq_sqrt zero_le_two]
    ring
  rw [hlhs]
  refine mul_lt_mul_of_pos_left ((div_lt_iff₀ hr).mpr ?_) hdet
  have h1 := mul_lt_mul_of_pos_right hα_lt (mul_pos h2 hqR)
  have h2' := mul_le_mul_of_nonneg_left hη hminD.le
  linarith [show smoothingParameter (intLattice B) ε * ZLattice.minimum D * (√2 * (q : ℝ)) =
    ZLattice.minimum D * (√2 * (q : ℝ) * smoothingParameter (intLattice B) ε) by ring]

private theorem half_lt_smoothingParameter_intLattice {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    (1 / 2 : ℝ) < smoothingParameter (intLattice B) ε := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin hn
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let D := dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
  have : DiscreteTopology D := discreteTopology_dualSubmodule (intLattice B)
  have : IsZLattice ℝ D := isZLattice_dualSubmodule (intLattice B)
  let e0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))
  have he0_mem : e0 ∈ D := by
    refine (mem_dual_intLattice_iff hB e0).mpr ⟨fun j => B ⟨0, hn⟩ j, ?_⟩
    have hrow : (fun j : Fin n => (B ⟨0, hn⟩ j : ℝ)) = (matR B)ᵀ *ᵥ e0.ofLp := funext fun j => by
      simp [e0, Matrix.mulVec, dotProduct, matR, Pi.single_apply]
    have hinvT : (matR B)⁻¹ᵀ * (matR B)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, matR_mul_inv hB, Matrix.transpose_one]
    rw [hrow, Matrix.mulVec_mulVec, hinvT, Matrix.one_mulVec]
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0, Pi.single_apply]
  have hmin_le : ZLattice.minimum D ≤ 1 :=
    he0_norm ▸ minimum_le_norm he0_mem (norm_ne_zero_iff.mp (by linarith))
  have hsm := (div_le_iff₀ (minimum_pos (ne_bot D))).mp
    (sqrt_log_div_minimum_dual_le_smoothingParameter (intLattice B) hε0)
  nlinarith [half_lt_sqrt_log_two_div_pi hε0 hε, smoothingParameter_nonneg (intLattice B) ε]

private theorem norm_intCol_sq_le_maxColSqNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    ‖intCol A j‖ ^ 2 ≤ (intTableMaxColSqNorm (RowTable.ofMatrix A) : ℝ) := by
  have hcol : ((intTableColSqNorm (RowTable.ofMatrix A) j.val : ℕ) : ℝ) = ‖intCol A j‖ ^ 2 := by
    rw [intTableColSqNorm_cast_eq_norm_sq (RowTable.ofMatrix A) rfl j]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => ‖v‖ ^ 2) (PiLp.ext fun i =>
      congrArg (Int.cast : ℤ → ℝ) (RowTable.entry_ofMatrix_of_lt A i.isLt j.isLt))
  exact hcol ▸ Nat.cast_le.mpr (intTableColSqNorm_le_max (RowTable.ofMatrix A) j.isLt)

private theorem intTableMaxColSqNorm_le_two_pow (T : IntTable) :
    intTableMaxColSqNorm T ≤ 2 ^ (3 * (IntTable.enc T).length) := by
  refine intTableMaxColSqNorm_le T fun j _ => ?_
  rw [intTableColSqNorm_eq_sum_sq]
  have hsum : ((List.range T.numRows).map fun i => (T.entry i j).natAbs ^ 2).sum ≤
      T.numRows * 2 ^ (2 * (IntTable.enc T).length) := by
    refine (List.sum_le_length_nsmul _ (2 ^ (2 * (IntTable.enc T).length)) fun x hx => ?_).trans
      (by simp)
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have hsq := Nat.pow_le_pow_left (IntTable.natAbs_entry_lt_two_pow_enc T i j).le 2
    rwa [← pow_mul, mul_comm] at hsq
  have hnr : T.numRows ≤ 2 ^ (IntTable.enc T).length :=
    (IntTable.numRows_le_length_enc T).trans Nat.lt_two_pow_self.le
  refine hsum.trans ((Nat.mul_le_mul_right _ hnr).trans_eq ?_)
  rw [← pow_add]
  exact congrArg (2 ^ ·) (by omega)

private def intTableFrobBound (T : IntTable) : ℕ :=
  Nat.sqrt (T.numRows * intTableMaxColSqNorm T) + 1

private theorem norm_matR_le_frobBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    ‖matR A‖ ≤ (intTableFrobBound (RowTable.ofMatrix A) : ℝ) := by
  refine (Matrix.l2_opNorm_le_frobenius_norm (matR A)).trans ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_le_left (Nat.cast_nonneg _),
    Finset.sum_comm]
  have hle : ∑ j : Fin n, ∑ i : Fin n, ‖matR A i j‖ ^ (2 : ℝ) ≤
      ((n * intTableMaxColSqNorm (RowTable.ofMatrix A) : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum (g := fun _ =>
      (intTableMaxColSqNorm (RowTable.ofMatrix A) : ℝ)) fun j _ => ?_).trans_eq (by simp)
    have hj : ∑ i : Fin n, ‖matR A i j‖ ^ (2 : ℝ) = ‖intCol A j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by simp [matR, intCol]
    exact hj ▸ norm_intCol_sq_le_maxColSqNorm A j
  exact hle.trans (by exact_mod_cast (Nat.lt_succ_sqrt' _).le)

private theorem norm_inv_matR_scaledDualBasis_le_frobBound {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    ‖(matR (scaledDualBasis B))⁻¹‖ ≤ (intTableFrobBound (RowTable.ofMatrix B) : ℝ) := by
  have hd : (B.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hinv : (matR (scaledDualBasis B))⁻¹ = (B.det : ℝ)⁻¹ • (matR B)ᵀ :=
    Matrix.inv_eq_right_inv <| by
      rw [matR_scaledDualBasis hB, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ hd, one_smul, ← Matrix.transpose_mul, matR_mul_inv hB, Matrix.transpose_one]
  have hT : ‖(matR B)ᵀ‖ = ‖matR B‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose (matR B)
  have hinv_le : |(B.det : ℝ)|⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs hB)
  rw [hinv, norm_smul, Real.norm_eq_abs, abs_inv, hT]
  exact ((mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)).trans_eq (one_mul _)).trans
    (norm_matR_le_frobBound B)

private def ratSqrtUpper (x : ℚ) : ℕ := Nat.sqrt ⌈x⌉₊ + 1

private theorem sqrt_ratCast_le_ratSqrtUpper (x : ℚ) : √(x : ℝ) ≤ (ratSqrtUpper x : ℝ) :=
  (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr
    ((show (x : ℝ) ≤ (⌈x⌉₊ : ℝ) by exact_mod_cast Nat.le_ceil x).trans
      (by exact_mod_cast (Nat.lt_succ_sqrt' ⌈x⌉₊).le))

private theorem ratCast_le_quarter {x : ℚ} (hx : x ≤ 1 / 4) : (x : ℝ) ≤ 1 / 4 := by
  simpa using (Rat.cast_le (K := ℝ)).mpr hx

private theorem exp_neg_three_pi_div_le_half_pow {a b : ℝ} (m : ℕ) (hb : 0 < b)
    (h : (m : ℝ) * b ≤ 9 * a) : Real.exp (-3 * π * a / b) ≤ (1 / 2 : ℝ) ^ m := by
  refine Real.exp_le_half_pow m ((div_le_iff₀ hb).mpr ?_)
  have ha : 0 ≤ a := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  nlinarith [Real.pi_gt_three]

private theorem two_pow_two_mul_half_pow (n κ : ℕ) {c : ℝ} (hc : c ≤ (2 : ℝ) ^ (2 * n))
    {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ (1 / 2 : ℝ) ^ (2 * n + 2 * κ + 11)) :
    c * e ≤ (1 / 2 : ℝ) ^ (2 * κ + 11) := by
  refine (mul_le_mul hc he he0 (by positivity)).trans_eq ?_
  rw [show 2 * n + 2 * κ + 11 = 2 * n + (2 * κ + 11) by omega, pow_add, ← mul_assoc, ← mul_pow]
  norm_num

private theorem two_pow_exp_sq_le (n κ : ℕ) {K x b : ℝ} (hK0 : 0 ≤ K)
    (hmK : ((2 * n + 2 * κ + 11 : ℕ) : ℝ) ≤ K ^ 2) (hb0 : 0 < b) (hb9 : b ≤ 9) (hKx : K ≤ x) :
    (2 : ℝ) ^ n * Real.exp (-3 * π * x ^ 2 / b) ≤ (1 / 2 : ℝ) ^ (2 * κ + 11) :=
  two_pow_two_mul_half_pow n κ (pow_le_pow_right₀ one_le_two (by omega)) (Real.exp_pos _).le <|
    exp_neg_three_pi_div_le_half_pow _ hb0 <| by
      nlinarith [pow_le_pow_left₀ hK0 hKx 2, Nat.cast_nonneg (α := ℝ) (2 * n + 2 * κ + 11)]

private theorem half_pow_clog_add_le {E : ℕ} (hE : 1 ≤ E) (c : ℕ) :
    (1 / 2 : ℝ) ^ (Nat.clog 2 E + c) ≤ 1 / ((2 : ℝ) ^ c * (E : ℝ)) := by
  rw [one_div_pow, pow_add, mul_comm ((2 : ℝ) ^ c)]
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) E

/-! ### 3. Exact two-stage rational width schedule -/

namespace RegevScheduleInput

/-- Initial rational squared width matching `SampleDInput.ofPrecision` and the `√2 * q`-scaled
Gram–Schmidt threshold of `classicalBDDFromLWE_succProb_ge_of_gramSchmidt`. -/
@[expose] def initWidthSq (inp : RegevScheduleInput) : ℚ :=
  ((2 * inp.modulus ^ 2 * (inp.precBits + Nat.clog 2 (inp.basisB.numRows + 1) + 5) *
    max 1 (intTableMaxColSqNorm inp.basisB) : ℕ) : ℚ)

/-- Exact rational pre-final squared width `targetWidthSq * (alphaSq * q²) / (2 * n)`. -/
@[expose] def preFinalWidthSq (inp : RegevScheduleInput) : ℚ :=
  inp.targetWidthSq * (inp.alphaSq * (inp.modulus : ℚ) ^ 2) / (2 * (inp.basisB.numRows : ℚ))

/-- Number of halving steps `S = Nat.clog 2 ⌈initWidthSq / preFinalWidthSq⌉₊` before the final jump
`preFinalWidthSq → targetWidthSq` (`S + 1` steps in total). -/
@[expose] def stepCount (inp : RegevScheduleInput) : ℕ :=
  Nat.clog 2 ⌈inp.initWidthSq / inp.preFinalWidthSq⌉₊

/-- Two-stage rational squared width: `preFinalWidthSq * 2 ^ (S - k)` for `k ≤ S`, and
`targetWidthSq` for `k > S` (in particular at `k = S + 1`). -/
@[expose] def widthSq (inp : RegevScheduleInput) (k : ℕ) : ℚ :=
  if k ≤ inp.stepCount then inp.preFinalWidthSq * ((2 ^ (inp.stepCount - k) : ℕ) : ℚ)
  else inp.targetWidthSq

/-- Single-step selector input for transition `k → k + 1`, with
`dualDistSq = alphaSq * q² / (2 * widthSq k)` and `nextWidthSq = widthSq (k + 1)`. -/
@[expose] def stepInput (inp : RegevScheduleInput) (k invStepEps : ℕ) : RegevStepInput :=
  ⟨inp.basisB, inp.alphaSq * (inp.modulus : ℚ) ^ 2 / (2 * inp.widthSq k),
    inp.widthSq (k + 1), invStepEps⟩

/-- At index `stepCount`, the schedule equals `preFinalWidthSq`. -/
@[simp] theorem widthSq_stepCount (inp : RegevScheduleInput) :
    inp.widthSq inp.stepCount = inp.preFinalWidthSq := by simp [widthSq]

/-- At index `stepCount + 1`, the schedule reaches `targetWidthSq`. -/
@[simp] theorem widthSq_stepCount_succ (inp : RegevScheduleInput) :
    inp.widthSq (inp.stepCount + 1) = inp.targetWidthSq := by simp [widthSq]

/-- Positivity of `initWidthSq` for any nonzero modulus `q`. -/
theorem initWidthSq_pos {inp : RegevScheduleInput} (hq : 0 < inp.modulus) :
    0 < inp.initWidthSq := by
  have hmax : 0 < max 1 (intTableMaxColSqNorm inp.basisB) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  exact Nat.cast_pos.mpr (by positivity)

/-- Positivity of `preFinalWidthSq` for positive dimension, modulus, noise, and target width. -/
theorem preFinalWidthSq_pos {inp : RegevScheduleInput} (hn : 0 < inp.basisB.numRows)
    (hq : 0 < inp.modulus) (hα : 0 < inp.alphaSq) (htarget : 0 < inp.targetWidthSq) :
    0 < inp.preFinalWidthSq := by
  unfold preFinalWidthSq
  positivity

/-- Positivity of `widthSq k` at every index `k` for positive schedule parameters. -/
theorem widthSq_pos {inp : RegevScheduleInput} (hn : 0 < inp.basisB.numRows)
    (hq : 0 < inp.modulus) (hα : 0 < inp.alphaSq) (htarget : 0 < inp.targetWidthSq) (k : ℕ) :
    0 < inp.widthSq k := by
  unfold widthSq
  split_ifs
  · exact mul_pos (inp.preFinalWidthSq_pos hn hq hα htarget) (Nat.cast_pos.mpr (Nat.two_pow_pos _))
  · exact htarget

/-- Every pre-final index `k ≤ stepCount` stays at or above `preFinalWidthSq`. -/
theorem preFinalWidthSq_le_widthSq {inp : RegevScheduleInput}
    (hpre : 0 ≤ inp.preFinalWidthSq) {k : ℕ} (hk : k ≤ inp.stepCount) :
    inp.preFinalWidthSq ≤ inp.widthSq k := by
  rw [widthSq, ite_eq_left hk]
  exact le_mul_of_one_le_right hpre (Nat.one_le_cast.mpr Nat.one_le_two_pow)

/-- Two-sided dyadic bracketing of `widthSq 0` around `max initWidthSq preFinalWidthSq`. -/
theorem widthSq_zero_bounds {inp : RegevScheduleInput} (hpre : 0 < inp.preFinalWidthSq) :
    max inp.initWidthSq inp.preFinalWidthSq ≤ inp.widthSq 0 ∧
      inp.widthSq 0 < 2 * max inp.initWidthSq inp.preFinalWidthSq := by
  have hw0 : inp.widthSq 0 = inp.preFinalWidthSq * ((2 ^ inp.stepCount : ℕ) : ℚ) := by
    simp [widthSq]
  have h1 : inp.initWidthSq / inp.preFinalWidthSq ≤ ((2 ^ inp.stepCount : ℕ) : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog (by decide : 1 < 2) _))
  have hinit_le : inp.initWidthSq ≤ inp.widthSq 0 := by
    rw [hw0]
    linarith [(div_le_iff₀ hpre).mp h1]
  refine ⟨max_le hinit_le (inp.preFinalWidthSq_le_widthSq hpre.le (Nat.zero_le _)), ?_⟩
  rw [hw0]
  rcases Nat.eq_zero_or_pos inp.stepCount with hS0 | hSpos
  · rw [hS0, pow_zero, Nat.cast_one, mul_one]
    linarith [le_max_right inp.initWidthSq inp.preFinalWidthSq]
  · have hlt_q : ((2 ^ (inp.stepCount - 1) : ℕ) : ℚ) < inp.initWidthSq / inp.preFinalWidthSq :=
      Nat.lt_ceil.mp ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hSpos one_pos))
    have hpow : ((2 ^ inp.stepCount : ℕ) : ℚ) = 2 * ((2 ^ (inp.stepCount - 1) : ℕ) : ℚ) := by
      exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel hSpos] :
        2 ^ inp.stepCount = 2 * 2 ^ (inp.stepCount - 1))
    rw [hpow]
    linarith [(lt_div_iff₀ hpre).mp hlt_q, le_max_left inp.initWidthSq inp.preFinalWidthSq]

/-- Exact halving on every intermediate step `k < stepCount`. -/
theorem widthSq_succ_of_lt (inp : RegevScheduleInput) {k : ℕ} (hk : k < inp.stepCount) :
    inp.widthSq (k + 1) = inp.widthSq k / 2 := by
  rw [widthSq, widthSq, ite_eq_left (Nat.succ_le_of_lt hk), ite_eq_left hk.le]
  have hpow : 2 ^ (inp.stepCount - k) = 2 * 2 ^ (inp.stepCount - (k + 1)) := by
    rw [← pow_succ']
    exact congrArg (2 ^ ·) (by omega)
  rw [hpow, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Every scheduled step `k ≤ stepCount` shrinks the squared width by at least a factor of `2`
whenever `4 * n ≤ alphaSq * q²`. -/
theorem widthSq_succ_le_half {inp : RegevScheduleInput}
    (hn : 0 < inp.basisB.numRows) (htarget : 0 ≤ inp.targetWidthSq)
    (hαq : 4 * (inp.basisB.numRows : ℚ) ≤ inp.alphaSq * (inp.modulus : ℚ) ^ 2)
    {k : ℕ} (hk : k ≤ inp.stepCount) : inp.widthSq (k + 1) ≤ inp.widthSq k / 2 := by
  rcases hk.lt_or_eq with hlt | rfl
  · exact (inp.widthSq_succ_of_lt hlt).le
  · rw [widthSq_stepCount_succ, widthSq_stepCount, preFinalWidthSq, div_div,
      le_div_iff₀ (by positivity)]
    nlinarith

/-- `√initWidthSq` dominates `√2 * q * √(precBits + clog 2 (n + 1) + 5) * ‖b̃ⱼ‖` for every column
`j` of `B`. -/
theorem gramSchmidt_le_sqrt_initWidthSq {n : ℕ} {inp : RegevScheduleInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B) (j : Fin n) :
    √2 * (inp.modulus : ℝ) * √((inp.precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) *
        ‖gramSchmidt ℝ (intCol B) j‖ ≤ √(inp.initWidthSq : ℝ) := by
  set P : ℕ := inp.precBits + Nat.clog 2 (n + 1) + 5
  have h0 : (0 : ℝ) ≤ (inp.initWidthSq : ℝ) := Rat.cast_nonneg.mpr (Nat.cast_nonneg _)
  rw [Real.le_sqrt (by positivity) h0, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt (Nat.cast_nonneg P)]
  have hgs : ‖gramSchmidt ℝ (intCol B) j‖ ^ 2 ≤
      ((max 1 (intTableMaxColSqNorm (RowTable.ofMatrix B)) : ℕ) : ℝ) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_gramSchmidt_le ℝ (intCol B) j) 2).trans
      ((norm_intCol_sq_le_maxColSqNorm B j).trans (Nat.cast_le.mpr (le_max_right 1 _)))
  have hrhs : (inp.initWidthSq : ℝ) = 2 * (inp.modulus : ℝ) ^ 2 * (P : ℝ) *
      ((max 1 (intTableMaxColSqNorm (RowTable.ofMatrix B)) : ℕ) : ℝ) := by
    rw [initWidthSq, Rat.cast_natCast, hbasis, RowTable.numRows_ofMatrix]
    simp only [P, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact hrhs ▸ mul_le_mul_of_nonneg_left hgs (by positivity)

/-- `widthSq 0` discharges the Gram–Schmidt width premise of `closeTo_eval_sampleDComp_ofPrecision`
for every column `j` of a nonsingular basis `B`. -/
theorem sampleD_width_le_sqrt_widthSq_zero {n : ℕ} {inp : RegevScheduleInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    (hq : 0 < inp.modulus) (hα : 0 < inp.alphaSq) (htarget : 0 < inp.targetWidthSq) (j : Fin n) :
    √((inp.precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
      √(inp.widthSq 0 : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖ := by
  have hn : 0 < inp.basisB.numRows := hbasis ▸ j.pos
  have hgn : 0 < ‖gramSchmidt ℝ (intCol B) j‖ :=
    norm_pos_iff.mpr (gramSchmidt_ne_zero j ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB))
  rw [le_div_iff₀ hgn]
  have hfac : (1 : ℝ) ≤ √2 * (inp.modulus : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by norm_num)) (Nat.one_le_cast.mpr hq)
  have hw0 : (inp.initWidthSq : ℝ) ≤ (inp.widthSq 0 : ℝ) :=
    (Rat.cast_le (K := ℝ)).mpr ((le_max_left _ _).trans
      (inp.widthSq_zero_bounds (inp.preFinalWidthSq_pos hn hq hα htarget)).1)
  have hbase := mul_nonneg (Real.sqrt_nonneg ((inp.precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ))
    hgn.le
  exact (by nlinarith [inp.gramSchmidt_le_sqrt_initWidthSq hbasis j] :
    _ ≤ √(inp.initWidthSq : ℝ)).trans (Real.sqrt_le_sqrt hw0)

/-- Every pre-final width `√(widthSq k)` (`k ≤ stepCount`) satisfies
`√2 * q * η_ε(intLattice B) ≤ √(widthSq k)` once
`2 * √n / √alphaSq * η_ε(intLattice B) ≤ √targetWidthSq`. -/
theorem smoothing_le_sqrt_widthSq {n : ℕ} {inp : RegevScheduleInput}
    (B : Matrix (Fin n) (Fin n) ℤ) (hrows : inp.basisB.numRows = n)
    (hn : 0 < n) (hα : 0 < inp.alphaSq) (ε : ℝ)
    (htarget : 2 * √(n : ℝ) / √(inp.alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √(inp.targetWidthSq : ℝ)) {k : ℕ} (hk : k ≤ inp.stepCount) :
    √2 * (inp.modulus : ℝ) * smoothingParameter (intLattice B) ε ≤ √(inp.widthSq k : ℝ) := by
  set η := smoothingParameter (intLattice B) ε
  have hη0 : 0 ≤ η := smoothingParameter_nonneg _ _
  have hαR : (0 : ℝ) < (inp.alphaSq : ℝ) := Rat.cast_pos.mpr hα
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases ht0 : inp.targetWidthSq ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos (Rat.cast_nonpos.mpr ht0)] at htarget
    have hη_eq : η = 0 := le_antisymm (nonpos_of_mul_nonpos_right htarget (by positivity)) hη0
    rw [hη_eq, mul_zero]
    exact Real.sqrt_nonneg _
  push Not at ht0
  have hpre0 : 0 ≤ inp.preFinalWidthSq := by
    unfold preFinalWidthSq
    positivity
  refine le_trans ?_ (Real.sqrt_le_sqrt ((Rat.cast_le (K := ℝ)).mpr
    (inp.preFinalWidthSq_le_widthSq hpre0 hk)))
  have ht_sq := pow_le_pow_left₀ (by positivity) htarget 2
  rw [Real.sq_sqrt (Rat.cast_nonneg.mpr ht0.le), mul_pow, div_pow, mul_pow, Real.sq_sqrt hnR.le,
    Real.sq_sqrt hαR.le, div_mul_eq_mul_div, div_le_iff₀ hαR] at ht_sq
  rw [Real.le_sqrt (by positivity) (Rat.cast_nonneg.mpr hpre0),
    show (inp.preFinalWidthSq : ℝ) = (inp.targetWidthSq : ℝ) *
      ((inp.alphaSq : ℝ) * (inp.modulus : ℝ) ^ 2) / (2 * (n : ℝ)) by
      simp [preFinalWidthSq, hrows],
    mul_pow, mul_pow, Real.sq_sqrt zero_le_two, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (inp.modulus : ℝ)]

private theorem pos_of_alpha_mul_q_ge {inp : RegevScheduleInput} (hn : 0 < inp.basisB.numRows)
    (hαq : 2 * √(inp.basisB.numRows : ℝ) ≤ √(inp.alphaSq : ℝ) * (inp.modulus : ℝ)) :
    0 < inp.alphaSq ∧ 0 < inp.modulus := by
  have hprod : 0 < √(inp.alphaSq : ℝ) * (inp.modulus : ℝ) := lt_of_lt_of_le (by positivity) hαq
  have hsα : 0 < √(inp.alphaSq : ℝ) := pos_of_mul_pos_left hprod (Nat.cast_nonneg _)
  exact ⟨Rat.cast_pos.mp (Real.sqrt_pos.mp hsα),
    Nat.cast_pos.mp (pos_of_mul_pos_right hprod hsα.le)⟩

/-- Step-ratio lower bound: when `2 * √n ≤ √alphaSq * q`, every transition `k → k + 1` satisfies
`√2 * √n / (√alphaSq * q) ≤ √(widthSq (k + 1)) / √(widthSq k)` (equality at `k = stepCount`). -/
theorem step_ratio_ge {inp : RegevScheduleInput} (hn : 0 < inp.basisB.numRows)
    (htarget : 0 < inp.targetWidthSq)
    (hαq : 2 * √(inp.basisB.numRows : ℝ) ≤ √(inp.alphaSq : ℝ) * (inp.modulus : ℝ)) (k : ℕ) :
    √2 * √(inp.basisB.numRows : ℝ) / (√(inp.alphaSq : ℝ) * (inp.modulus : ℝ)) ≤
      √(inp.widthSq (k + 1) : ℝ) / √(inp.widthSq k : ℝ) := by
  obtain ⟨hα, hq⟩ := inp.pos_of_alpha_mul_q_ge hn hαq
  have hwk : (0 : ℝ) < (inp.widthSq k : ℝ) := Rat.cast_pos.mpr (inp.widthSq_pos hn hq hα htarget k)
  have hwk1 : (0 : ℝ) < (inp.widthSq (k + 1) : ℝ) :=
    Rat.cast_pos.mpr (inp.widthSq_pos hn hq hα htarget (k + 1))
  have hnR : (0 : ℝ) < (inp.basisB.numRows : ℝ) := Nat.cast_pos.mpr hn
  have hαR : (0 : ℝ) < (inp.alphaSq : ℝ) := Rat.cast_pos.mpr hα
  have hαq_sq := pow_le_pow_left₀ (by positivity) hαq 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hnR.le, Real.sq_sqrt hαR.le] at hαq_sq
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hnR.le,
    Real.sq_sqrt hαR.le, Real.sq_sqrt hwk1.le, Real.sq_sqrt hwk.le,
    div_le_div_iff₀ (by positivity) hwk]
  rcases lt_trichotomy k inp.stepCount with hlt | rfl | hgt
  · rw [inp.widthSq_succ_of_lt hlt, Rat.cast_div, Rat.cast_ofNat]
    nlinarith
  · rw [widthSq_stepCount_succ, widthSq_stepCount, preFinalWidthSq]
    push_cast
    field_simp [hnR.ne']
    exact le_rfl
  · rw [show inp.widthSq (k + 1) = inp.widthSq k by
      simp [widthSq, Nat.not_le.mpr hgt, Nat.not_le.mpr (Nat.lt_succ_of_lt hgt)]]
    nlinarith

/-- For every step `k → k + 1` under `2 * √n ≤ √alphaSq * q`, `d₀ = |det B| * √dualDistSq`,
`√2 * √n ≤ d₀ / s₀`, and `2 ^ n * exp (-3 * π * d₀² / (2 * s₀²)) ≤ exp (-8 * n)`. -/
theorem step_radius_div_width_ge {n : ℕ} {inp : RegevScheduleInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    (hn : 0 < n) (htarget : 0 < inp.targetWidthSq)
    (hαq : 2 * √(n : ℝ) ≤ √(inp.alphaSq : ℝ) * (inp.modulus : ℝ)) (k invStepEps : ℕ) :
    let d₀ := |(B.det : ℝ)| * √(inp.alphaSq : ℝ) * (inp.modulus : ℝ) / (√2 * √(inp.widthSq k : ℝ))
    let s₀ := |(B.det : ℝ)| / (√2 * √(inp.widthSq (k + 1) : ℝ))
    d₀ = |(B.det : ℝ)| * √((inp.stepInput k invStepEps).dualDistSq : ℝ) ∧
      √2 * √(n : ℝ) ≤ d₀ / s₀ ∧
      (2 : ℝ) ^ n * Real.exp (-3 * π * d₀ ^ 2 / (2 * s₀ ^ 2)) ≤ Real.exp (-8 * (n : ℝ)) := by
  intro d₀ s₀
  have hrows : inp.basisB.numRows = n := by rw [hbasis, RowTable.numRows_ofMatrix]
  obtain ⟨hα, hq⟩ := inp.pos_of_alpha_mul_q_ge (hrows.symm ▸ hn) (hrows.symm ▸ hαq)
  have hr : 0 < √(inp.widthSq k : ℝ) :=
    Real.sqrt_pos.mpr (Rat.cast_pos.mpr (inp.widthSq_pos (hrows.symm ▸ hn) hq hα htarget k))
  have hr' : 0 < √(inp.widthSq (k + 1) : ℝ) :=
    Real.sqrt_pos.mpr (Rat.cast_pos.mpr (inp.widthSq_pos (hrows.symm ▸ hn) hq hα htarget (k + 1)))
  have hdet : 0 < |(B.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB)
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hαR : (0 : ℝ) < (inp.alphaSq : ℝ) := Rat.cast_pos.mpr hα
  have hd_eq : d₀ = |(B.det : ℝ)| * √((inp.stepInput k invStepEps).dualDistSq : ℝ) := by
    dsimp only [d₀, stepInput]
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
      Real.sqrt_div (by positivity), Real.sqrt_mul hαR.le, Real.sqrt_sq (Nat.cast_nonneg _),
      Real.sqrt_mul zero_le_two]
    ring
  have hstep := inp.step_ratio_ge (hrows.symm ▸ hn) htarget (hrows.symm ▸ hαq) k
  rw [hrows] at hstep
  have hds : √2 * √(n : ℝ) ≤ d₀ / s₀ := by
    have hmul := (div_le_iff₀ (show 0 < √(inp.alphaSq : ℝ) * (inp.modulus : ℝ) by positivity)).mp
      hstep
    refine hmul.trans_eq ?_
    dsimp only [d₀, s₀]
    field_simp [hdet.ne', h2.ne', hr.ne', hr'.ne']
  exact ⟨hd_eq, hds, two_pow_mul_exp_zTail_le n hds⟩

/-- Unique-decoding clearance at every scheduled step `k ≤ stepCount` when `0 < ε ≤ 1 / 2` and
`alphaSq ≤ 1 / 4` (i.e. `α ≤ 1 / 2`). -/
theorem two_mul_bddRadius_lt_minimum {n : ℕ} {inp : RegevScheduleInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    (hn : 0 < n) (hα0 : 0 < inp.alphaSq) (hα : inp.alphaSq ≤ 1 / 4)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (htarget : 2 * √(n : ℝ) / √(inp.alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √(inp.targetWidthSq : ℝ)) {k : ℕ} (hk : k ≤ inp.stepCount) :
    2 * (|(B.det : ℝ)| * √(inp.alphaSq : ℝ) * (inp.modulus : ℝ) / (√2 * √(inp.widthSq k : ℝ))) <
      ZLattice.minimum (intLattice (scaledDualBasis B)) := by
  have hsα_le : √(inp.alphaSq : ℝ) ≤ 1 / 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith [ratCast_le_quarter hα])
  exact two_mul_scaledDualRadius_lt_minimum hn hB inp.modulus hε0
    (hsα_le.trans_lt (half_lt_sqrt_log_two_div_pi hε0 hε))
    (inp.smoothing_le_sqrt_widthSq B (by rw [hbasis, RowTable.numRows_ofMatrix])
      hn hα0 ε htarget hk)

/-- Explicit logarithmic halving-count bound in the smoothing regime (no LLL needed): `q²` cancels
between `initWidthSq` and `preFinalWidthSq` and `η_ε(intLattice B) > 1 / 2` for `0 < ε ≤ 1 / 2`. -/
theorem stepCount_le_of_smoothing {n : ℕ} {inp : RegevScheduleInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    (hn : 0 < n) (hα : 0 < inp.alphaSq) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (htarget : 2 * √(n : ℝ) / √(inp.alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √(inp.targetWidthSq : ℝ)) :
    inp.stepCount ≤ Nat.clog 2 (inp.precBits + 1) + 4 * (IntTable.enc inp.basisB).length + 5 := by
  rcases Nat.eq_zero_or_pos inp.modulus with hq0 | hq
  · simp [stepCount, preFinalWidthSq, hq0]
  have hη_half := half_lt_smoothingParameter_intLattice hn hB hε0 hε
  have hsm := inp.smoothing_le_sqrt_widthSq B (by rw [hbasis, RowTable.numRows_ofMatrix])
    hn hα ε htarget le_rfl
  rw [widthSq_stepCount] at hsm
  have hpre_pos : 0 < (inp.preFinalWidthSq : ℝ) :=
    Real.sqrt_pos.mp (lt_of_lt_of_le (by positivity) hsm)
  have hsq := pow_le_pow_left₀ (by positivity) hsm 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hpre_pos.le] at hsq
  have hη2 : (1 / 4 : ℝ) ≤ smoothingParameter (intLattice B) ε ^ 2 := by nlinarith
  have hpre_ge_R : (inp.modulus : ℝ) ^ 2 / 2 ≤ (inp.preFinalWidthSq : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hη2 (sq_nonneg (inp.modulus : ℝ))]
  have hpre_ge : (inp.modulus : ℚ) ^ 2 / 2 ≤ inp.preFinalWidthSq :=
    (Rat.cast_le (K := ℝ)).mp (by simpa using hpre_ge_R)
  set P := inp.precBits + Nat.clog 2 (inp.basisB.numRows + 1) + 5
  set MB := max 1 (intTableMaxColSqNorm inp.basisB)
  have hceil : ⌈inp.initWidthSq / inp.preFinalWidthSq⌉₊ ≤ 4 * P * MB := by
    refine Nat.ceil_le.mpr ((div_le_iff₀ ((by positivity : (0 : ℚ) < _ / 2).trans_le hpre_ge)).mpr
      ?_)
    rw [show inp.initWidthSq = 2 * (inp.modulus : ℚ) ^ 2 * (P : ℚ) * (MB : ℚ) by
      simp [initWidthSq, P, MB]]
    cast_nlinarith [show (0 : ℚ) ≤ (P : ℚ) * (MB : ℚ) by positivity]
  set a := Nat.clog 2 (inp.precBits + 1)
  set L := (IntTable.enc inp.basisB).length
  have ha : inp.precBits + 1 ≤ 2 ^ a := Nat.le_pow_clog (by decide : 1 < 2) _
  have hL : Nat.clog 2 (inp.basisB.numRows + 1) + 1 ≤ 2 ^ L :=
    (Nat.add_le_add_right ((Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)).trans
      (IntTable.numRows_le_length_enc inp.basisB)) 1).trans
      (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have hP : P ≤ 2 ^ (a + L + 3) := by
    have hpow : 2 ^ (a + L + 3) = 8 * (2 ^ a * 2 ^ L) := by
      rw [pow_add, pow_add]
      ring
    rw [hpow]
    dsimp only [P]
    nlinarith [Nat.one_le_two_pow (n := a), Nat.one_le_two_pow (n := L)]
  have hMB : MB ≤ 2 ^ (3 * L) :=
    max_le Nat.one_le_two_pow (intTableMaxColSqNorm_le_two_pow inp.basisB)
  refine Nat.clog_le_of_le_pow (hceil.trans
    ((Nat.mul_le_mul (Nat.mul_le_mul_left 4 hP) hMB).trans_eq ?_))
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

end RegevScheduleInput

/-! ### 4. Single-step parameter selector and validity/error bounds -/

private def stepMargin (inp : RegevStepInput) : ℕ :=
  inp.basisB.numRows + Nat.clog 2 (max 1 inp.invStepEps) + 4

private def stepS0Hi (inp : RegevStepInput) : ℕ :=
  ratSqrtUpper (((detIntTable inp.basisB).natAbs : ℚ) ^ 2 / (2 * inp.nextWidthSq))

private def stepInvS0Hi (inp : RegevStepInput) : ℕ := ratSqrtUpper (2 * inp.nextWidthSq)

private def stepD0Hi (inp : RegevStepInput) : ℕ :=
  (detIntTable inp.basisB).natAbs * ratSqrtUpper inp.dualDistSq

private def stepInvDelta (inp : RegevStepInput) : ℕ :=
  let bF := intTableFrobBound inp.basisB
  let s0Hi := stepS0Hi inp
  64 * max 1 inp.invStepEps * (s0Hi * s0Hi) *
    (2 * (stepMargin inp * stepInvS0Hi inp) * bF + bF * bF)

private def stepQBound (inp : RegevStepInput) : ℕ :=
  let K := stepMargin inp
  let M := 2 * (K * stepInvS0Hi inp + intTableFrobBound inp.basisB) + 1
  let mxHi := max (stepS0Hi inp) (K * stepInvDelta inp *
    intTableFrobBound (scaledDualIntTable inp.basisB))
  3 * M * (K * mxHi + stepD0Hi inp) + 1

private def mkStepPrep (sSq : ℚ) (n E t : ℕ) : GaussianStatePrepInstance :=
  let bPrep := 8 * max 1 n * E * t
  let tail := Nat.clog 2 bPrep + 3
  let quadPoints := 1280 * (tail + 2) * (bPrep * bPrep)
  ⟨sSq, tail, Nat.clog 2 quadPoints, quadPoints, t⟩

/-- Explicit deterministic parameter selector for a single primal quantum `DGS` step on
`intLattice B` (via `scaledDualBasis B`), using only exact integer/rational arithmetic and
Frobenius-norm upper bounds. -/
def regevStepParams (inp : RegevStepInput) : RegevStepParams :=
  let n := inp.basisB.numRows
  let E := max 1 inp.invStepEps
  let K := stepMargin inp
  let R := K * stepInvS0Hi inp
  let invDelta := stepInvDelta inp
  let T := K * invDelta
  let M := 2 * (R + intTableFrobBound inp.basisB) + 1
  let t := Nat.clog 2 (stepQBound inp)
  ⟨T, K * T, R, (1 : ℚ) / (invDelta : ℚ), M, t,
    mkStepPrep ((T : ℚ) ^ 2 / 2) n E t,
    mkStepPrep ((M : ℚ) ^ 2 * (detIntTable inp.basisB : ℚ) ^ 2 / (4 * inp.nextWidthSq)) n E t,
    4 * E⟩

private theorem four_le_stepMargin (inp : RegevStepInput) : 4 ≤ stepMargin inp := by
  unfold stepMargin
  omega

private theorem four_le_stepInvDelta (inp : RegevStepInput) : 4 ≤ stepInvDelta inp := by
  have hE : 1 ≤ max 1 inp.invStepEps := le_max_left _ _
  have hbF : 0 < intTableFrobBound inp.basisB := Nat.succ_pos _
  have hs0 : 0 < stepS0Hi inp := Nat.succ_pos _
  have h1 : 1 ≤ 2 * (stepMargin inp * stepInvS0Hi inp) * intTableFrobBound inp.basisB +
      intTableFrobBound inp.basisB * intTableFrobBound inp.basisB :=
    Nat.succ_le_of_lt (Nat.add_pos_right _ (Nat.mul_pos hbF hbF))
  have h2 : 64 ≤ 64 * max 1 inp.invStepEps * (stepS0Hi inp * stepS0Hi inp) :=
    (Nat.mul_le_mul_left 64 hE).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hs0 hs0))
  exact (by decide : 4 ≤ 64).trans (h2.trans (Nat.le_mul_of_pos_right _ h1))

private theorem one_lt_stepQBound (inp : RegevStepInput) : 1 < stepQBound inp := by
  have hK : 0 < stepMargin inp := lt_of_lt_of_le (by decide : 0 < 4) (four_le_stepMargin inp)
  have hmx : 0 < max (stepS0Hi inp) (stepMargin inp * stepInvDelta inp *
      intTableFrobBound (scaledDualIntTable inp.basisB)) :=
    (Nat.succ_pos _).trans_le (le_max_left _ _)
  have hpos : 0 < 3 * (2 * (stepMargin inp * stepInvS0Hi inp + intTableFrobBound inp.basisB) + 1) *
      (stepMargin inp * max (stepS0Hi inp) (stepMargin inp * stepInvDelta inp *
        intTableFrobBound (scaledDualIntTable inp.basisB)) + stepD0Hi inp) :=
    Nat.mul_pos (by omega) (Nat.add_pos_left (Nat.mul_pos hK hmx) _)
  exact Nat.lt_add_of_pos_left hpos

/-- Unconditional positivity and `2 ≤ T²` bound for `(regevStepParams inp).windowWidth`. -/
theorem regevStepParams_windowWidth_bounds (inp : RegevStepInput) :
    0 < (regevStepParams inp).windowWidth ∧ 2 ≤ (regevStepParams inp).windowWidth ^ 2 := by
  have hT : 16 ≤ (regevStepParams inp).windowWidth :=
    Nat.mul_le_mul (four_le_stepMargin inp) (four_le_stepInvDelta inp)
  exact ⟨by omega, by nlinarith⟩

/-- Unconditional rounding-cell radius bounds `0 < δ ≤ 1 / 4` (hence `δ < 1 / 2`). -/
theorem regevStepParams_delta_bounds (inp : RegevStepInput) :
    0 < (regevStepParams inp).delta ∧ (regevStepParams inp).delta ≤ 1 / 4 := by
  have hD : (4 : ℚ) ≤ (stepInvDelta inp : ℚ) := by exact_mod_cast four_le_stepInvDelta inp
  exact ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le (by norm_num) hD⟩

private theorem step_delta_real_mem (inp : RegevStepInput) :
    0 ≤ ((regevStepParams inp).delta : ℝ) ∧ ((regevStepParams inp).delta : ℝ) ≤ 1 :=
  ⟨Rat.cast_nonneg.mpr (regevStepParams_delta_bounds inp).1.le,
    (ratCast_le_quarter (regevStepParams_delta_bounds inp).2).trans (by norm_num)⟩

/-- Unconditional positivity `1 ≤ t` of the selected per-coordinate register bit width. -/
theorem regevStepParams_bitWidth_pos (inp : RegevStepInput) :
    1 ≤ (regevStepParams inp).bitWidth :=
  (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using one_lt_stepQBound inp)

/-- Exact formula for the selected unary gate-compilation budget `invEps`. -/
@[simp] theorem regevStepParams_invEps (inp : RegevStepInput) :
    (regevStepParams inp).invEps = 4 * max 1 inp.invStepEps := by rfl

/-- Unconditional specification and `exists_gaussianStatePrepFamily` side conditions for `prepU`. -/
theorem regevStepParams_prepU_spec (inp : RegevStepInput) :
    let p := regevStepParams inp
    p.prepU.sSq = (p.windowWidth : ℚ) ^ 2 / 2 ∧ 1 ≤ p.prepU.sSq ∧
      p.prepU.depth = p.bitWidth ∧ 1 ≤ p.prepU.tail ∧ 1 ≤ p.prepU.quadPoints := by
  have hT2 : (2 : ℚ) ≤ ((regevStepParams inp).windowWidth : ℚ) ^ 2 := by
    exact_mod_cast (regevStepParams_windowWidth_bounds inp).2
  have ht : 0 < Nat.clog 2 (stepQBound inp) := regevStepParams_bitWidth_pos inp
  have hE : 0 < max 1 inp.invStepEps := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hn : 0 < max 1 inp.basisB.numRows := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨rfl, ?_, rfl, Nat.succ_le_of_lt (Nat.succ_pos _), Nat.succ_le_of_lt ?_⟩
  · change (1 : ℚ) ≤ ((regevStepParams inp).windowWidth : ℚ) ^ 2 / 2
    linarith
  · dsimp only [regevStepParams, mkStepPrep]
    positivity

/-- Unconditional field equations relating `prepZ` to `gridScale`, `detIntTable`, `bitWidth`, and
the shared unary parameters of `prepU`. -/
theorem regevStepParams_prepZ_spec (inp : RegevStepInput) :
    let p := regevStepParams inp
    p.prepZ.sSq = (p.gridScale : ℚ) ^ 2 * (detIntTable inp.basisB : ℚ) ^ 2 /
        (4 * inp.nextWidthSq) ∧
      p.prepZ.depth = p.bitWidth ∧ p.prepZ.tail = p.prepU.tail ∧
      p.prepZ.prec = p.prepU.prec ∧ p.prepZ.quadPoints = p.prepU.quadPoints := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem detAbs_cast_eq {n : ℕ} {T : IntTable} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : T = RowTable.ofMatrix B) : (((detIntTable T).natAbs : ℕ) : ℝ) = |(B.det : ℝ)| := by
  rw [hbasis, detIntTable_ofMatrix, Nat.cast_natAbs, Int.cast_abs]

private theorem norm_scaledDual_le_b0F {n : ℕ} {T : IntTable} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : T = RowTable.ofMatrix B) :
    ‖matR (scaledDualBasis B)‖ ≤ (intTableFrobBound (scaledDualIntTable T) : ℝ) := by
  rw [hbasis, scaledDualIntTable_ofMatrix]
  exact norm_matR_le_frobBound (scaledDualBasis B)

private theorem stepS0_bounds {n : ℕ} {inp : RegevStepInput} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : inp.basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0) (hnext : 0 < inp.nextWidthSq) :
    let s₀ := |(B.det : ℝ)| / (√2 * √(inp.nextWidthSq : ℝ))
    0 < s₀ ∧ s₀ ≤ (stepS0Hi inp : ℝ) ∧
      (stepMargin inp : ℝ) ≤ s₀ * ((regevStepParams inp).dualRadius : ℝ) ∧
      (stepMargin inp : ℝ) ≤ ((regevStepParams inp).gridScale : ℝ) * s₀ := by
  intro s₀
  have hdet1 : (1 : ℝ) ≤ |(B.det : ℝ)| := by exact_mod_cast Int.one_le_abs hB
  have hnextR : (0 : ℝ) < (inp.nextWidthSq : ℝ) := Rat.cast_pos.mpr hnext
  have hs0_pos : 0 < s₀ := by positivity
  have hs0_hi : s₀ ≤ (stepS0Hi inp : ℝ) := by
    have hsq : s₀ = √((((detIntTable inp.basisB).natAbs : ℚ) ^ 2 /
        (2 * inp.nextWidthSq) : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat,
        detAbs_cast_eq hbasis, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith),
        Real.sqrt_mul zero_le_two]
    exact hsq ▸ sqrt_ratCast_le_ratSqrtUpper _
  have h1 : √2 * √(inp.nextWidthSq : ℝ) ≤ (stepInvS0Hi inp : ℝ) := by
    simpa only [stepInvS0Hi, Rat.cast_mul, Rat.cast_ofNat, Real.sqrt_mul zero_le_two] using
      sqrt_ratCast_le_ratSqrtUpper (2 * inp.nextWidthSq)
  have hinv : 1 ≤ s₀ * (stepInvS0Hi inp : ℝ) := by
    dsimp only [s₀]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) (stepInvS0Hi inp)]
  have hR : ((regevStepParams inp).dualRadius : ℝ) =
      (stepMargin inp : ℝ) * (stepInvS0Hi inp : ℝ) := Nat.cast_mul _ _
  have hsR : (stepMargin inp : ℝ) ≤ s₀ * ((regevStepParams inp).dualRadius : ℝ) := by
    rw [hR]
    nlinarith [Nat.cast_nonneg (α := ℝ) (stepMargin inp)]
  have hRM : ((regevStepParams inp).dualRadius : ℝ) ≤ ((regevStepParams inp).gridScale : ℝ) := by
    refine Nat.cast_le.mpr ?_
    dsimp only [regevStepParams]
    omega
  exact ⟨hs0_pos, hs0_hi, hsR, by nlinarith⟩

/-- On a nonsingular matrix `B` and positive `nextWidthSq`, `prepZ.sSq` equals `(M * s₀)² / 2` in
`ℝ`, with `2 ≤ (M * s₀)²` and `1 ≤ prepZ.sSq`. -/
theorem regevStepParams_prepZ_sSq_ofMatrix {n : ℕ} {inp : RegevStepInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B)
    (hB : B.det ≠ 0) (hnext : 0 < inp.nextWidthSq) :
    let p := regevStepParams inp
    let s₀ := |(B.det : ℝ)| / (√2 * √(inp.nextWidthSq : ℝ))
    (p.prepZ.sSq : ℝ) = ((p.gridScale : ℝ) * s₀) ^ 2 / 2 ∧
      2 ≤ ((p.gridScale : ℝ) * s₀) ^ 2 ∧ 1 ≤ p.prepZ.sSq := by
  intro p s₀
  obtain ⟨-, -, -, hMs⟩ := stepS0_bounds hbasis hB hnext
  have heq : (p.prepZ.sSq : ℝ) = ((p.gridScale : ℝ) * s₀) ^ 2 / 2 := by
    rw [(regevStepParams_prepZ_spec inp).1, hbasis, detIntTable_ofMatrix, Rat.cast_div,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_mul,
      Rat.cast_ofNat]
    dsimp only [s₀, p]
    rw [mul_pow, div_pow, mul_pow, sq_abs, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (Rat.cast_nonneg.mpr hnext.le)]
    ring
  have hK4 : (4 : ℝ) ≤ (stepMargin inp : ℝ) := by exact_mod_cast four_le_stepMargin inp
  have hrZ : 2 ≤ ((p.gridScale : ℝ) * s₀) ^ 2 := by nlinarith
  exact ⟨heq, hrZ, (Rat.cast_le (K := ℝ)).mp (Rat.cast_one.trans_le (by linarith))⟩

/-- The selected fine-grid scale `M = gridScale` is positive and satisfies
`R + ‖(matR (scaledDualBasis B))⁻¹‖ * δ < M / 2`. -/
theorem regevStepParams_gridScale_spec {n : ℕ} {inp : RegevStepInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0) :
    let p := regevStepParams inp
    0 < p.gridScale ∧
      (p.dualRadius : ℝ) + ‖(matR (scaledDualBasis B))⁻¹‖ * (p.delta : ℝ) <
        (p.gridScale : ℝ) / 2 := by
  intro p
  obtain ⟨hδ0, hδ1⟩ := step_delta_real_mem inp
  have hinv : ‖(matR (scaledDualBasis B))⁻¹‖ ≤ (intTableFrobBound inp.basisB : ℝ) :=
    hbasis ▸ norm_inv_matR_scaledDualBasis_le_frobBound hB
  have hM : (p.gridScale : ℝ) =
      2 * ((p.dualRadius : ℝ) + (intTableFrobBound inp.basisB : ℝ)) + 1 := by
    have hnat : p.gridScale = 2 * (p.dualRadius + intTableFrobBound inp.basisB) + 1 := rfl
    rw [hnat]
    push_cast
    rfl
  exact ⟨Nat.succ_pos _, by nlinarith [norm_nonneg (matR (scaledDualBasis B))⁻¹]⟩

/-- Non-wrapping condition `2 * M * (‖matR (scaledDualBasis B)‖ * Ru + d) < 2 ^ t` for every radius
`d ≤ |det B| * √dualDistSq`. -/
theorem regevStepParams_noWrap {n : ℕ} {inp : RegevStepInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B)
    {d : ℝ} (hd : d ≤ |(B.det : ℝ)| * √(inp.dualDistSq : ℝ)) :
    let p := regevStepParams inp
    2 * (p.gridScale : ℝ) * (‖matR (scaledDualBasis B)‖ * (p.uRadius : ℝ) + d) <
      ((2 ^ p.bitWidth : ℕ) : ℝ) := by
  intro p
  set b0F := intTableFrobBound (scaledDualIntTable inp.basisB)
  have hd_hi : d ≤ (stepD0Hi inp : ℝ) := hd.trans <| by
    rw [← detAbs_cast_eq hbasis, stepD0Hi, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (sqrt_ratCast_le_ratSqrtUpper _) (Nat.cast_nonneg _)
  have hRu : b0F * p.uRadius ≤ stepMargin inp * max (stepS0Hi inp) (p.windowWidth * b0F) :=
    (show b0F * (stepMargin inp * p.windowWidth) = stepMargin inp * (p.windowWidth * b0F) by
      ring).trans_le (Nat.mul_le_mul_left _ (le_max_right _ _))
  have hnat : 2 * p.gridScale * (b0F * p.uRadius + stepD0Hi inp) < 2 ^ p.bitWidth :=
    (Nat.lt_succ_of_le (Nat.mul_le_mul (show 2 * p.gridScale ≤ 3 * p.gridScale by omega)
      (Nat.add_le_add_right hRu (stepD0Hi inp)))).trans_le
      (Nat.le_pow_clog (by decide : 1 < 2) (stepQBound inp))
  have hreal : 2 * (p.gridScale : ℝ) * (‖matR (scaledDualBasis B)‖ * (p.uRadius : ℝ) + d) ≤
      ((2 * p.gridScale * (b0F * p.uRadius + stepD0Hi inp) : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (norm_scaledDual_le_b0F hbasis) (Nat.cast_nonneg _)) hd_hi)
      (by positivity)
  exact hreal.trans_lt (Nat.cast_lt.mpr hnat)

private theorem gaussianStatePrepError_mkStepPrep_le (sSq : ℚ) (n : ℕ) {E t : ℕ}
    (hE : 1 ≤ E) (ht : 1 ≤ t) :
    gaussianStatePrepError (mkStepPrep sSq n E t) ≤ 1 / (8 * ((max 1 n : ℕ) : ℝ) * (E : ℝ)) := by
  set bP := 8 * max 1 n * E * t
  set L := Nat.clog 2 bP
  set tail := L + 3
  set qP := 1280 * (tail + 2) * (bP * bP)
  set prec := Nat.clog 2 qP
  have hbP_pos : 0 < bP := by
    have : 0 < max 1 n := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  have hbPR : (0 : ℝ) < (bP : ℝ) := Nat.cast_pos.mpr hbP_pos
  have hqP_pos : (0 : ℝ) < (qP : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hqP_le : (qP : ℝ) ≤ (2 : ℝ) ^ prec := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _
  have ht4 : 320 * ((tail : ℝ) + 2) / (qP : ℝ) = 1 / (4 * (bP : ℝ) ^ 2) := by
    rw [show (qP : ℝ) = 1280 * ((tail : ℝ) + 2) * (bP : ℝ) ^ 2 by simp [qP, sq]]
    field_simp [(show (0 : ℝ) < (tail : ℝ) + 2 by positivity).ne', hbPR.ne']
    ring
  have ht3 : 80 * ((tail : ℝ) + 2) / (2 : ℝ) ^ prec ≤ 1 / (4 * (bP : ℝ) ^ 2) :=
    ht4 ▸ (div_le_div_of_nonneg_left (by positivity) hqP_pos hqP_le).trans
      (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) tail]) hqP_pos.le)
  have ht1 : 4 / (2 : ℝ) ^ (2 * prec) ≤ 1 / (4 * (bP : ℝ) ^ 2) := by
    have h16n : 16 * (bP * bP) ≤ qP := by
      dsimp only [qP]
      nlinarith
    have h16 : 16 * (bP : ℝ) ^ 2 ≤ (qP : ℝ) := by simpa [sq] using (Nat.cast_le (α := ℝ)).mpr h16n
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two (by omega : prec ≤ 2 * prec)]
  have ht2 : 136 * Real.exp (-3 * π * (tail : ℝ) ^ 2 / 4) ≤ 1 / (4 * (bP : ℝ) ^ 2) := by
    have htn : (2 * L + 10) * 4 ≤ 9 * tail ^ 2 := by
      dsimp only [tail]
      nlinarith
    have hexp := exp_neg_three_pi_div_le_half_pow (a := (tail : ℝ) ^ 2) (b := 4) (2 * L + 10)
      (by norm_num) (by exact_mod_cast htn)
    have hbL : (bP : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) bP
    have hpow : (1 / 2 : ℝ) ^ (2 * L + 10) = 1 / (1024 * ((2 : ℝ) ^ L) ^ 2) := by
      rw [one_div_pow, pow_add, pow_mul']
      norm_num
      ring
    rw [hpow] at hexp
    refine (mul_le_mul_of_nonneg_left hexp (by norm_num)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hbPR.le hbL 2]
  refine (gaussianStatePrepError_le (mkStepPrep sSq n E t)).trans ?_
  have hsqrt : √(4 / (2 : ℝ) ^ (2 * prec) + 136 * Real.exp (-3 * π * (tail : ℝ) ^ 2 / 4) +
      80 * ((tail : ℝ) + 2) / (2 : ℝ) ^ prec + 320 * ((tail : ℝ) + 2) / (qP : ℝ)) ≤
      1 / (bP : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), one_div_pow]
    linarith [show 4 * (1 / (4 * (bP : ℝ) ^ 2)) = 1 / (bP : ℝ) ^ 2 by ring]
  refine (mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg t)).trans_eq ?_
  rw [show (bP : ℝ) = 8 * ((max 1 n : ℕ) : ℝ) * (E : ℝ) * (t : ℝ) by simp [bP]]
  field_simp [(Nat.cast_pos (α := ℝ).mpr ht).ne']

/-- Unconditional width-independent `L²` state-preparation error bounds for `prepU`, `prepZ`, and
their `2n`-coordinate sum. -/
theorem regevStepParams_prepError_le (inp : RegevStepInput) :
    let p := regevStepParams inp
    let n := inp.basisB.numRows
    let E : ℝ := ((max 1 inp.invStepEps : ℕ) : ℝ)
    gaussianStatePrepError p.prepU ≤ 1 / (8 * ((max 1 n : ℕ) : ℝ) * E) ∧
      gaussianStatePrepError p.prepZ ≤ 1 / (8 * ((max 1 n : ℕ) : ℝ) * E) ∧
      (n : ℝ) * gaussianStatePrepError p.prepU + (n : ℝ) * gaussianStatePrepError p.prepZ ≤
        1 / (4 * E) := by
  intro p n E
  have hE : 1 ≤ max 1 inp.invStepEps := le_max_left _ _
  have ht : 1 ≤ p.bitWidth := regevStepParams_bitWidth_pos inp
  have hu : gaussianStatePrepError p.prepU ≤ 1 / (8 * ((max 1 n : ℕ) : ℝ) * E) :=
    gaussianStatePrepError_mkStepPrep_le _ n hE ht
  have hz : gaussianStatePrepError p.prepZ ≤ 1 / (8 * ((max 1 n : ℕ) : ℝ) * E) :=
    gaussianStatePrepError_mkStepPrep_le _ n hE ht
  refine ⟨hu, hz, ?_⟩
  have hER : 0 < E := Nat.cast_pos.mpr hE
  have hm_pos : (0 : ℝ) < ((max 1 n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hn_le : (n : ℝ) ≤ ((max 1 n : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right 1 n)
  have hsum : (n : ℝ) * gaussianStatePrepError p.prepU +
      (n : ℝ) * gaussianStatePrepError p.prepZ ≤ 2 * (n : ℝ) / (8 * ((max 1 n : ℕ) : ℝ) * E) := by
    rw [← mul_one_div]
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg n)]
  exact hsum.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith))

private theorem step_exp_margin_le_sq {n : ℕ} {inp : RegevStepInput}
    (hrows : inp.basisB.numRows = n) :
    ((2 * n + 2 * Nat.clog 2 (max 1 inp.invStepEps) + 11 : ℕ) : ℝ) ≤ (stepMargin inp : ℝ) ^ 2 := by
  have h : 2 * n + 2 * Nat.clog 2 (max 1 inp.invStepEps) + 11 ≤ stepMargin inp ^ 2 := by
    unfold stepMargin
    rw [hrows]
    nlinarith
  exact_mod_cast h

private theorem step_wrap_and_poisson_le {n : ℕ} {inp : RegevStepInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B)
    (hB : B.det ≠ 0) (hnext : 0 < inp.nextWidthSq) :
    let p := regevStepParams inp
    let B₀ := scaledDualBasis B
    let s₀ := |(B.det : ℝ)| / (√2 * √(inp.nextWidthSq : ℝ))
    let κ := Nat.clog 2 (max 1 inp.invStepEps)
    let Q : ℝ := ((2 ^ p.bitWidth : ℕ) : ℝ)
    (2 * √2) ^ n * Real.exp (-3 * π * Q ^ 2 /
        (64 * max s₀ ((p.windowWidth : ℝ) * ‖matR B₀‖) ^ 2 * (p.gridScale : ℝ) ^ 2)) ≤
        (1 / 2 : ℝ) ^ (2 * κ + 11) ∧
      (2 : ℝ) ^ n * Real.exp (-3 * π * Q ^ 2 /
        (8 * (p.windowWidth : ℝ) ^ 2 * (p.gridScale : ℝ) ^ 2 * max 1 ‖matR B₀‖ ^ 2)) ≤
        (1 / 2 : ℝ) ^ (2 * κ + 11) := by
  intro p B₀ s₀ κ Q
  obtain ⟨hs0_pos, hs0_hi, -, -⟩ := stepS0_bounds hbasis hB hnext
  have hmK := step_exp_margin_le_sq (by rw [hbasis, RowTable.numRows_ofMatrix] : _ = n)
  set b0F := intTableFrobBound (scaledDualIntTable inp.basisB)
  set mxHi := max (stepS0Hi inp) (p.windowWidth * b0F)
  have hb0 : ‖matR B₀‖ ≤ (b0F : ℝ) := norm_scaledDual_le_b0F hbasis
  have hTb_hi : (p.windowWidth : ℝ) * (b0F : ℝ) ≤ (mxHi : ℝ) := by
    exact_mod_cast le_max_right (stepS0Hi inp) (p.windowWidth * b0F)
  have hmx_le : max s₀ ((p.windowWidth : ℝ) * ‖matR B₀‖) ≤ (mxHi : ℝ) :=
    max_le (hs0_hi.trans (Nat.cast_le.mpr (le_max_left _ _)))
      ((mul_le_mul_of_nonneg_left hb0 (Nat.cast_nonneg _)).trans hTb_hi)
  have hTb_le : (p.windowWidth : ℝ) * max 1 ‖matR B₀‖ ≤ (mxHi : ℝ) :=
    (mul_le_mul_of_nonneg_left (max_le (Nat.one_le_cast.mpr (Nat.succ_pos _)) hb0)
      (Nat.cast_nonneg _)).trans hTb_hi
  have hQ_nat : 3 * stepMargin inp * mxHi * p.gridScale ≤ 2 ^ p.bitWidth :=
    ((show 3 * stepMargin inp * mxHi * p.gridScale = 3 * p.gridScale * (stepMargin inp * mxHi) by
      ring).trans_le ((Nat.mul_le_mul_left _ (Nat.le_add_right _ (stepD0Hi inp))).trans
        (Nat.le_succ _))).trans (Nat.le_pow_clog (by decide : 1 < 2) (stepQBound inp))
  have hQ_ge : 3 * (stepMargin inp : ℝ) * (mxHi : ℝ) * (p.gridScale : ℝ) ≤ Q := by
    simpa only [Q, Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hQ_nat
  have hQ_sq : 9 * ((stepMargin inp : ℝ) ^ 2 * (mxHi : ℝ) ^ 2 * (p.gridScale : ℝ) ^ 2) ≤ Q ^ 2 := by
    linarith [pow_le_pow_left₀ (by positivity) hQ_ge 2,
      show (3 * (stepMargin inp : ℝ) * (mxHi : ℝ) * (p.gridScale : ℝ)) ^ 2 =
        9 * ((stepMargin inp : ℝ) ^ 2 * (mxHi : ℝ) ^ 2 * (p.gridScale : ℝ) ^ 2) by ring]
  have hmx_pos : 0 < max s₀ ((p.windowWidth : ℝ) * ‖matR B₀‖) := hs0_pos.trans_le (le_max_left _ _)
  have hM_pos : (0 : ℝ) < (p.gridScale : ℝ) :=
    Nat.cast_pos.mpr (regevStepParams_gridScale_spec hbasis hB).1
  have hT_pos : (0 : ℝ) < (p.windowWidth : ℝ) :=
    Nat.cast_pos.mpr (regevStepParams_windowWidth_bounds inp).1
  have hbN_pos : (0 : ℝ) < max 1 ‖matR B₀‖ := one_pos.trans_le (le_max_left _ _)
  have h2s : (2 * √2) ^ n ≤ (2 : ℝ) ^ (2 * n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.sq_sqrt zero_le_two]) n
  have hprod_nn : 0 ≤ (stepMargin inp : ℝ) ^ 2 * (mxHi : ℝ) ^ 2 * (p.gridScale : ℝ) ^ 2 := by
    positivity
  refine ⟨two_pow_two_mul_half_pow n κ h2s (Real.exp_pos _).le
      (exp_neg_three_pi_div_le_half_pow _ (by positivity) ?_),
    two_pow_two_mul_half_pow n κ (pow_le_pow_right₀ one_le_two (by omega)) (Real.exp_pos _).le
      (exp_neg_three_pi_div_le_half_pow _ (by positivity) ?_)⟩
  · have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul hmK (pow_le_pow_left₀ hmx_pos.le hmx_le 2) (by positivity) (by positivity))
      (sq_nonneg (p.gridScale : ℝ))
    linarith
  · have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul hmK (pow_le_pow_left₀ (by positivity) hTb_le 2) (by positivity) (by positivity))
      (sq_nonneg (p.gridScale : ℝ))
    rw [mul_pow] at h2
    linarith

/-- Upper bound on `qftTruncationExpBound` at the selected parameters, keeping the `z`-ball term
explicit and bounding the wrap-around and `u`-ball contributions by `1 / (8 * E)`. -/
theorem regevStepParams_qftTruncationExpBound_le {n : ℕ} {inp : RegevStepInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B)
    (hB : B.det ≠ 0) (hnext : 0 < inp.nextWidthSq) (d : ℝ) :
    let p := regevStepParams inp
    let s₀ := |(B.det : ℝ)| / (√2 * √(inp.nextWidthSq : ℝ))
    let E : ℝ := ((max 1 inp.invStepEps : ℕ) : ℝ)
    qftTruncationExpBound (scaledDualBasis B) p.gridScale (2 ^ p.bitWidth)
        (p.windowWidth : ℝ) s₀ (p.uRadius : ℝ) d ≤
      2 * √(3 * (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s₀ ^ 2))) + 1 / (8 * E) := by
  intro p s₀ E
  set κ := Nat.clog 2 (max 1 inp.invStepEps)
  have hmK := step_exp_margin_le_sq (by rw [hbasis, RowTable.numRows_ofMatrix] : _ = n)
  have hT_pos : (0 : ℝ) < (p.windowWidth : ℝ) :=
    Nat.cast_pos.mpr (regevStepParams_windowWidth_bounds inp).1
  have hw := (step_wrap_and_poisson_le hbasis hB hnext).1
  have hRu : (2 : ℝ) ^ n * Real.exp (-3 * π * (p.uRadius : ℝ) ^ 2 / (2 * (p.windowWidth : ℝ) ^ 2)) ≤
      (1 / 2 : ℝ) ^ (2 * κ + 11) := by
    have hdiv : (p.uRadius : ℝ) ^ 2 / (2 * (p.windowWidth : ℝ) ^ 2) =
        (stepMargin inp : ℝ) ^ 2 / 2 := by
      rw [show (p.uRadius : ℝ) = (stepMargin inp : ℝ) * (p.windowWidth : ℝ) from Nat.cast_mul _ _]
      field_simp [hT_pos.ne']
    rw [mul_div_assoc, hdiv, ← mul_div_assoc]
    exact two_pow_exp_sq_le n κ (Nat.cast_nonneg _) hmK two_pos (by norm_num) le_rfl
  have h5 : 5 * (1 / 2 : ℝ) ^ (2 * κ + 11) ≤ (1 / (16 * E)) ^ 2 := by
    have hle : 5 * (1 / 2 : ℝ) ^ (2 * κ + 11) ≤ ((1 / 2 : ℝ) ^ (κ + 4)) ^ 2 := by
      rw [← pow_mul, show (κ + 4) * 2 = 2 * κ + 8 by omega,
        show 2 * κ + 11 = (2 * κ + 8) + 3 by omega, pow_add]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * κ + 8)]
    have hc : (1 / 2 : ℝ) ^ (κ + 4) ≤ 1 / (16 * E) := by
      simpa [E, show (2 : ℝ) ^ 4 = 16 by norm_num] using
        half_pow_clog_add_le (le_max_left 1 inp.invStepEps) 4
    exact hle.trans (pow_le_pow_left₀ (by positivity) hc 2)
  set tz := 3 * (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s₀ ^ 2))
  have htz : 0 ≤ tz := by positivity
  have hsq : √(tz + 4 * (2 * √2) ^ n * Real.exp (-3 * π * ((2 ^ p.bitWidth : ℕ) : ℝ) ^ 2 /
        (64 * max s₀ ((p.windowWidth : ℝ) * ‖matR (scaledDualBasis B)‖) ^ 2 *
          (p.gridScale : ℝ) ^ 2)) +
      (2 : ℝ) ^ n * Real.exp (-3 * π * (p.uRadius : ℝ) ^ 2 / (2 * (p.windowWidth : ℝ) ^ 2))) ≤
      √tz + 1 / (16 * E) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt htz, mul_nonneg (Real.sqrt_nonneg tz) (show 0 ≤ 1 / (16 * E) by
      positivity)]
  unfold qftTruncationExpBound
  dsimp only
  linarith [show 2 * (1 / (16 * E)) = 1 / (8 * E) by ring]

private theorem step_lipschitz_le {n : ℕ} {inp : RegevStepInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B)
    (hB : B.det ≠ 0) (hnext : 0 < inp.nextWidthSq) :
    let p := regevStepParams inp
    let s₀ := |(B.det : ℝ)| / (√2 * √(inp.nextWidthSq : ℝ))
    let η := ‖(matR (scaledDualBasis B))⁻¹‖ * (p.delta : ℝ)
    2 * π * s₀ ^ 2 * (2 * (p.dualRadius : ℝ) * η + η ^ 2) ≤
      1 / (8 * ((max 1 inp.invStepEps : ℕ) : ℝ)) := by
  intro p s₀ η
  obtain ⟨hs0_pos, hs0_hi, -, -⟩ := stepS0_bounds hbasis hB hnext
  obtain ⟨hδ0, hδ1⟩ := step_delta_real_mem inp
  set bF := intTableFrobBound inp.basisB
  set E := max 1 inp.invStepEps
  set S : ℝ := 2 * (p.dualRadius : ℝ) * (bF : ℝ) + (bF : ℝ) ^ 2
  have hinv : ‖(matR (scaledDualBasis B))⁻¹‖ ≤ (bF : ℝ) := by
    dsimp only [bF]
    exact hbasis ▸ norm_inv_matR_scaledDualBasis_le_frobBound hB
  have hη_le : η ≤ (bF : ℝ) * (p.delta : ℝ) := mul_le_mul_of_nonneg_right hinv hδ0
  have hη_sq : η ^ 2 ≤ (bF : ℝ) ^ 2 * (p.delta : ℝ) :=
    (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hδ0) hη_le 2).trans <| by
      rw [mul_pow, sq (p.delta : ℝ)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have hpi : 2 * π * s₀ ^ 2 ≤ 8 * (stepS0Hi inp : ℝ) ^ 2 := by
    nlinarith [Real.pi_lt_four, pow_le_pow_left₀ hs0_pos.le hs0_hi 2, sq_nonneg s₀]
  have hpoly : 2 * (p.dualRadius : ℝ) * η + η ^ 2 ≤ S * (p.delta : ℝ) := by
    dsimp only [S]
    nlinarith [Nat.cast_nonneg (α := ℝ) p.dualRadius]
  refine (mul_le_mul hpi hpoly (by positivity) (by positivity)).trans_eq ?_
  have hδ_eq : (p.delta : ℝ) = 1 / (64 * (E : ℝ) * (stepS0Hi inp : ℝ) ^ 2 * S) := by
    change (((1 : ℚ) / (stepInvDelta inp : ℚ) : ℚ) : ℝ) = _
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    congr 1
    simp only [stepInvDelta, E, bF, S, p, regevStepParams, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat, sq]
  have hE_ne : (E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_of_lt_of_le one_pos (le_max_left 1 inp.invStepEps)).ne'
  have hs_ne : (stepS0Hi inp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hS_ne : S ≠ 0 := by
    have : (0 : ℝ) < (bF : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    positivity
  rw [hδ_eq]
  field_simp [hE_ne, hs_ne, hS_ne]
  ring

/-- Upper bound on `qftDualSamplingExpBound` at the selected parameters: at most `1 / (4 * E)` (in
particular at most `1 / 4 ≤ 1`, discharging `qftDualSamplingError_le_expBound`). -/
theorem regevStepParams_qftDualSamplingExpBound_le {n : ℕ} {inp : RegevStepInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B)
    (hB : B.det ≠ 0) (hnext : 0 < inp.nextWidthSq) :
    let p := regevStepParams inp
    let s₀ := |(B.det : ℝ)| / (√2 * √(inp.nextWidthSq : ℝ))
    qftDualSamplingExpBound (scaledDualBasis B) p.gridScale (2 ^ p.bitWidth)
        (p.windowWidth : ℝ) s₀ (p.dualRadius : ℝ) (p.delta : ℝ) ≤
      1 / (4 * ((max 1 inp.invStepEps : ℕ) : ℝ)) := by
  intro p s₀
  set E := max 1 inp.invStepEps
  set κ := Nat.clog 2 E
  obtain ⟨-, -, hsR, hMs⟩ := stepS0_bounds hbasis hB hnext
  have hmK := step_exp_margin_le_sq (by rw [hbasis, RowTable.numRows_ofMatrix] : _ = n)
  have hK0 : (0 : ℝ) ≤ (stepMargin inp : ℝ) := Nat.cast_nonneg _
  have hD4 := four_le_stepInvDelta inp
  have hTδ : (p.windowWidth : ℝ) * (p.delta : ℝ) = (stepMargin inp : ℝ) := by
    have hD : (stepInvDelta inp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change ((stepMargin inp * stepInvDelta inp : ℕ) : ℝ) *
      (((1 : ℚ) / (stepInvDelta inp : ℚ) : ℚ) : ℝ) = _
    rw [Nat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    field_simp [hD]
  have hT_ge : (stepMargin inp : ℝ) ≤ (p.windowWidth : ℝ) :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by omega))
  have b1 := two_pow_exp_sq_le n κ hK0 hmK two_pos (by norm_num) hsR
  have b2 := two_pow_exp_sq_le n κ hK0 hmK two_pos (by norm_num) hTδ.ge
  have b4 := two_pow_exp_sq_le n κ hK0 hmK (by norm_num : (0 : ℝ) < 8) (by norm_num) hT_ge
  have b5 := two_pow_exp_sq_le n κ hK0 hmK (by norm_num : (0 : ℝ) < 8) (by norm_num) hMs
  obtain ⟨b6, b3⟩ := step_wrap_and_poisson_le hbasis hB hnext
  have hlip := step_lipschitz_le hbasis hB hnext
  have h11 : 11 * (1 / 2 : ℝ) ^ (2 * κ + 11) ≤ 1 / (8 * (E : ℝ)) := by
    have hp : (1 / 2 : ℝ) ^ (2 * κ + 7) ≤ (1 / 2 : ℝ) ^ (κ + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hle : 11 * (1 / 2 : ℝ) ^ (2 * κ + 11) ≤ (1 / 2 : ℝ) ^ (κ + 3) := by
      rw [show 2 * κ + 11 = (2 * κ + 7) + 4 by omega, pow_add]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * κ + 7)]
    exact hle.trans (by
      simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
        half_pow_clog_add_le (E := E) (le_max_left 1 inp.invStepEps) 3)
  unfold qftDualSamplingExpBound
  dsimp only
  rw [mul_assoc (-3 * π) (s₀ ^ 2), ← mul_pow, mul_assoc (-3 * π) ((p.windowWidth : ℝ) ^ 2),
    ← mul_pow, mul_assoc (-3 * π) ((p.gridScale : ℝ) ^ 2), ← mul_pow]
  linarith [show 1 / (8 * (E : ℝ)) + 1 / (8 * (E : ℝ)) = 1 / (4 * (E : ℝ)) by ring]

/-- Combined single-step error bound (gate compilation + `2n`-coordinate state preparation +
`2 * qftTruncationExpBound` + `qftDualSamplingExpBound`) when `√2 * √n ≤ d / s₀`. -/
theorem regevStepParams_totalError_le {n : ℕ} {inp : RegevStepInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B)
    (hB : B.det ≠ 0) (hnext : 0 < inp.nextWidthSq) {d : ℝ}
    (hds : √2 * √(n : ℝ) ≤ d / (|(B.det : ℝ)| / (√2 * √(inp.nextWidthSq : ℝ)))) :
    let p := regevStepParams inp
    let B₀ := scaledDualBasis B
    let s₀ := |(B.det : ℝ)| / (√2 * √(inp.nextWidthSq : ℝ))
    let E : ℝ := ((max 1 inp.invStepEps : ℕ) : ℝ)
    1 / (p.invEps : ℝ) +
        ((n : ℝ) * gaussianStatePrepError p.prepU + (n : ℝ) * gaussianStatePrepError p.prepZ) +
        2 * qftTruncationExpBound B₀ p.gridScale (2 ^ p.bitWidth)
          (p.windowWidth : ℝ) s₀ (p.uRadius : ℝ) d +
        qftDualSamplingExpBound B₀ p.gridScale (2 ^ p.bitWidth)
          (p.windowWidth : ℝ) s₀ (p.dualRadius : ℝ) (p.delta : ℝ) ≤
      1 / E + 8 * Real.exp (-4 * (n : ℝ)) := by
  intro p B₀ s₀ E
  have hcomp : 1 / (p.invEps : ℝ) = 1 / (4 * E) := by simp [p, E, regevStepParams_invEps]
  have hprep := (regevStepParams_prepError_le inp).2.2
  rw [hbasis, RowTable.numRows_ofMatrix] at hprep
  have htr := regevStepParams_qftTruncationExpBound_le hbasis hB hnext d
  have hdual := regevStepParams_qftDualSamplingExpBound_le hbasis hB hnext
  have hz : √(3 * (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s₀ ^ 2))) ≤
      2 * Real.exp (-4 * (n : ℝ)) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, sq (Real.exp _), ← Real.exp_add,
      show -4 * (n : ℝ) + -4 * (n : ℝ) = -8 * (n : ℝ) by ring]
    linarith [two_pow_mul_exp_zTail_le n hds, Real.exp_pos (-8 * (n : ℝ))]
  linarith [show 1 / (4 * E) + 1 / (4 * E) + 2 * (1 / (8 * E)) + 1 / (4 * E) = 1 / E by ring]

/-! ### 5. Polynomial-time computability and polynomial unary size bounds -/

section PolyTime

attribute [local irreducible] encRat encIntBin encNat encUnary IntTable.enc
  encGaussianStatePrepInstance RegevScheduleInput.enc RegevStepInput.enc RegevStepParams.enc

private theorem computableInPolyTime_rat_natCeil :
    ComputableInPolyTime (fun x : ℚ => ⌈x⌉₊) encRat encNat := by
  have h : ComputableInPolyTime (fun x : ℚ => (-Rat.floor (-x)).toNat) encRat encNat := by polytime
  refine h.of_enc_eq fun x => congrArg encNat ?_
  change ⌈x⌉₊ = (-⌊-x⌋).toNat
  rw [Int.floor_neg, neg_neg]
  refine le_antisymm (Nat.ceil_le.mpr ((Int.le_ceil x).trans ?_))
    (Int.toNat_le.mpr (Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil x)))
  exact_mod_cast (show ⌈x⌉ ≤ (⌈x⌉.toNat : ℤ) by omega)

private theorem computableInPolyTime_ratSqrtUpper :
    ComputableInPolyTime ratSqrtUpper encRat encNat := by
  have := computableInPolyTime_rat_natCeil
  polytime [ratSqrtUpper]

private theorem computableInPolyTime_intTableFrobBound :
    ComputableInPolyTime intTableFrobBound IntTable.enc encNat := by
  have := computableInPolyTime_intTableMaxColSqNorm
  polytime [intTableFrobBound]

/-- `RegevScheduleInput.initWidthSq` is computable in polynomial time. -/
@[fun_prop] theorem RegevScheduleInput.computableInPolyTime_initWidthSq :
    ComputableInPolyTime RegevScheduleInput.initWidthSq RegevScheduleInput.enc encRat := by
  have hMB : ComputableInPolyTime
      (fun inp : RegevScheduleInput => max 1 (intTableMaxColSqNorm inp.basisB))
      RegevScheduleInput.enc encNat :=
    binary_max' (const 1) (computableInPolyTime_intTableMaxColSqNorm.comp (by polytime))
  have hq2 : ComputableInPolyTime (fun inp : RegevScheduleInput => inp.modulus ^ 2)
      RegevScheduleInput.enc encNat :=
    (show ComputableInPolyTime (fun inp : RegevScheduleInput => inp.modulus * inp.modulus)
      RegevScheduleInput.enc encNat by polytime).of_enc_eq fun inp =>
        congrArg encNat (sq inp.modulus)
  exact rat_natCast.comp (by polytime)

/-- `RegevScheduleInput.preFinalWidthSq` is computable in polynomial time. -/
@[fun_prop] theorem RegevScheduleInput.computableInPolyTime_preFinalWidthSq :
    ComputableInPolyTime RegevScheduleInput.preFinalWidthSq RegevScheduleInput.enc encRat := by
  have hn : ComputableInPolyTime (fun inp : RegevScheduleInput => (inp.basisB.numRows : ℚ))
      RegevScheduleInput.enc encRat := rat_natCast.comp (unary_to_binary.comp (by polytime))
  polytime [RegevScheduleInput.preFinalWidthSq]

/-- `RegevScheduleInput.stepCount` is computable in polynomial time as a unary natural. -/
@[fun_prop] theorem RegevScheduleInput.computableInPolyTime_stepCount :
    ComputableInPolyTime RegevScheduleInput.stepCount RegevScheduleInput.enc encUnary := by
  have := computableInPolyTime_rat_natCeil
  polytime [RegevScheduleInput.stepCount]

/-- `RegevScheduleInput.widthSq` is computable in polynomial time from a schedule and unary `k`. -/
@[fun_prop] theorem RegevScheduleInput.computableInPolyTime_widthSq {α : Type}
    {encIn : α ↪ List Bool} {sched : α → RegevScheduleInput} {k : α → ℕ}
    (hsched : ComputableInPolyTime sched encIn RegevScheduleInput.enc)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => (sched a).widthSq (k a)) encIn encRat := by
  polytime [RegevScheduleInput.widthSq]

/-- `RegevScheduleInput.stepInput` is computable in polynomial time from a schedule, unary `k`, and
unary `invStepEps`. -/
@[fun_prop] theorem RegevScheduleInput.computableInPolyTime_stepInput {α : Type}
    {encIn : α ↪ List Bool} {sched : α → RegevScheduleInput} {k invStepEps : α → ℕ}
    (hsched : ComputableInPolyTime sched encIn RegevScheduleInput.enc)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hinv : ComputableInPolyTime invStepEps encIn encUnary) :
    ComputableInPolyTime (fun a => (sched a).stepInput (k a) (invStepEps a))
      encIn RegevStepInput.enc := by
  polytime [RegevScheduleInput.stepInput]

/-- The total step count `stepCount + 1` is unconditionally polynomially bounded in the encoded
length of `RegevScheduleInput`. -/
theorem RegevScheduleInput.exists_poly_stepCount :
    ∃ p : Polynomial ℕ, ∀ inp : RegevScheduleInput,
      inp.stepCount + 1 ≤ p.eval (RegevScheduleInput.enc inp).length :=
  (ComputableInPolyTime.polyBounded
    (unary_add' RegevScheduleInput.computableInPolyTime_stepCount (const 1))).exists_polynomial

private theorem computableInPolyTime_mkStepPrep {α : Type} {encIn : α ↪ List Bool}
    {sSq : α → ℚ} {n E t : α → ℕ} (hsSq : ComputableInPolyTime sSq encIn encRat)
    (hn : ComputableInPolyTime n encIn encUnary) (hE : ComputableInPolyTime E encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun a => mkStepPrep (sSq a) (n a) (E a) (t a))
      encIn encGaussianStatePrepInstance := by
  have hbP : ComputableInPolyTime (fun a => 8 * max 1 (n a) * E a * t a) encIn encUnary := by
    polytime
  have hcl : ComputableInPolyTime (fun a => Nat.clog 2 (8 * max 1 (n a) * E a * t a))
      encIn encUnary := binary_clog_two.comp (unary_to_binary.comp hbP)
  have htail : ComputableInPolyTime (fun a => Nat.clog 2 (8 * max 1 (n a) * E a * t a) + 3)
      encIn encUnary := by polytime
  have hquad := unary_mul' (unary_mul' (const 1280) (unary_add' htail (const 2)))
    (unary_mul' hbP hbP)
  exact encGaussianStatePrepInstance_mk_polyTime hsSq htail
    (binary_clog_two.comp (unary_to_binary.comp hquad)) hquad ht

/-- `regevStepParams` is computable in polynomial time (including unary `bitWidth`, `invEps`, and
all unary fields of `prepU` and `prepZ`). -/
@[fun_prop] theorem computableInPolyTime_regevStepParams :
    ComputableInPolyTime regevStepParams RegevStepInput.enc RegevStepParams.enc := by
  have hrs := computableInPolyTime_ratSqrtUpper
  have hfb := computableInPolyTime_intTableFrobBound
  have hK : ComputableInPolyTime stepMargin RegevStepInput.enc encNat := by polytime [stepMargin]
  have hs0Hi : ComputableInPolyTime stepS0Hi RegevStepInput.enc encNat := by polytime [stepS0Hi]
  have hinvS0Hi : ComputableInPolyTime stepInvS0Hi RegevStepInput.enc encNat := by
    polytime [stepInvS0Hi]
  have hd0Hi : ComputableInPolyTime stepD0Hi RegevStepInput.enc encNat := by polytime [stepD0Hi]
  have hinvD : ComputableInPolyTime stepInvDelta RegevStepInput.enc encNat := by
    polytime [stepInvDelta]
  have hmx : ComputableInPolyTime
      (fun inp => max (stepS0Hi inp)
        (stepMargin inp * stepInvDelta inp * intTableFrobBound (scaledDualIntTable inp.basisB)))
      RegevStepInput.enc encNat := binary_max' hs0Hi (by polytime)
  have hqB : ComputableInPolyTime stepQBound RegevStepInput.enc encNat := by polytime [stepQBound]
  have ht : ComputableInPolyTime (fun inp => Nat.clog 2 (stepQBound inp))
      RegevStepInput.enc encUnary := binary_clog_two.comp hqB
  refine RegevStepParams.enc_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime) ht
    (computableInPolyTime_mkStepPrep (by polytime) (by polytime) (by polytime) ht)
    (computableInPolyTime_mkStepPrep (by polytime) (by polytime) (by polytime) ht) (by polytime)

/-- All unary outputs of `regevStepParams` (`bitWidth`, `prepU.tail`, `prepU.prec`,
`prepU.quadPoints` — shared with `prepZ` by `regevStepParams_prepZ_spec` — and `invEps`) are
unconditionally polynomially bounded in the encoded length of `RegevStepInput`. -/
theorem exists_poly_regevStepParams_bounds :
    ∃ pT pTail pPrec pQuad pInv : Polynomial ℕ, ∀ inp : RegevStepInput,
      let p := regevStepParams inp
      let L := (RegevStepInput.enc inp).length
      p.bitWidth ≤ pT.eval L ∧ p.prepU.tail ≤ pTail.eval L ∧ p.prepU.prec ≤ pPrec.eval L ∧
        p.prepU.quadPoints ≤ pQuad.eval L ∧ p.invEps ≤ pInv.eval L := by
  have hp := computableInPolyTime_regevStepParams
  have hpU := RegevStepParams.enc_prepU_polyTime hp
  obtain ⟨pT, hT⟩ := (polyBounded (RegevStepParams.enc_bitWidth_polyTime hp)).exists_polynomial
  obtain ⟨pTail, hTail⟩ :=
    (polyBounded (encGaussianStatePrepInstance_tail_polyTime hpU)).exists_polynomial
  obtain ⟨pPrec, hPrec⟩ :=
    (polyBounded (encGaussianStatePrepInstance_prec_polyTime hpU)).exists_polynomial
  obtain ⟨pQuad, hQuad⟩ :=
    (polyBounded (encGaussianStatePrepInstance_quadPoints_polyTime hpU)).exists_polynomial
  obtain ⟨pInv, hInv⟩ := (polyBounded (RegevStepParams.enc_invEps_polyTime hp)).exists_polynomial
  exact ⟨pT, pTail, pPrec, pQuad, pInv, fun i => ⟨hT i, hTail i, hPrec i, hQuad i, hInv i⟩⟩

end PolyTime

end Cslib.Crypto

end -- close `public section`
