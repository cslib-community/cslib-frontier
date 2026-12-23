/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.Lattice.BDD
public import CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPFromBDD
public import CslibFrontier.Crypto.Computational.Lattice.RegevSampler
public import CslibFrontier.Crypto.Computational.Lattice.SampleDPolyTime
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.Data.Matrix.RowTable
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltrationClosure
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Strict-PPT Classical Dual-Lattice `BDD` from Rounded Search-LWE

Independent finite-parameter composition of
`CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE`,
`CslibFrontier.Crypto.Computational.Lattice.RegevSampler`, and
`CslibFrontier.Crypto.Computational.Lattice.SampleDPolyTime`, advancing the open `ROADMAP.md`
line 45 / `roadmap/cryptography.md` line 9 landmark (Regev's worst-case to average-case reduction;
the archived umbrella tracker `#1213` is no longer active as of 2026-12-22, while the landmark
itself remains open). This module is not registered in `CslibFrontierResults/` and makes no new
primary-source theorem claim; because `manual/sources.md` does not record verified internal
locators for the classical `BDD` assembly, no unlocated bibliographic citation is attached here
(see the three composed modules for their component references).

## Scope and parameter conventions

The module proceeds in three layers:

1. **General `DGS`-to-`BDD` composition (`bddFromDGSAndLWE`):** discharges the abstract
   `regevSampleRounded`-close sampler premise of `bddFromLWE` using `sampleRegevRounded` and
   `RegevSamplerInput.ofPrecision`, leaving only a caller-supplied approximate centered discrete
   Gaussian coordinate sampler `dgs : ProbComp (List ℤ)` (within half-`L¹` distance `δ_dgs` of
   `D_{intLattice B, r}` in `intLatticeBasis B hB` coordinates) and a rounded search-LWE solver
   `W`. The parameter `alphaSq : ℚ` encodes the **squared upper noise width** `α²` (so `α =
   √alphaSq`, and `alphaSq / 2` is passed to `RegevSamplerInput.ofPrecision` to realize the
   fresh noise width `α' = α / √2`). Each sample incurs total discrepancy
   `δ_dgs + (1 / 2) ^ noiseBits`.
2. **Coordinate-level `SampleD` bridge and Gram–Schmidt smoothing bound:** lifts
   `closeTo_eval_sampleDComp_ofPrecision` from lattice vectors in `intLattice B` to exact
   `intLatticeBasis B hB` integer coordinate lists via `length_eq_of_mem_support_sampleDComp`
   (`closeTo_eval_sampleDComp_ofPrecision_coords`), builds the concrete strict-PPT rounded Regev
   sampler `sampleRegevFromSampleD` (per-sample error `2 * (1 / 2) ^ precBits`), and records an
   explicit Gram–Schmidt smoothing-parameter upper bound
   `smoothingParameter_intLattice_halfPow_le_of_gramSchmidt` (via
   `Cslib.ForMathlib.ZLattice.IsSmooth.of_basis_gramSchmidt`).
3. **End-to-end `SampleD`-backed dual-lattice `BDD` (`classicalBDDFromLWE`):** plugs
   `sampleDComp` (centered at `List.replicate inp.basisB.numRows 0`, squared width `rSq : ℚ` so
   `r = √rSq`, unary precision `precBits`) into `bddFromDGSAndLWE`, eliminating every external
   sampler premise. It provides an unconditional strict-PPT certificate
   `isPPTOn_classicalBDDFromLWE` (given only a strict-PPT search-LWE solver `W` and polytime
   parameter projections) and finite-parameter recovery bounds for all-secret, `BDD.IsSolution`,
   uniform-secret (`rerandomizeLWESolver`), and prime-modulus `PrimeLWE.searchGame`
   (`wordSolverToListSolver`) solvers, plus single-inequality Gram–Schmidt-width corollaries that
   simultaneously discharge the `SampleD` width and `smoothingParameter` premises.

**Remaining gaps:** Like `bddFromLWE`, `classicalBDDFromLWE` solves **dual-lattice** `BDD` on
`(intLattice B)*` and returns integer dual-basis coordinates `List ℤ` encoding
`dualLatticeVec B c₀`; composing with `gapSVPOfBDD` (which expects a primal `intLattice B` solver
returning `ℤⁿ` vectors) requires a separate scaled-dual-lattice bridge and is intentionally left
out here. Likewise, `sampleDComp` only reaches widths above the input basis's Gram–Schmidt norms
(the classical initial-width regime); LLL preprocessing, the quantum discrete-Gaussian sampling
step, iterative `DGS` width reduction, and the asymptotic `GapSVP` / `SIVP` reduction remain
outside this module.

## Main definitions

* `Cslib.Crypto.bddFromDGSAndLWE`: dual-lattice `BDD` reduction composing `bddFromLWE` with
  `sampleRegevRounded` and `RegevSamplerInput.ofPrecision` for an external `dgs` sampler.
* `Cslib.Crypto.sampleRegevFromSampleD`: concrete strict-PPT single-sample rounded Regev sampler
  combining `sampleDComp` and `sampleRegevRounded` at unary precision `precBits`.
* `Cslib.Crypto.classicalBDDFromLWE`: concrete strict-PPT dual-lattice `BDD` reduction combining
  `bddFromDGSAndLWE` with centered `sampleDComp` at squared width `rSq` and unary precision
  `precBits`.

## Main results

* `Cslib.Crypto.closeTo_eval_sampleRegevRounded_intLattice`: discharges `bddFromLWE`'s per-target
  `CloseTo` sampler premise at width `√alphaSq / √2` from an approximate `D_{intLattice B, r}`
  coordinate sampler.
* `Cslib.Crypto.isPPTOn_sampleRegevRounded_ofPrecision`,
  `Cslib.Crypto.isPPTOn_bddFromDGSAndLWE`: unconditional strict-PPT certificates for the
  `ofPrecision` Regev sampler and `bddFromDGSAndLWE`.
* `Cslib.Crypto.bddFromDGSAndLWE_succProb_ge`,
  `Cslib.Crypto.bddFromDGSAndLWE_isSolution_prob_ge`,
  `Cslib.Crypto.bddFromDGSAndLWE_avgLWE_succProb_ge`: finite-parameter dual-lattice `BDD` recovery
  bounds from an approximate `DGS` coordinate sampler and a rounded search-LWE solver.
* `Cslib.Crypto.closeTo_eval_sampleDComp_ofPrecision_coords`: coordinate-list `CloseTo` bound for
  `sampleDComp` under `SampleDInput.ofPrecision` against `intLatticeBasis B hB` coordinates.
* `Cslib.Crypto.isPPTOn_sampleRegevFromSampleD`,
  `Cslib.Crypto.closeTo_eval_sampleRegevFromSampleD`: unconditional strict-PPT and `CloseTo`
  (`2 * (1 / 2) ^ precBits`) certificates for `sampleRegevFromSampleD`.
* `Cslib.Crypto.smoothingParameter_intLattice_halfPow_le_of_gramSchmidt`: explicit
  `η_{2^{-(precBits+2)}}(intLattice B) ≤ s` bound from the Gram–Schmidt norms of `intCol B`.
* `Cslib.Crypto.isPPTOn_classicalBDDFromLWE`,
  `Cslib.Crypto.classicalBDDFromLWE_succProb_ge`,
  `Cslib.Crypto.classicalBDDFromLWE_isSolution_prob_ge`,
  `Cslib.Crypto.classicalBDDFromLWE_avgLWE_succProb_ge`,
  `Cslib.Crypto.classicalBDDFromLWE_primeLWE_succProb_ge`,
  `Cslib.Crypto.classicalBDDFromLWE_succProb_ge_of_gramSchmidt`,
  `Cslib.Crypto.classicalBDDFromLWE_avgLWE_succProb_ge_of_gramSchmidt`: unconditional strict-PPT
  certificate and end-to-end finite-parameter dual-lattice `BDD` recovery bounds for
  `classicalBDDFromLWE`.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Cslib.ForMathlib.ZLattice (IsSmooth smoothingParameter_intLatticeReal_halfPow_le
  spanDual_eq_dualSubmodule spanRank)
open InnerProductSpace Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal _root_.Matrix RealInnerProductSpace
open scoped BDDInput IntTable RegevSamplerInput SampleDInput

/-! ### 1. Discharging `BDDFromLWE`'s Sampler Premise via `RegevSampler` -/

/-- Dual-lattice `BDD` reduction composing `bddFromLWE` with the finite-precision rounded Regev
sampler `sampleRegevRounded` (under `RegevSamplerInput.ofPrecision`). Here `alphaSq` is the
rational squared upper noise width `α²` (so `alphaSq / 2` gives fresh noise width `α / √2`),
`noiseBits` is the unary scalar-noise precision parameter, `dgs` is a caller-supplied approximate
centered discrete Gaussian coordinate sampler for the columns of `inp.basisB`, and `W` is a
rounded search-LWE solver. -/
noncomputable def bddFromDGSAndLWE (q m : ℕ) (alphaSq : ℚ) (noiseBits : ℕ)
    (dgs : ProbComp (List ℤ)) (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (inp : BDDInput) : ProbComp (List ℤ) :=
  bddFromLWE q m
    (fun t => sampleRegevRounded dgs
      (RegevSamplerInput.ofPrecision inp.basisB q (alphaSq / 2) noiseBits t))
    W inp

/-- Discharges the per-target `CloseTo` sampler premise of `bddFromLWE` on `intLattice B`: given an
approximate `D_{intLattice B, r}` sampler `dgs` in `intLatticeBasis B hB` coordinates with error
`δ_dgs`, `sampleRegevRounded` with `RegevSamplerInput.ofPrecision` at `alphaSq / 2` is within
`δ_dgs + (1 / 2) ^ noiseBits` of `regevSampleRounded` at fresh noise width `√alphaSq / √2` (mapped
by `lweSampleToList`). -/
theorem closeTo_eval_sampleRegevRounded_intLattice {n q : ℕ} [NeZero q]
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (dgs : ProbComp (List ℤ)) (alphaSq : ℚ) (halphaSq : 0 < alphaSq) (noiseBits : ℕ)
    {r δ_dgs : ℝ} (hr : 0 < r) (hδ_dgs : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian (intLattice B) r hr 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal δ_dgs))
    (t' : Fin n → ℚ) :
    CloseTo
      (ProbComp.eval (sampleRegevRounded dgs
        (RegevSamplerInput.ofPrecision (RowTable.ofMatrix B) q (alphaSq / 2) noiseBits
          (List.ofFn t'))))
      ((regevSampleRounded (intLattice B) (intLatticeBasis B hB) q r
        (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) hr
        (WithLp.toLp 2 fun i => (t' i : ℝ))).map lweSampleToList)
      (ENNReal.ofReal (δ_dgs + (1 / 2 : ℝ) ^ noiseBits)) := by
  have h := closeTo_eval_sampleRegevRounded_ofPrecision (intLattice B) (intLatticeBasis B hB) B
    (fun j => coe_intLatticeBasis_apply B hB j) dgs (RowTable.ofMatrix B) q (alphaSq / 2)
    noiseBits (List.ofFn t') rfl rfl (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt)
    r hr δ_dgs hδ_dgs hdgs (half_pos halphaSq)
  have hsqrt : Real.sqrt (((alphaSq / 2 : ℚ) : ℝ)) = Real.sqrt (alphaSq : ℝ) / Real.sqrt 2 := by
    rw [Rat.cast_div, Rat.cast_ofNat, Real.sqrt_div (Rat.cast_nonneg.mpr halphaSq.le)]
  have ht : (WithLp.toLp 2 fun i : Fin n => ((List.ofFn t').getD i.val 0 : ℝ)) =
      WithLp.toLp 2 fun i : Fin n => (t' i : ℝ) := by
    ext i
    simp
  rwa [hsqrt, ht] at h

/-- Unconditional context-parametric strict-PPT certificate for `sampleRegevRounded` paired with
the polynomial-size parameter schedule `RegevSamplerInput.ofPrecision` (binary `q` and `alphaSq`,
unary `noiseBits`). -/
@[program_certificate]
theorem isPPTOn_sampleRegevRounded_ofPrecision {α : Type} {encCtx : α ↪ List Bool}
    {basis : α → IntTable} {q noiseBits : α → ℕ} {alphaSq : α → ℚ}
    {dgs : α → ProbComp (List ℤ)}
    (hbasis : ComputableInPolyTime basis encCtx IntTable.enc)
    (hq : ComputableInPolyTime q encCtx encNat)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hnoiseBits : ComputableInPolyTime noiseBits encCtx encUnary)
    (hdgs : IsPPTOn encCtx (encList encIntBin) dgs) :
    IsPPTOn (encProd encCtx (encList encRat)) encLWESample
      (fun p => sampleRegevRounded (dgs p.1)
        (RegevSamplerInput.ofPrecision (basis p.1) (q p.1) (alphaSq p.1) (noiseBits p.1) p.2)) := by
  have hprep : ComputableInPolyTime
      (fun p : α × List ℚ => (p.1,
        RegevSamplerInput.ofPrecision (basis p.1) (q p.1) (alphaSq p.1) (noiseBits p.1) p.2))
      (encProd encCtx (encList encRat)) (encProd encCtx RegevSamplerInput.enc) := by
    realize_ppt
  exact (isPPTOn_sampleRegevRounded_input hdgs).preprocess hprep

/-- Unconditional strict-PPT certificate for `bddFromDGSAndLWE`: given binary polytime `q` and
`alphaSq`, unary polytime `m` and `noiseBits`, polytime `inp : BDDInput`, and strict-PPT `dgs` and
`W`, `bddFromDGSAndLWE` is unconditionally strict PPT (including degenerate inputs). -/
@[program_certificate]
theorem isPPTOn_bddFromDGSAndLWE {α : Type} {encCtx : α ↪ List Bool}
    {q m noiseBits : α → ℕ} {alphaSq : α → ℚ} {inp : α → BDDInput}
    {dgs : α → ProbComp (List ℤ)}
    {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hq : ComputableInPolyTime q encCtx encNat)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hnoiseBits : ComputableInPolyTime noiseBits encCtx encUnary)
    (hinp : ComputableInPolyTime inp encCtx BDDInput.enc)
    (hdgs : IsPPTOn encCtx (encList encIntBin) dgs)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn encCtx (encList encIntBin)
      (fun a => bddFromDGSAndLWE (q a) (m a) (alphaSq a) (noiseBits a) (dgs a) (W a) (inp a)) := by
  have hhalf : ComputableInPolyTime (fun a => alphaSq a / 2) encCtx encRat :=
    rat_div' halphaSq (ComputableInPolyTime.const (2 : ℚ))
  have hsamp := isPPTOn_sampleRegevRounded_ofPrecision
    (BDDInput.enc_basisB_polyTime hinp) hq hhalf hnoiseBits hdgs
  exact isPPTOn_bddFromLWE hq hm hinp hsamp hW

/-- Finite-parameter dual-lattice `BDD` recovery bound for `bddFromDGSAndLWE` from an approximate
centered `D_{intLattice B, r}` coordinate sampler `dgs` (error `δ_dgs`) and an all-secret rounded
search-LWE solver `W` (failure probability `≤ δ_lwe` for every `β ∈ [√alphaSq / √2, √alphaSq]`).
Recovers the exact dual-basis coordinate list `List.ofFn c₀` with probability at least
`1 - K * (δ_lwe + m * (3 * ε + (δ_dgs + (1 / 2) ^ noiseBits)))`, where
`K = dualLiftRounds (RowTable.ofMatrix B) dSq`. -/
theorem bddFromDGSAndLWE_succProb_ge {n q m noiseBits secParam : ℕ} [NeZero q] (hq : 2 ≤ q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq : ℚ) (halphaSq : 0 < alphaSq)
    {r ε δ_dgs δ_lwe : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ_dgs : 0 ≤ δ_dgs)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * r))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (dgs : ProbComp (List ℤ))
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian (intLattice B) r hr 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal δ_dgs))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ noiseBits))) ≤
      ((ProbComp.eval (bddFromDGSAndLWE q m alphaSq noiseBits dgs W
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal :=
  bddFromLWE_succProb_ge (κ := secParam) hq B hB t₀ c₀
    (fun i => (t₀ i : ℝ) - dualLatticeVec B c₀ i) dSq hr
    (Real.sqrt_pos.mpr (Rat.cast_pos.mpr halphaSq)) hε (by positivity) hη hdist hsq
    (fun i => by simp) _
    (fun t' _ => closeTo_eval_sampleRegevRounded_intLattice B hB dgs alphaSq halphaSq noiseBits
      hr hδ_dgs hdgs t')
    W hW

/-- `BDD.IsSolution` form of `bddFromDGSAndLWE_succProb_ge`: for any dual-lattice solution
`x₀ ∈ (intLattice B)*` within radius `√alphaSq * q / (√2 * r)` of `t₀` and squared distance at most
`dSq`, the decoded vector `dualLatticeVec B (fun j => raw.getD j.val 0)` equals `x₀` and satisfies
`BDD.IsSolution` with probability at least
`1 - K * (δ_lwe + m * (3 * ε + (δ_dgs + (1 / 2) ^ noiseBits)))`. -/
theorem bddFromDGSAndLWE_isSolution_prob_ge {n q m noiseBits secParam : ℕ} [NeZero q] (hq : 2 ≤ q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (dSq alphaSq : ℚ) (halphaSq : 0 < alphaSq)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {r ε δ_dgs δ_lwe : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ_dgs : 0 ≤ δ_dgs)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (hx₀ : BDD.IsSolution
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
      (Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * r))
      (WithLp.toLp 2 fun i => (t₀ i : ℝ)) x₀)
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - x₀‖ ^ 2 ≤ (dSq : ℝ))
    (dgs : ProbComp (List ℤ))
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian (intLattice B) r hr 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal δ_dgs))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let Ldual :=
      LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ noiseBits))) ≤
      ((ProbComp.eval (bddFromDGSAndLWE q m alphaSq noiseBits dgs W
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {raw | dualLatticeVec B (fun j => raw.getD j.val 0) = x₀ ∧
          BDD.IsSolution Ldual (Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * r))
            (WithLp.toLp 2 fun i => (t₀ i : ℝ))
            (dualLatticeVec B (fun j => raw.getD j.val 0))}).toReal :=
  bddFromLWE_isSolution_prob_ge (κ := secParam) hq B hB t₀ dSq hr
    (Real.sqrt_pos.mpr (Rat.cast_pos.mpr halphaSq)) hε (by positivity) hη hx₀ hsq _
    (fun t' _ => closeTo_eval_sampleRegevRounded_intLattice B hB dgs alphaSq halphaSq noiseBits
      hr hδ_dgs hdgs t')
    W hW

/-- Uniform-secret (average-case) search-LWE corollary of `bddFromDGSAndLWE_succProb_ge`, wrapping
`W` in `rerandomizeLWESolver n q width` at an additive `n * q / 2 ^ width` error per round. -/
theorem bddFromDGSAndLWE_avgLWE_succProb_ge {n q m noiseBits width secParam : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq : ℚ) (halphaSq : 0 < alphaSq)
    {r ε δ_dgs δ_lwe : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ_dgs : 0 ≤ δ_dgs)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * r))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (dgs : ProbComp (List ℤ))
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian (intLattice B) r hr 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal δ_dgs))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)),
      1 - δ_lwe ≤ (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m => discreteLWESample q s' (roundedGaussian q β)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width +
        (m : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ noiseBits))) ≤
      ((ProbComp.eval (bddFromDGSAndLWE q m alphaSq noiseBits dgs
        (rerandomizeLWESolver n q width W)
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal :=
  bddFromDGSAndLWE_succProb_ge (secParam := secParam) hq B hB t₀ c₀ dSq alphaSq halphaSq hr hε
    hδ_dgs hη hdist hsq dgs hdgs (rerandomizeLWESolver n q width W) fun s β hβ =>
      succProb_rerandomizeLWESolver_ge s (roundedGaussian q β) W (hW β hβ)

/-! ### 2. Coordinate-Level `SampleD` Bridge and Gram–Schmidt Smoothing Bound -/

private theorem linearIndependent_intCol {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    LinearIndependent ℝ (intCol B) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul : matR B *ᵥ g = 0 := by
    funext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) hg
    simpa [matR, Matrix.mulVec, dotProduct, intCol, mul_comm] using hi
  have h0 := congrArg ((matR B)⁻¹ *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, matR_inv_mul hB, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
  exact congrFun h0

/-- Coordinate-list `CloseTo` certificate for `sampleDComp` under `SampleDInput.ofPrecision` on a
nonsingular square integer basis `B`: lifts `closeTo_eval_sampleDComp_ofPrecision` from
`intLattice B` vectors to exact `intLatticeBasis B hB` coordinate lists with no extra error. -/
theorem closeTo_eval_sampleDComp_ofPrecision_coords {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (center : List ℚ) (sSq : ℚ) (hsSq : 0 < sSq) (precBits : ℕ)
    (hs : ∀ j : Fin n,
      Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (sSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖) :
    CloseTo
      (ProbComp.eval (sampleDComp
        (SampleDInput.ofPrecision (RowTable.ofMatrix B) center sSq precBits)))
      ((discreteGaussian (intLattice B) (Real.sqrt (sSq : ℝ))
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hsSq))
          (WithLp.toLp 2 fun i => (center.getD i.val 0 : ℝ))).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ precBits)) := by
  let inp := SampleDInput.ofPrecision (RowTable.ofMatrix B) center sSq precBits
  let b := intLatticeBasis B hB
  have : DiscreteTopology (Submodule.span ℤ (Set.range
      fun j : Fin n => WithLp.toLp 2 fun i : Fin n => (B i j : ℝ))) :=
    inferInstanceAs (DiscreteTopology (intLattice B))
  have hbase := closeTo_eval_sampleDComp_ofPrecision (RowTable.ofMatrix B) center sSq precBits B
    rfl rfl (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt)
    (linearIndependent_intCol hB) hsSq hs
  let toLat : List ℤ → intLattice B := fun z =>
    ⟨∑ j : Fin n, z.getD j.val 0 • intCol B j,
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
  let toCoords : intLattice B → List ℤ := fun v => List.ofFn fun j => b.repr v j
  have hbase' : CloseTo ((ProbComp.eval (sampleDComp inp)).map toLat)
      (discreteGaussian (intLattice B) (Real.sqrt (sSq : ℝ))
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hsSq))
        (WithLp.toLp 2 fun i => (center.getD i.val 0 : ℝ)))
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ precBits)) := hbase
  have hmap := hbase'.map toCoords
  rw [PMF.map_comp] at hmap
  have hlhs : (ProbComp.eval (sampleDComp inp)).map (toCoords ∘ toLat) =
      ProbComp.eval (sampleDComp inp) := by
    refine (Cslib.Probability.PMF.map_congr_on_support _ _ id fun z hz => ?_).trans (PMF.map_id _)
    have hlen : z.length = n := length_eq_of_mem_support_sampleDComp inp hz
    have hsum : toLat z = ∑ j : Fin n, z.getD j.val 0 • b j := by
      apply Subtype.ext
      simp [toLat, b]
    refine List.ext_getElem (by simp [toCoords, hlen]) fun k _ hk₂ => ?_
    have hkz : k < z.length := hk₂
    simp [toCoords, hsum, Finsupp.single_apply, hkz]
  rwa [hlhs] at hmap

private theorem closeTo_eval_sampleDComp_zero_coords {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (rSq : ℚ) (hrSq : 0 < rSq) (precBits : ℕ)
    (hs : ∀ j : Fin n,
      Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (rSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖) :
    CloseTo
      (ProbComp.eval (sampleDComp
        (SampleDInput.ofPrecision (RowTable.ofMatrix B) (List.replicate n 0) rSq precBits)))
      ((discreteGaussian (intLattice B) (Real.sqrt (rSq : ℝ))
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ precBits)) := by
  have hc0 : (WithLp.toLp 2 fun i : Fin n => ((List.replicate n (0 : ℚ)).getD i.val 0 : ℝ)) = 0 :=
    by
    ext i
    simp [List.getD_eq_getElem?_getD]
  simpa only [hc0] using
    closeTo_eval_sampleDComp_ofPrecision_coords B hB (List.replicate n 0) rSq hrSq precBits hs

private theorem isPPTOn_sampleDComp_zero {α : Type} {encCtx : α ↪ List Bool}
    {basis : α → IntTable} {rSq : α → ℚ} {precBits : α → ℕ}
    (hbasis : ComputableInPolyTime basis encCtx IntTable.enc)
    (hrSq : ComputableInPolyTime rSq encCtx encRat)
    (hprecBits : ComputableInPolyTime precBits encCtx encUnary) :
    IsPPTOn encCtx (encList encIntBin)
      (fun a => sampleDComp
        (SampleDInput.ofPrecision (basis a) (List.replicate (basis a).numRows 0)
          (rSq a) (precBits a))) := by
  have hcenter : ComputableInPolyTime (fun a => List.replicate (basis a).numRows (0 : ℚ))
      encCtx (encList encRat) := by
    realize_ppt
  exact isPPTOn_sampleDComp.preprocess
    (SampleDInput.computableInPolyTime_ofPrecision hbasis hcenter hrSq hprecBits)

/-- Concrete strict-PPT single-sample rounded Regev sampler combining centered `sampleDComp` (at
squared Gaussian width `rSq`) with `sampleRegevRounded` (at fresh squared noise width
`alphaSq / 2`, so `α' = √alphaSq / √2`), both under unary precision parameter `precBits`. -/
noncomputable def sampleRegevFromSampleD (basis : IntTable) (q : ℕ) (alphaSq rSq : ℚ)
    (precBits : ℕ) (target : List ℚ) : ProbComp (List ℕ × ℕ) :=
  sampleRegevRounded
    (sampleDComp (SampleDInput.ofPrecision basis (List.replicate basis.numRows 0) rSq precBits))
    (RegevSamplerInput.ofPrecision basis q (alphaSq / 2) precBits target)

/-- Unconditional strict-PPT certificate for `sampleRegevFromSampleD` with binary `q`, `alphaSq`,
`rSq` and unary `precBits` (including degenerate inputs). -/
@[program_certificate]
theorem isPPTOn_sampleRegevFromSampleD {α : Type} {encCtx : α ↪ List Bool}
    {basis : α → IntTable} {q precBits : α → ℕ} {alphaSq rSq : α → ℚ}
    (hbasis : ComputableInPolyTime basis encCtx IntTable.enc)
    (hq : ComputableInPolyTime q encCtx encNat)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hrSq : ComputableInPolyTime rSq encCtx encRat)
    (hprecBits : ComputableInPolyTime precBits encCtx encUnary) :
    IsPPTOn (encProd encCtx (encList encRat)) encLWESample
      (fun p => sampleRegevFromSampleD (basis p.1) (q p.1) (alphaSq p.1) (rSq p.1)
        (precBits p.1) p.2) :=
  isPPTOn_sampleRegevRounded_ofPrecision hbasis hq
    (rat_div' halphaSq (ComputableInPolyTime.const (2 : ℚ))) hprecBits
    (isPPTOn_sampleDComp_zero hbasis hrSq hprecBits)

/-- Explicit `CloseTo` certificate for `sampleRegevFromSampleD` against `regevSampleRounded`
(mapped by `lweSampleToList`), achieving total half-`L¹` error at most `2 * (1 / 2) ^ precBits`
whenever `√(precBits + Nat.clog 2 (n + 1) + 5) ≤ √rSq / ‖b̃ⱼ‖` for every column `j`. -/
theorem closeTo_eval_sampleRegevFromSampleD {n q : ℕ} [NeZero q]
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (alphaSq rSq : ℚ) (halphaSq : 0 < alphaSq) (hrSq : 0 < rSq) (precBits : ℕ)
    (hs : ∀ j : Fin n,
      Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (rSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖)
    (t' : Fin n → ℚ) :
    CloseTo
      (ProbComp.eval (sampleRegevFromSampleD (RowTable.ofMatrix B) q alphaSq rSq precBits
        (List.ofFn t')))
      ((regevSampleRounded (intLattice B) (intLatticeBasis B hB) q (Real.sqrt (rSq : ℝ))
        (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2)
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq))
        (WithLp.toLp 2 fun i => (t' i : ℝ))).map lweSampleToList)
      (ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ precBits)) := by
  have h := closeTo_eval_sampleRegevRounded_intLattice (q := q) B hB _ alphaSq halphaSq precBits
    (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) (by positivity)
    (closeTo_eval_sampleDComp_zero_coords B hB rSq hrSq precBits hs) t'
  simpa only [sampleRegevFromSampleD, RowTable.numRows_ofMatrix, two_mul] using h

private theorem one_add_halfPow_pow_sub_one_le (n precBits : ℕ) :
    (1 + (1 / 2 : ℝ) ^ (precBits + Nat.clog 2 (n + 1) + 3)) ^ n - 1 ≤
      (1 / 2 : ℝ) ^ (precBits + 2) := by
  set c := Nat.clog 2 (n + 1)
  set ε₀ : ℝ := (1 / 2 : ℝ) ^ (precBits + c + 3)
  set x : ℝ := (n : ℝ) * ε₀
  have hx0 : 0 ≤ x := by positivity
  have hcl : (n : ℝ) ≤ (2 : ℝ) ^ c := by
    exact_mod_cast (Nat.le_succ n).trans (Nat.le_pow_clog (by decide : 1 < 2) (n + 1))
  have hcan : (2 : ℝ) ^ c * (1 / 2 : ℝ) ^ c = 1 := by
    rw [← mul_pow]
    norm_num
  have hx_le : x ≤ (1 / 2 : ℝ) ^ (precBits + 3) := calc
    x ≤ (2 : ℝ) ^ c * (1 / 2 : ℝ) ^ (precBits + c + 3) :=
      mul_le_mul_of_nonneg_right hcl (by positivity)
    _ = (1 / 2 : ℝ) ^ (precBits + 3) := by
      rw [show precBits + c + 3 = c + (precBits + 3) by omega, pow_add]
      linear_combination (1 / 2 : ℝ) ^ (precBits + 3) * hcan
  have hx_half : x ≤ 1 / 2 := hx_le.trans <|
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ precBits + 3)).trans_eq
      (pow_one _)
  have hinv : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-x)]
  have hexp_le : Real.exp x ≤ 1 + 2 * x :=
    ((le_inv_comm₀ (by linarith) (Real.exp_pos x)).mp hinv).trans <|
      (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by nlinarith)
  have hpow := (Real.one_add_pow_le_exp (x := ε₀) (by positivity) n).trans hexp_le
  have h2x : 2 * (1 / 2 : ℝ) ^ (precBits + 3) = (1 / 2 : ℝ) ^ (precBits + 2) := by
    rw [show precBits + 3 = (precBits + 2) + 1 by omega, pow_succ]
    ring
  linarith

/-- Explicit Gram–Schmidt upper bound on the smoothing parameter of `intLattice B`: whenever
`√(precBits + Nat.clog 2 (n + 1) + 5) * ‖b̃ⱼ‖ ≤ s` for every column `j` of a nonsingular
`B ∈ ℤ^{n × n}` and `0 < s`, `η_{2^{-(precBits+2)}}(intLattice B) ≤ s`. -/
theorem smoothingParameter_intLattice_halfPow_le_of_gramSchmidt {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (precBits : ℕ) {s : ℝ} (hs : 0 < s)
    (hgs : ∀ j : Fin n,
      Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) *
        ‖gramSchmidt ℝ (intCol B) j‖ ≤ s) :
    smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ (precBits + 2)) ≤ s := by
  set c := Nat.clog 2 (n + 1)
  set ε₀ : ℝ := (1 / 2 : ℝ) ^ (precBits + c + 3)
  have hε₀ : 0 < ε₀ := by positivity
  have hη1 : smoothingParameter intLatticeReal ε₀ ≤ Real.sqrt ((precBits + c + 5 : ℕ) : ℝ) :=
    (smoothingParameter_intLatticeReal_halfPow_le (precBits + c + 3)).trans_eq
      (congrArg Real.sqrt (by
        push_cast
        ring))
  have hsm : IsSmooth ε₀ s (intLattice B) :=
    IsSmooth.of_basis_gramSchmidt hε₀ hs (linearIndependent_intCol hB) fun j =>
      (mul_le_mul_of_nonneg_right hη1 (norm_nonneg _)).trans (hgs j)
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
  have hmass := hsm.2 D (spanDual_eq_dualSubmodule (intLattice B)).symm.le
  have hrk : spanRank D ≤ n :=
    (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have hpow : (1 + ε₀) ^ spanRank D ≤ (1 + ε₀) ^ n :=
    pow_le_pow_right₀ (by linarith) hrk
  refine smoothingParameter_le_of_dual_mass_le (intLattice B) hs ?_
  linarith [one_add_halfPow_pow_sub_one_le n precBits]

/-! ### 3. Concrete End-to-End `SampleD`-Backed Classical Dual-Lattice `BDD` -/

/-- Concrete finite-parameter strict-PPT classical dual-lattice `BDD` reduction from a rounded
search-LWE solver `W`, instantiating `bddFromDGSAndLWE` with the centered Klein–GPV sampler
`sampleDComp` at rational squared width `rSq` (`r = √rSq`), rational squared upper noise width
`alphaSq` (`α = √alphaSq`, fresh noise `α / √2`), and unary sampling precision `precBits`. -/
noncomputable def classicalBDDFromLWE (q m : ℕ) (alphaSq rSq : ℚ) (precBits : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (inp : BDDInput) : ProbComp (List ℤ) :=
  bddFromDGSAndLWE q m alphaSq precBits
    (sampleDComp
      (SampleDInput.ofPrecision inp.basisB (List.replicate inp.basisB.numRows 0) rSq precBits))
    W inp

/-- Unconditional strict-PPT certificate for `classicalBDDFromLWE`: given binary polytime `q`,
`alphaSq`, `rSq`, unary polytime `m`, `precBits`, polytime `inp : BDDInput`, and a strict-PPT
search-LWE solver `W`, `classicalBDDFromLWE` is unconditionally strict PPT (no external sampler
premise, and valid on degenerate inputs). -/
@[program_certificate]
theorem isPPTOn_classicalBDDFromLWE {α : Type} {encCtx : α ↪ List Bool}
    {q m precBits : α → ℕ} {alphaSq rSq : α → ℚ} {inp : α → BDDInput}
    {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hq : ComputableInPolyTime q encCtx encNat)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hrSq : ComputableInPolyTime rSq encCtx encRat)
    (hprecBits : ComputableInPolyTime precBits encCtx encUnary)
    (hinp : ComputableInPolyTime inp encCtx BDDInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn encCtx (encList encIntBin)
      (fun a => classicalBDDFromLWE (q a) (m a) (alphaSq a) (rSq a) (precBits a) (W a) (inp a)) :=
  isPPTOn_bddFromDGSAndLWE hq hm halphaSq hprecBits hinp
    (isPPTOn_sampleDComp_zero (BDDInput.enc_basisB_polyTime hinp) hrSq hprecBits) hW

/-- Concrete finite-parameter dual-lattice `BDD` recovery bound for `classicalBDDFromLWE`
(all-secret rounded search-LWE solver `W`), with explicit smoothing parameter `ε` and `SampleD`
Gram–Schmidt width condition. Recovers `List.ofFn c₀` with probability at least
`1 - K * (δ_lwe + m * (3 * ε + 2 * (1 / 2) ^ precBits))`, where
`K = dualLiftRounds (RowTable.ofMatrix B) dSq`. -/
theorem classicalBDDFromLWE_succProb_ge {n q m precBits secParam : ℕ} [NeZero q] (hq : 2 ≤ q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq rSq : ℚ)
    (halphaSq : 0 < alphaSq) (hrSq : 0 < rSq)
    {ε δ_lwe : ℝ} (hε : 0 < ε)
    (hs : ∀ j : Fin n,
      Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (rSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ Real.sqrt (rSq : ℝ))
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * Real.sqrt (rSq : ℝ)))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + 2 * (1 / 2 : ℝ) ^ precBits)) ≤
      ((ProbComp.eval (classicalBDDFromLWE q m alphaSq rSq precBits W
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal := by
  have h := bddFromDGSAndLWE_succProb_ge (noiseBits := precBits) (secParam := secParam) hq B hB
    t₀ c₀ dSq alphaSq halphaSq (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) hε (by positivity)
    hη hdist hsq _ (closeTo_eval_sampleDComp_zero_coords B hB rSq hrSq precBits hs) W hW
  simpa only [classicalBDDFromLWE, RowTable.numRows_ofMatrix, two_mul] using h

/-- `BDD.IsSolution` form of `classicalBDDFromLWE_succProb_ge`. -/
theorem classicalBDDFromLWE_isSolution_prob_ge {n q m precBits secParam : ℕ} [NeZero q] (hq : 2 ≤ q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (dSq alphaSq rSq : ℚ) (halphaSq : 0 < alphaSq) (hrSq : 0 < rSq)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ε δ_lwe : ℝ} (hε : 0 < ε)
    (hs : ∀ j : Fin n,
      Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (rSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ Real.sqrt (rSq : ℝ))
    (hx₀ : BDD.IsSolution
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
      (Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * Real.sqrt (rSq : ℝ)))
      (WithLp.toLp 2 fun i => (t₀ i : ℝ)) x₀)
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - x₀‖ ^ 2 ≤ (dSq : ℝ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let Ldual :=
      LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + 2 * (1 / 2 : ℝ) ^ precBits)) ≤
      ((ProbComp.eval (classicalBDDFromLWE q m alphaSq rSq precBits W
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {raw | dualLatticeVec B (fun j => raw.getD j.val 0) = x₀ ∧
          BDD.IsSolution Ldual
            (Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * Real.sqrt (rSq : ℝ)))
            (WithLp.toLp 2 fun i => (t₀ i : ℝ))
            (dualLatticeVec B (fun j => raw.getD j.val 0))}).toReal := by
  have h := bddFromDGSAndLWE_isSolution_prob_ge (noiseBits := precBits) (secParam := secParam) hq
    B hB t₀ dSq alphaSq halphaSq (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) hε (by positivity)
    hη hx₀ hsq _ (closeTo_eval_sampleDComp_zero_coords B hB rSq hrSq precBits hs) W hW
  simpa only [classicalBDDFromLWE, RowTable.numRows_ofMatrix, two_mul] using h

/-- Uniform-secret (average-case) search-LWE corollary of `classicalBDDFromLWE_succProb_ge` for
arbitrary modulus `q ≥ 2`, wrapping `W` in `rerandomizeLWESolver n q width`. -/
theorem classicalBDDFromLWE_avgLWE_succProb_ge {n q m precBits width secParam : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq rSq : ℚ)
    (halphaSq : 0 < alphaSq) (hrSq : 0 < rSq)
    {ε δ_lwe : ℝ} (hε : 0 < ε)
    (hs : ∀ j : Fin n,
      Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (rSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ Real.sqrt (rSq : ℝ))
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * Real.sqrt (rSq : ℝ)))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)),
      1 - δ_lwe ≤ (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m => discreteLWESample q s' (roundedGaussian q β)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width +
        (m : ℝ) * (3 * ε + 2 * (1 / 2 : ℝ) ^ precBits)) ≤
      ((ProbComp.eval (classicalBDDFromLWE q m alphaSq rSq precBits
        (rerandomizeLWESolver n q width W)
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal :=
  classicalBDDFromLWE_succProb_ge (secParam := secParam) hq B hB t₀ c₀ dSq alphaSq rSq halphaSq
    hrSq hε hs hη hdist hsq (rerandomizeLWESolver n q width W) fun s β hβ =>
      succProb_rerandomizeLWESolver_ge s (roundedGaussian q β) W (hW β hβ)

/-- Prime-modulus `PrimeLWE.searchGame` corollary of `classicalBDDFromLWE_avgLWE_succProb_ge`,
adapting a word-level solver `W : List Bool → ProbComp (List Bool)` via `wordSolverToListSolver`
and `rerandomizeLWESolver`. -/
theorem classicalBDDFromLWE_primeLWE_succProb_ge {n q m precBits width secParam : ℕ}
    [Fact (Nat.Prime q)] (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq rSq : ℚ)
    (halphaSq : 0 < alphaSq) (hrSq : 0 < rSq)
    {ε δ_lwe : ℝ} (hε : 0 < ε)
    (hs : ∀ j : Fin n,
      Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (rSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ Real.sqrt (rSq : ℝ))
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * Real.sqrt (rSq : ℝ)))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (W : List Bool → ProbComp (List Bool))
    (hW : ∀ β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)),
      1 - δ_lwe ≤
        (Game.succProbability (PrimeLWE.searchGame n m q (roundedGaussian q β) W) : ℝ)) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width +
        (m : ℝ) * (3 * ε + 2 * (1 / 2 : ℝ) ^ precBits)) ≤
      ((ProbComp.eval (classicalBDDFromLWE q m alphaSq rSq precBits
        (rerandomizeLWESolver n q width (wordSolverToListSolver q W))
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal :=
  classicalBDDFromLWE_avgLWE_succProb_ge (secParam := secParam) (Nat.Prime.two_le Fact.out) B hB
    t₀ c₀ dSq alphaSq rSq halphaSq hrSq hε hs hη hdist hsq (wordSolverToListSolver q W)
    fun β hβ => (hW β hβ).trans
      (succProb_wordSolverToListSolver_ge_primeSearchGame (roundedGaussian q β) W)

/-- Single-width Gram–Schmidt corollary of `classicalBDDFromLWE_succProb_ge`: when
`√2 * q * √(precBits + Nat.clog 2 (n + 1) + 5) * ‖b̃ⱼ‖ ≤ √rSq` for every column `j`, both the
`SampleD` width condition and the `smoothingParameter` condition (at `ε = (1 / 2) ^ (precBits + 2)`)
hold automatically, yielding recovery probability at least
`1 - K * (δ_lwe + m * (3 * (1 / 2) ^ precBits))`. -/
theorem classicalBDDFromLWE_succProb_ge_of_gramSchmidt {n q m precBits secParam : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq rSq : ℚ)
    (halphaSq : 0 < alphaSq) (hrSq : 0 < rSq) {δ_lwe : ℝ}
    (hgs : ∀ j : Fin n,
      Real.sqrt 2 * (q : ℝ) * Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) *
        ‖gramSchmidt ℝ (intCol B) j‖ ≤ Real.sqrt (rSq : ℝ))
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * Real.sqrt (rSq : ℝ)))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * (1 / 2 : ℝ) ^ precBits)) ≤
      ((ProbComp.eval (classicalBDDFromLWE q m alphaSq rSq precBits W
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal := by
  have hr : 0 < Real.sqrt (rSq : ℝ) := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hfac_ge : (1 : ℝ) ≤ Real.sqrt 2 * (q : ℝ) := by nlinarith
  have hfac_pos : (0 : ℝ) < Real.sqrt 2 * (q : ℝ) := by linarith
  have hs : ∀ j : Fin n,
      Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (rSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖ := fun j => by
    have hgn : 0 < ‖gramSchmidt ℝ (intCol B) j‖ :=
      norm_pos_iff.mpr (gramSchmidt_ne_zero j (linearIndependent_intCol hB))
    rw [le_div_iff₀ hgn]
    have hle := hgs j
    nlinarith [mul_nonneg (Real.sqrt_nonneg ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ)) hgn.le]
  have hη : Real.sqrt 2 * (q : ℝ) *
      smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ (precBits + 2)) ≤ Real.sqrt (rSq : ℝ) := by
    have hsm := smoothingParameter_intLattice_halfPow_le_of_gramSchmidt B hB precBits
      (div_pos hr hfac_pos) fun j => (le_div_iff₀ hfac_pos).mpr (by linarith [hgs j])
    have := (le_div_iff₀ hfac_pos).mp hsm
    linarith
  have hprob := classicalBDDFromLWE_succProb_ge (secParam := secParam) hq B hB t₀ c₀ dSq alphaSq
    rSq halphaSq hrSq (by positivity) hs hη hdist hsq W hW
  have herr : 3 * (1 / 2 : ℝ) ^ (precBits + 2) + 2 * (1 / 2 : ℝ) ^ precBits ≤
      3 * (1 / 2 : ℝ) ^ precBits := by
    rw [pow_add]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) precBits]
  have hK : (0 : ℝ) ≤ (dualLiftRounds (RowTable.ofMatrix B) dSq : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  refine le_trans ?_ hprob
  nlinarith [mul_le_mul_of_nonneg_left herr hm]

/-- Uniform-secret (average-case) single-width Gram–Schmidt corollary of
`classicalBDDFromLWE_succProb_ge_of_gramSchmidt`, wrapping `W` in
`rerandomizeLWESolver n q width`. -/
theorem classicalBDDFromLWE_avgLWE_succProb_ge_of_gramSchmidt {n q m precBits width secParam : ℕ}
    [NeZero q] (hq : 2 ≤ q) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq rSq : ℚ)
    (halphaSq : 0 < alphaSq) (hrSq : 0 < rSq) {δ_lwe : ℝ}
    (hgs : ∀ j : Fin n,
      Real.sqrt 2 * (q : ℝ) * Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) *
        ‖gramSchmidt ℝ (intCol B) j‖ ≤ Real.sqrt (rSq : ℝ))
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * Real.sqrt (rSq : ℝ)))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)),
      1 - δ_lwe ≤ (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m => discreteLWESample q s' (roundedGaussian q β)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width +
        (m : ℝ) * (3 * (1 / 2 : ℝ) ^ precBits)) ≤
      ((ProbComp.eval (classicalBDDFromLWE q m alphaSq rSq precBits
        (rerandomizeLWESolver n q width W)
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal :=
  classicalBDDFromLWE_succProb_ge_of_gramSchmidt (secParam := secParam) hq B hB t₀ c₀ dSq alphaSq
    rSq halphaSq hrSq hgs hdist hsq (rerandomizeLWESolver n q width W) fun s β hβ =>
      succProb_rerandomizeLWESolver_ge s (roundedGaussian q β) W (hW β hβ)

end Cslib.Crypto

end

/-! ### 4. Unconditional Non-Vacuity Witnesses -/

section Witnesses

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open InnerProductSpace ProbabilityTheory Turing.MultiTapeTM ZLattice
open scoped ENNReal _root_.Matrix

private lemma twoZ_gs_norm :
    ∀ j : Fin 1, ‖gramSchmidt ℝ (intCol !![(2 : ℤ)]) j‖ = 2 := by
  intro j
  rw [Fin.eq_zero j, show (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ from rfl,
    Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mk_zero ℝ _ Nat.zero_lt_one,
    EuclideanSpace.norm_eq]
  simp [intCol]

private lemma twoZ_gs_width_ok :
    ∀ j : Fin 1,
      Real.sqrt 2 * ((2 : ℕ) : ℝ) *
        Real.sqrt ((10 + Nat.clog 2 (1 + 1) + 5 : ℕ) : ℝ) *
        ‖gramSchmidt ℝ (intCol !![(2 : ℤ)]) j‖ ≤ Real.sqrt ((576 : ℚ) : ℝ) := by
  intro j
  have hclog : Nat.clog 2 2 = 1 := by decide
  have h16 : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h576 : Real.sqrt ((576 : ℚ) : ℝ) = 24 := by
    rw [show ((576 : ℚ) : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [twoZ_gs_norm j, show 1 + 1 = 2 from rfl, hclog, show 10 + 1 + 5 = 16 from rfl, h16, h576]
  cast_linarith

-- Unconditional `sampleRegevFromSampleD` closeness (`≤ 1 / 512 < 1`) and Gram–Schmidt smoothing
-- witness on the non-unimodular lattice `2ℤ` (`B = !![2]`, `q = 2`, `r = 24`, `α = 1 / 16`).
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    ∃ hB : B.det ≠ 0,
      CloseTo
        (ProbComp.eval (sampleRegevFromSampleD (RowTable.ofMatrix B) 2 (1 / 256) 576 10
          [-(599 / 400)]))
        ((regevSampleRounded (intLattice B) (intLatticeBasis B hB) 2 24
          ((1 / 16 : ℝ) / Real.sqrt 2) (by norm_num)
          (WithLp.toLp 2 fun _ : Fin 1 => (-(599 / 400 : ℚ) : ℝ))).map lweSampleToList)
        (ENNReal.ofReal (1 / 512)) ∧
      Real.sqrt 2 * 2 * smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ 12) ≤ 24 := by
  intro B
  have hB : B.det ≠ 0 := by decide
  have hclog : Nat.clog 2 2 = 1 := by decide
  have h576 : Real.sqrt ((576 : ℚ) : ℝ) = 24 := by
    rw [show ((576 : ℚ) : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h256 : Real.sqrt ((1 / 256 : ℚ) : ℝ) = 1 / 16 := by
    rw [show ((1 / 256 : ℚ) : ℝ) = (1 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h16 : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hB, ?_, ?_⟩
  · have hc := closeTo_eval_sampleRegevFromSampleD (q := 2) B hB (1 / 256) 576
      (by norm_num) (by norm_num) 10 (fun j => by
        rw [twoZ_gs_norm j, show 1 + 1 = 2 from rfl, hclog, show 10 + 1 + 5 = 16 from rfl, h16,
          h576]
        norm_num) (fun _ => -(599 / 400))
    have herr : (2 : ℝ) * (1 / 2 : ℝ) ^ 10 = 1 / 512 := by norm_num
    simpa only [List.ofFn_succ, List.ofFn_zero, h576, h256, herr, Rat.cast_neg] using hc
  · have hfac : (0 : ℝ) < Real.sqrt 2 * 2 := by positivity
    have hsm := smoothingParameter_intLattice_halfPow_le_of_gramSchmidt B hB 10
      (s := 24 / (Real.sqrt 2 * 2)) (by positivity) fun j => by
        rw [le_div_iff₀ hfac]
        have hw := twoZ_gs_width_ok j
        rw [h576, Nat.cast_ofNat] at hw
        linarith
    have := (le_div_iff₀ hfac).mp hsm
    linarith

-- Unconditional strict-PPT witness for `classicalBDDFromLWE` composed with `rerandomizeLWESolver`
-- and a concrete constant solver `W _ = pure [0]` (plus an input-reading `wordSolverToListSolver`).
private example :
    IsPPTOn BDDInput.enc (encList encIntBin)
      (fun inp => classicalBDDFromLWE 2 1 (1 / 256) 576 10
        (rerandomizeLWESolver 1 2 8 (fun _ => pure [0])) inp) ∧
    IsPPTOn BDDInput.enc (encList encIntBin)
      (fun inp => classicalBDDFromLWE 5 3 (1 / 256) 576 10
        (rerandomizeLWESolver 1 5 4 (wordSolverToListSolver 5 (fun w => pure (w.take 4)))) inp) :=
    by
  constructor
  · have hW : IsPPTOn (encProd BDDInput.enc encLWESamples) (encList encIntBin)
        (fun _ => pure [0]) := (ComputableInPolyTime.const ([0] : List ℤ)).isPPTOn
    have hrerand := isPPTOn_rerandomizeLWESolver (W := fun _ _ => pure [0])
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 8)
      hW
    exact isPPTOn_classicalBDDFromLWE (W := fun _ => rerandomizeLWESolver 1 2 8 (fun _ => pure [0]))
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const (1 / 256 : ℚ)) (ComputableInPolyTime.const (576 : ℚ))
      (ComputableInPolyTime.const 10) (ComputableInPolyTime.id' (encIn := BDDInput.enc)) hrerand
  · have hword : IsPPTOn (encProd BDDInput.enc encBits) encBits
        (fun p => pure (p.2.take 4)) :=
      (by realize_ppt : ComputableInPolyTime
        (fun p : BDDInput × List Bool => p.2.take 4)
        (encProd BDDInput.enc encBits) encBits).isPPTOn
    have hlist := isPPTOn_wordSolverToListSolver (W := fun _ w => pure (w.take 4))
      (ComputableInPolyTime.const 5) hword
    have hrerand := isPPTOn_rerandomizeLWESolver
      (W := fun _ => wordSolverToListSolver 5 (fun w => pure (w.take 4)))
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 4)
      hlist
    exact isPPTOn_classicalBDDFromLWE
      (W := fun _ => rerandomizeLWESolver 1 5 4
        (wordSolverToListSolver 5 (fun w => pure (w.take 4))))
      (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.const (1 / 256 : ℚ)) (ComputableInPolyTime.const (576 : ℚ))
      (ComputableInPolyTime.const 10) (ComputableInPolyTime.id' (encIn := BDDInput.enc)) hrerand

-- Unconditional strictly-positive recovery-bound witness for `classicalBDDFromLWE` on `B = !![2]`,
-- `q = 2`, `m = 1`, `c₀ = ![-3]`, `t₀ = ![-(599 / 400)]` using the constant solver `W _ = pure [0]`
-- (`δ_lwe = 1 / 2` on a uniform secret), demonstrating joint satisfiability of all hypotheses.
private example :
    (2 / 5 : ℝ) ≤
      ((ProbComp.eval (classicalBDDFromLWE 2 1 (1 / 256) 576 10
        (rerandomizeLWESolver 1 2 8 (fun _ => pure [0]))
        ⟨0, RowTable.ofMatrix !![(2 : ℤ)], [-(599 / 400)], 1 / 160000⟩)).toOuterMeasure
        {[-3]}).toReal := by
  let W : List (List ℕ × ℕ) → ProbComp (List ℤ) := fun _ => pure [0]
  let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
  let t₀ : Fin 1 → ℚ := ![-(599 / 400)]
  let c₀ : Fin 1 → ℤ := ![-3]
  have hB : B.det ≠ 0 := by decide
  have h576 : Real.sqrt ((576 : ℚ) : ℝ) = 24 := by
    rw [show ((576 : ℚ) : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h256 : Real.sqrt ((1 / 256 : ℚ) : ℝ) = 1 / 16 := by
    rw [show ((1 / 256 : ℚ) : ℝ) = (1 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hnorm : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ = 1 / 400 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, dualLatticeVec, B, t₀, c₀, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, matR, Matrix.map_apply, Matrix.inv_def,
      Matrix.adjugate_fin_one, Matrix.det_fin_one]
    norm_num
    rw [show (160000 : ℝ) = 400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt ((1 / 256 : ℚ) : ℝ) * ((2 : ℕ) : ℝ) /
        (Real.sqrt 2 * Real.sqrt ((576 : ℚ) : ℝ)) := by
    rw [hnorm, h256, h576, le_div_iff₀ (by positivity)]
    push_cast
    linarith
  have hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤
      ((1 / 160000 : ℚ) : ℝ) := by
    rw [hnorm]
    norm_num
  have hW_succ : ∀ β ∈ Set.Icc (Real.sqrt ((1 / 256 : ℚ) : ℝ) / Real.sqrt 2)
      (Real.sqrt ((1 / 256 : ℚ) : ℝ)),
      1 - (1 / 2 : ℝ) ≤ (((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun s' =>
        (PMF.pi fun _ : Fin 1 => discreteLWESample 2 s' (roundedGaussian 2 β)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s' j)) true).toReal := by
    intro β _
    have hge : PMF.uniformOfFintype (Fin 1 → ZMod 2) 0 ≤
        ((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun s' =>
          (PMF.pi fun _ : Fin 1 => discreteLWESample 2 s' (roundedGaussian 2 β)).bind fun X =>
            (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
              decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s' j)) true := by
      rw [PMF.bind_apply]
      refine le_trans ?_ (le_tsum _ (0 : Fin 1 → ZMod 2))
      simp [W, PMF.bind_const]
    have htr := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hge
    have hu : (PMF.uniformOfFintype (Fin 1 → ZMod 2) 0).toReal = 1 / 2 := by
      simp [PMF.uniformOfFintype_apply]
    linarith
  have hK : dualLiftRounds (RowTable.ofMatrix B) (1 / 160000) = 1 := by
    have hfrob : intTableFrobSq (RowTable.ofMatrix B) = 4 := by decide
    rw [dualLiftRounds, hfrob]
    norm_num
  have hprob := classicalBDDFromLWE_avgLWE_succProb_ge_of_gramSchmidt (q := 2) (m := 1)
    (precBits := 10) (width := 8) (secParam := 0) le_rfl B hB t₀ c₀ (1 / 160000) (1 / 256) 576
    (by norm_num) (by norm_num) twoZ_gs_width_ok hdist hsq W hW_succ
  have htL : List.ofFn t₀ = [-(599 / 400)] := by simp [t₀, List.ofFn_succ]
  have hcL : List.ofFn c₀ = [-3] := by simp [c₀, List.ofFn_succ]
  rw [htL, hcL, hK] at hprob
  norm_num at hprob ⊢
  linarith

end Witnesses
