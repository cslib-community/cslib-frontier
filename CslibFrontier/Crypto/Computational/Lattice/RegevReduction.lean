/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPHard
public import CslibFrontier.Crypto.Computational.Lattice.RegevParams

import CslibFrontier.Crypto.Computational.Lattice.PrimalBDDFromDual
import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSFromLWE
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite-Parameter Hybrid-QPT `SIVP`, Primal `BDD`, and `GapSVP` from Rounded Search-LWE

Finite-parameter classical interval-width building block toward `#23186` (background: [Regev2009]),
using the smoothing parameter of [MicciancioRegev2007], the repository's `SIVPFromDGS` and
fine-grid `GapSVPFromBDD` reductions, `3/4`-LLL preprocessing of [LenstraLenstraLovasz1982], and
the Klein-GPV initial sampler of [GentryPeikertVaikuntanathan2008]. This module is **not**
registered in `CslibFrontierResults/` as a `[Regev2009]` endpoint: its superseded asymptotic
interval-width stand-ins have been removed in favor of the single-width post-quantum reductions in
`RegevSingleWidth`, `RegevQuantumOracleReduction`, `RegevDecisionLWE`, `RegevQuantumDecisionLWE`,
and the rank-indexed `[Regev2009]` headlines in `Regev2009Headlines`.

It composes the iterative quantum discrete Gaussian sampler (`quantumDGSFromLWE`,
`quantumDGSCoordsFromLWE`), the `PMF`-general unknown-`λ_n` dyadic grid reduction
(`sivpGridPMFOfDGS`), the `PMF`-general fine-grid `GapSVP` test (`gapSVPOfBDDPMF`), the pool-fed
dual-lattice `BDD` solver (`bddFromPoolAndLWE`), the shared LLL-reduced scaled-dual bridge
(`PrimalBDDFromDual`), and secret rerandomization (`rerandomizeLWESolver`).

## Construction and basis-independent error accounting

1. **LLL preprocessing eliminates basis-size dependence in the `DGS` error.** Running
   `quantumDGSFromLWE` or `quantumDGSCoordsFromLWE` on `M' = lllColsMatrix M` preserves
   `intLattice M' = intLattice M` while bounding `dualLiftRounds` at `maxDualDistSq` by
   `K = 2 * n - 1` (via dual transference and `two_mul_scaledDualRadius_lt_minimum`) and bounding
   the schedule halving count `stepCount` by `S = 4 * n + Nat.clog 2 (precBits + 1) + 1`. The
   resulting bound `regevLLLDGSError` is completely independent of `‖M‖`, `|det M|`, `q`,
   `alphaSq`, and `targetWidthSq`, so the worst-case guarantees hold for **all** nonsingular
   integer bases `B` with no entry-size restriction.
2. **Finite-parameter `SIVP` (`regevSIVPFromLWE`).** Preprocesses `B` with `lllIntTableCols`,
   sets `scaleSq = ⌈4 * n / alphaSq⌉₊`, and runs `sivpGridPMFOfDGS` with `quantumDGSFromLWE` and
   grid length `sivpGridLen scaleSq invEps B'`. Because `sivpGridPMFOfDGS` verifies every candidate
   basis and incurs no union-bound loss in `gridLen`, only the single bracketed width counts. The
   inverse smoothing parameter `invEps` is a general **binary** (`encNat`) argument: constant
   values such as `invEps = 10` are admitted, while in `QuantumDGSInput.stepError` the smoothing
   parameter `ε ≥ 1 / invEps` enters under `√(2 * K * (δ_lwe + m * (3 * ε + 2 ^ (-noiseBits))))`
   (so `ε = 1 / 10` already gives `regevLLLDGSError > 1` at `n = 2, m = 1`, witnessed below).
3. **Finite-parameter `GapSVP` (`regevPrimalBDDFromLWE`, `regevGapSVPFromLWE`).** Maps a primal
   `BDD` query `(κ, B, t, d'²)` to `D' = LLL(scaledDualBasis B)` at radius-matched squared width
   `r² = (det B)² * alphaSq * q² / (2 * d'²)`, draws `bddPoolSize` independent coordinate samples
   from `quantumDGSCoordsFromLWE`, feeds them to `bddFromPoolAndLWE`, and pulls coordinates back to
   `intLattice B`. Under `2 * √n ≤ √alphaSq * q`, the `BDD` smoothing condition
   `√2 * q * η_ε(intLattice D') ≤ r` automatically implies the `DGS` smoothing condition
   `2 * √n / √alphaSq * η_ε(intLattice D') ≤ r`.

## Scope and model boundaries

* **Finite-parameter classical interval-width step:** `regevSIVPFromLWE`, `regevPrimalBDDFromLWE`,
  and `regevGapSVPFromLWE` are `noncomputable` `PMF` laws certified by `IsHybridQPTOn`, assuming a
  classical strict-PPT (`IsPPTOn`) rounded-Gaussian search-LWE solver succeeding across the width
  interval `β ∈ [√alphaSq / √2, √alphaSq]`. For the single-width, `1 / poly`-success, post-quantum
  search and decision LWE reductions and `[Regev2009]` headlines, see `RegevSingleWidth`,
  `RegevQuantumOracleReduction`, `RegevQuantumDecisionLWE`, and `Regev2009Headlines`.
* **Finite-parameter non-vacuity:** Inline witnesses below cover `IsHybridQPTOn`, `n = 0`, and the
  `ε = 1 / 10` error boundary; an unconditional `n = 9` concrete-solver witness achieving `> 9 / 10`
  for `SIVP` and `GapSVP` NO and `≥ 3 / 4` for `GapSVP` YES lives in
  `CslibFrontierTests.Crypto.BDDFromLWE`.

## Main definitions

* `Cslib.Crypto.regevSIVPFromLWE`: finite-parameter hybrid-QPT `SIVP` reduction from rounded
  search-LWE.
* `Cslib.Crypto.regevPrimalBDDFromLWE`: finite-parameter hybrid-QPT primal-lattice `BDD` reduction
  from rounded search-LWE via the LLL-reduced scaled dual basis.
* `Cslib.Crypto.regevGapSVPFromLWE`: finite-parameter hybrid-QPT `GapSVP` reduction composing
  `gapSVPOfBDDPMF` with `regevPrimalBDDFromLWE`.

## Main results

* `Cslib.Crypto.isHybridQPTOn_regevSIVPFromLWE`,
  `Cslib.Crypto.regevSIVPFromLWE_isSolution_prob_ge`,
  `Cslib.Crypto.regevSIVPFromLWE_isSolution_prob_ge_avgLWE`: `IsHybridQPTOn` certificate and
  finite-parameter all-secret / uniform-secret `SIVP` success bounds.
* `Cslib.Crypto.isHybridQPTOn_regevPrimalBDDFromLWE`,
  `Cslib.Crypto.regevPrimalBDDFromLWE_of_numRows_eq_zero`,
  `Cslib.Crypto.regevPrimalBDDFromLWE_isSolution_prob_ge`: `IsHybridQPTOn` certificate, empty-basis
  boundary, and finite-parameter primal `BDD` recovery bound.
* `Cslib.Crypto.isHybridQPTOn_regevGapSVPFromLWE`,
  `Cslib.Crypto.regevGapSVPFromLWE_yes_prob_ge`,
  `Cslib.Crypto.regevGapSVPFromLWE_no_prob_ge`,
  `Cslib.Crypto.regevGapSVPFromLWE_no_prob_ge_avgLWE`: `IsHybridQPTOn` certificate, unconditional
  YES soundness, and finite-parameter all-secret / uniform-secret NO completeness.

## References

Cited only as general background (internal section, theorem, and page locators were not separately
audited against the primary PDFs and are omitted):

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008]
* [A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982]
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]

Builds on in-repo modules by Phillipp Schoppmann (`RegevParams`, `PrimalBDDFromDual`,
`QuantumDGSFromLWE`), Abdulrahman Diaa (`GapSVPHard`), and Josha Dekker, Devon Tuma, Kexing Ying,
and Renfei Zhou (`Probability/PMF/Event`, adapted in part from the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto.LLL Cslib.Crypto.SIS.MR07
open Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp Cslib.Quantum
open Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal Real _root_.Matrix RealInnerProductSpace
open scoped BDDInput DGSInput GapSVPInput GIVPInput IntTable QuantumDGSInput

/-! ### 1. Finite-Parameter Hybrid-QPT `SIVP` from Rounded Search-LWE -/

/-- Finite-parameter hybrid-QPT `SIVP` reduction from a classical strict-PPT rounded search-LWE
solver `W` (finite-parameter building block; see `Regev2009Headlines` for the asymptotic
single-width post-quantum headlines). Applies `3/4`-LLL column reduction
`basisRed = lllIntTableCols inp.basisB`, sets
`scaleSq = ⌈4 * basisRed.numRows / P.alphaSq inp.secParam⌉₊`, and runs `sivpGridPMFOfDGS` with
`quantumDGSFromLWE` over the dyadic grid of length `sivpGridLen scaleSq invEps basisRed` and
`blockCount` blocks of `n` samples per width. -/
noncomputable def regevSIVPFromLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (invEps blockCount : ℕ) (inp : GIVPInput) : PMF IntTable :=
  regevSIVPFromDGS P.alphaSq
    (quantumDGSFromLWE (computableInPolyTime_regevDGSCfg hP) (isPPTOn_regevDGSSolver hW))
    invEps blockCount inp

/-- Unconditional `IsHybridQPTOn` certificate for `regevSIVPFromLWE` given a binary-polytime
inverse smoothing schedule `invEps` and a unary-polytime `blockCount` (valid on all `GIVPInput`s,
including `n = 0`, singular bases, and zero parameters). -/
theorem isHybridQPTOn_regevSIVPFromLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    {invEps blockCount : ℕ → ℕ}
    (hinvEps : ComputableInPolyTime invEps encUnary encNat)
    (hblockCount : ComputableInPolyTime blockCount encUnary encUnary) :
    IsHybridQPTOn GIVPInput.enc IntTable.enc
      (fun inp => regevSIVPFromLWE P hP hW (invEps inp.secParam) (blockCount inp.secParam) inp) :=
  isHybridQPTOn_regevSIVPFromDGS hP.alphaSq
    (isHybridQPTOn_quantumDGSFromLWE (computableInPolyTime_regevDGSCfg hP)
      (isPPTOn_regevDGSSolver hW)) hinvEps hblockCount

private theorem half_le_lweFailProb_of_m_eq_zero {n q m : ℕ} [NeZero q] (hn : 1 ≤ n)
    (hq : 2 ≤ q) (hm : m = 0) (alphaSq : ℚ) {δ_lwe : ℝ}
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (√(alphaSq : ℝ) / √2) √(alphaSq : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    1 / 2 ≤ δ_lwe := by
  subst hm
  have hmem : √(alphaSq : ℝ) ∈ Set.Icc (√(alphaSq : ℝ) / √2) √(alphaSq : ℝ) :=
    ⟨div_le_self (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr (by norm_num)), le_rfl⟩
  let E₀ : Set (List ℤ) := {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = 0}
  let E₁ : Set (List ℤ) := {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = 1}
  have h0 : 1 - δ_lwe ≤ ((ProbComp.eval (W [])).toOuterMeasure E₀).toReal := by
    simpa only [List.ofFn_zero, PMF.bind_const, Pi.zero_apply] using hW 0 √(alphaSq : ℝ) hmem
  have h1 : 1 - δ_lwe ≤ ((ProbComp.eval (W [])).toOuterMeasure E₁).toReal := by
    simpa only [List.ofFn_zero, PMF.bind_const] using hW (fun _ => 1) √(alphaSq : ℝ) hmem
  have : Fact (1 < q) := ⟨hq⟩
  have hsub : E₀ ⊆ E₁ᶜ := fun _ ha hb => one_ne_zero ((hb ⟨0, hn⟩).symm.trans (ha ⟨0, hn⟩))
  linarith [h0, h1, PMF.toOuterMeasure_toReal_mono (ProbComp.eval (W [])) hsub,
    PMF.toOuterMeasure_toReal_add_compl (ProbComp.eval (W [])) E₁]

private theorem regevSIVP_lhs_nonpos_of_gt_tenth {n m noiseBits precBits invStepEps blockCount : ℕ}
    (hn : 1 ≤ n) {scaleSq : ℕ} {ε δ_lwe : ℝ} (hε_gt : 1 / 10 < ε) (hδlwe0 : 0 ≤ δ_lwe)
    (hm0 : m = 0 → 1 / 2 ≤ δ_lwe) :
    1 - ((n : ℝ) * ((1 + ε) / √(scaleSq : ℝ)) ^ blockCount
        + ((blockCount * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
        + ((blockCount * n : ℕ) : ℝ) *
          regevLLLDGSError n m noiseBits precBits invStepEps ε δ_lwe) ≤ 0 := by
  rcases Nat.eq_zero_or_pos blockCount with rfl | hbc
  · simp only [pow_zero, mul_one, zero_mul, Nat.cast_zero, add_zero]
    linarith [(Nat.one_le_cast (α := ℝ)).mpr hn]
  have hK1 : (1 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hδ1 : 1 ≤ regevLLLDGSError n m noiseBits precBits invStepEps ε δ_lwe := by
    dsimp only [regevLLLDGSError]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [mul_zero, Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul]
      have hsq : (1 : ℝ) ≤ √2 * √(((2 * n - 1 : ℕ) : ℝ) * δ_lwe) :=
        (Real.sqrt_mul zero_le_two _).symm ▸ Real.one_le_sqrt.mpr (by nlinarith [hm0 rfl])
      linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) (max 1 invStepEps)),
        Real.exp_pos (-4 * (n : ℝ))]
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      have hinner : (3 / 10 : ℝ) ≤ δ_lwe + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits) := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) noiseBits]
      have hsq : (1 / 2 : ℝ) ≤ √2 * √(((2 * n - 1 : ℕ) : ℝ) *
          (δ_lwe + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits))) :=
        (Real.sqrt_mul zero_le_two _).symm ▸ Real.le_sqrt_of_sq_le (by nlinarith)
      have hSN : (2 : ℝ) ≤
          (((4 * n + Nat.clog 2 (precBits + 1) + 1) * ((2 * n - 1) * m) + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by nlinarith [Nat.mul_pos (by omega : 0 < 2 * n - 1) hm])
      nlinarith [show (0 : ℝ) ≤ (((2 * n - 1) * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ precBits by positivity,
        show (0 : ℝ) ≤ 1 / ((max 1 invStepEps : ℕ) : ℝ) + 8 * Real.exp (-4 * (n : ℝ)) by positivity]
  have hbn : (1 : ℝ) ≤ ((blockCount * n : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hbc hn)
  have h1 : (0 : ℝ) ≤ (n : ℝ) * ((1 + ε) / √(scaleSq : ℝ)) ^ blockCount :=
    mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg (scaleSq : ℝ))) _)
  nlinarith [show (0 : ℝ) ≤ ((blockCount * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n by positivity]

/-- Concrete finite-parameter `SIVP` success-probability bound for `regevSIVPFromLWE`
(finite-parameter building block; see `Regev2009Headlines` for the asymptotic single-width
post-quantum headlines) from an all-secret rounded search-LWE solver `W κ` across
`β ∈ [√(P.alphaSq κ) / √2, √(P.alphaSq κ)]`. Holds for every nonsingular `B ∈ ℤ^{n × n}`
(including `n = 0`) with no entry-size bound on `B`. Here `invEps` is a general binary parameter
satisfying `1 ≤ invEps * ε`; at `scaleSq = ⌈4 * n / P.alphaSq κ⌉₊`, the
approximation factor is `√2 * √n * √scaleSq * √(log (2 * n * (1 + 1 / ε)) / π)`. Note that for
large `ε` (such as `ε = 1 / 10` at `n = 2, m = 1`), `regevLLLDGSError` can exceed `1`, making the
lower bound negative; choosing `invEps = poly(n, m)` keeps it close to `1`. -/
theorem regevSIVPFromLWE_isSolution_prob_ge (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (invEps blockCount κ : ℕ) [NeZero (P.q κ)] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (hαq : 2 * √(n : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    {ε δ_lwe : ℝ} (hinv : 1 ≤ (invEps : ℝ) * ε)
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / ε) / π)
    (hW_succ : ∀ (s : Fin n → ZMod (P.q κ)) (β : ℝ),
      β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (P.m κ) =>
        discreteLWESample (P.q κ) s (roundedGaussian (P.q κ) β)).bind fun X =>
        ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (P.q κ)) = s j}).toReal) :
    let scaleSq : ℕ := ⌈4 * (n : ℚ) / P.alphaSq κ⌉₊
    let δ : ℝ := regevLLLDGSError n (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε δ_lwe
    1 - ((n : ℝ) * ((1 + ε) / √(scaleSq : ℝ)) ^ blockCount
        + ((blockCount * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
        + ((blockCount * n : ℕ) : ℝ) * δ) ≤
      ((regevSIVPFromLWE P hP hW invEps blockCount ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
        {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution
            (√2 * √(n : ℝ) * √(scaleSq : ℝ) * √(Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / π))
            (intLattice B) (intColCast B U hB)}).toReal := by
  intro scaleSq δ
  let B' := lllColsMatrix B
  obtain ⟨hB'_tbl, hB'_abs, hspan, -, -⟩ := lllColsMatrix_spec hB
  have hB' : B'.det ≠ 0 := abs_ne_zero.mp (hB'_abs ▸ abs_ne_zero.mpr hB)
  have hε0 : 0 < ε := by nlinarith [Nat.cast_nonneg (α := ℝ) invEps]
  have hδ0 : 0 ≤ δ := regevLLLDGSError_nonneg _ _ _ _ _ _ _
  let S := quantumDGSFromLWE (computableInPolyTime_regevDGSCfg hP) (isPPTOn_regevDGSSolver hW)
  rw [show regevSIVPFromLWE P hP hW invEps blockCount ⟨κ, RowTable.ofMatrix B⟩ =
      sivpGridPMFOfDGS S 1 (sivpGridLen scaleSq invEps (RowTable.ofMatrix B')) blockCount
        ⟨κ, RowTable.ofMatrix B'⟩ by
    simp only [regevSIVPFromLWE, regevSIVPFromDGS_eq, ← hB'_tbl, RowTable.numRows_ofMatrix, S,
      scaleSq, B']]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show sivpGridLen scaleSq invEps (RowTable.ofMatrix B') =
        sivpGridLen 2 10 (RowTable.ofMatrix B') by simp [sivpGridLen]]
    have h0 := sivpGridPMFOfDGS_isSolution_sivp_prob_ge S 2 10 blockCount κ B' hB' le_rfl
      (by norm_num : (1 : ℝ) ≤ (10 : ℕ) * (1 / 10)) le_rfl 0 fun w hw1 _ hw_hi => by
        simp only [successiveMinimum_zero, mul_zero] at hw_hi
        linarith
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, mul_zero, add_zero, sub_zero] at h0 ⊢
    exact h0.trans (PMF.toOuterMeasure_toReal_mono _ fun _ ⟨U, hU, hsol⟩ =>
      ⟨U, hU, sivp_isSolution_of_eq hspan (intCol U) _ _ hsol⟩)
  have hα0 : 0 < P.alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge hn hαq
  by_cases hsc2 : 2 ≤ scaleSq
  · have hδlwe0 : 0 ≤ δ_lwe := lweFailProb_nonneg_of_succProb_ge (P.alphaSq κ) (W κ) hW_succ
    have hq : 2 ≤ P.q κ := two_le_q_of_two_le_ceil hαq hsc2
    by_cases hε_le : ε ≤ 1 / 10
    · have hsc_ge : 2 * √(n : ℝ) / √(P.alphaSq κ : ℝ) ≤ √(scaleSq : ℝ) :=
        (sivp_scaleSq_bounds hα0).1
      have hbase := sivpGridPMFOfDGS_isSolution_sivp_prob_ge S scaleSq invEps blockCount κ B' hB'
        hsc2 hinv hε_le δ.toNNReal fun w hw1 hw_lo _ => by
          have hw_pos : 0 < w := Rat.cast_pos.mp (Real.sqrt_pos.mp (lt_of_lt_of_le one_pos hw1))
          have ht : 2 * √(n : ℝ) / √(P.alphaSq κ : ℝ) * smoothingParameter (intLattice B') ε ≤
              √(w : ℝ) :=
            (mul_le_mul_of_nonneg_right hsc_ge (smoothingParameter_nonneg _ _)).trans hw_lo
          exact (closeTo_quantumDGSFromLWE (computableInPolyTime_regevDGSCfg hP)
            (isPPTOn_regevDGSSolver hW) ⟨κ, RowTable.ofMatrix B', w⟩ rfl hB' hq hw_pos hαq hε0
            hα_lt ht hW_succ).mono
            (ENNReal.ofReal_le_ofReal (dgsError_lll_le (inp := regevDGSCfg P
              ⟨κ, RowTable.ofMatrix B', w⟩) hB hn rfl hα0 hε0 (by linarith) hα_lt ht))
      rw [Real.coe_toNNReal δ hδ0] at hbase
      exact hbase.trans (PMF.toOuterMeasure_toReal_mono _ fun _ ⟨U, hU, hsol⟩ =>
        ⟨U, hU, sivp_isSolution_of_eq hspan (intCol U) _ _ hsol⟩)
    · exact (regevSIVP_lhs_nonpos_of_gt_tenth hn (not_le.mp hε_le) hδlwe0 fun hm0 =>
        half_le_lweFailProb_of_m_eq_zero hn hq hm0 (P.alphaSq κ) (W κ) hW_succ).trans
        ENNReal.toReal_nonneg
  · have hpow : (1 : ℝ) ≤ ((1 + ε) / √(scaleSq : ℝ)) ^ blockCount := one_le_pow₀ <| by
      rw [le_antisymm (Nat.lt_succ_iff.mp (not_le.mp hsc2)) (Nat.ceil_pos.mpr (by positivity)),
        Nat.cast_one, Real.sqrt_one, div_one]
      linarith
    exact (show _ ≤ (0 : ℝ) by
      nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hn,
        show (0 : ℝ) ≤ ((blockCount * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n by positivity,
        show (0 : ℝ) ≤ ((blockCount * n : ℕ) : ℝ) * δ by positivity]).trans ENNReal.toReal_nonneg

/-- Average-case (uniform-secret) finite-parameter `SIVP` success bound for `regevSIVPFromLWE`
(finite-parameter building block), wrapping `W j` in `rerandomizeLWESolver (n j) (P.q j) (width j)`
at an additive `n κ * P.q κ / 2 ^ width κ` increase in `δ_lwe`. -/
theorem regevSIVPFromLWE_isSolution_prob_ge_avgLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {n width : ℕ → ℕ} (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hwidth_pt : ComputableInPolyTime width encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (invEps blockCount κ : ℕ) [NeZero (P.q κ)]
    (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0)
    (hαq : 2 * √(n κ : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    {ε δ_lwe : ℝ} (hinv : 1 ≤ (invEps : ℝ) * ε)
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / ε) / π)
    (hW_succ : ∀ β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ),
      1 - δ_lwe ≤ (((PMF.uniformOfFintype (Fin (n κ) → ZMod (P.q κ))).bind fun s' =>
        (PMF.pi fun _ : Fin (P.m κ) =>
          discreteLWESample (P.q κ) s' (roundedGaussian (P.q κ) β)).bind fun X =>
          (ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (P.q κ)) = s' j)) true).toReal) :
    let scaleSq : ℕ := ⌈4 * (n κ : ℚ) / P.alphaSq κ⌉₊
    let δ : ℝ := regevLLLDGSError (n κ) (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε
      (δ_lwe + (n κ : ℝ) * (P.q κ : ℝ) / (2 : ℝ) ^ width κ)
    1 - ((n κ : ℝ) * ((1 + ε) / √(scaleSq : ℝ)) ^ blockCount
        + ((blockCount * n κ : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n κ
        + ((blockCount * n κ : ℕ) : ℝ) * δ) ≤
      ((regevSIVPFromLWE P hP (W := fun j => rerandomizeLWESolver (n j) (P.q j) (width j) (W j))
          (isPPTOn_rerandomizeLWESolver hn_pt hP.q hwidth_pt hW)
          invEps blockCount ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
        {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution
            (√2 * √(n κ : ℝ) * √(scaleSq : ℝ) * √(Real.log (2 * (n κ : ℝ) * (1 + 1 / ε)) / π))
            (intLattice B) (intColCast B U hB)}).toReal :=
  regevSIVPFromLWE_isSolution_prob_ge P hP
    (W := fun j => rerandomizeLWESolver (n j) (P.q j) (width j) (W j))
    (isPPTOn_rerandomizeLWESolver hn_pt hP.q hwidth_pt hW)
    invEps blockCount κ B hB hαq hinv hα_lt fun s β hβ =>
      succProb_rerandomizeLWESolver_ge s (roundedGaussian (P.q κ) β) (W κ) (hW_succ β hβ)

/-! ### 2. Finite-Parameter Hybrid-QPT Primal `BDD` and `GapSVP` from Rounded Search-LWE -/

/-- Finite-parameter hybrid-QPT primal-lattice `BDD` reduction from a classical strict-PPT rounded
search-LWE solver `W` (finite-parameter building block). Maps `inp` to the `3/4`-LLL-reduced
scaled dual basis `D' = LLL(B.adjugateᵀ)`, draws `bddPoolSize` independent basis-coordinate samples
from `quantumDGSCoordsFromLWE` at the radius-matched squared width
`r² = (det B)² * alphaSq * q² / (2 * distSq)`, runs `bddFromPoolAndLWE`, and pulls the recovered
dual-basis coordinates back to `ℤⁿ`. -/
noncomputable def regevPrimalBDDFromLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (inp : BDDInput) : PMF (List ℤ) :=
  regevPrimalBDDFromPool P
    (quantumDGSCoordsFromLWE (computableInPolyTime_regevDGSCfg hP) (isPPTOn_regevDGSSolver hW))
    (fun κ pool b => bddFromPoolAndLWE (P.q κ) (P.m κ) (P.alphaSq κ) (P.noiseBits κ) (W κ) pool b)
    inp

/-- Dimension-zero boundary contract: on any zero-row basis table, `regevPrimalBDDFromLWE` returns
`PMF.pure []`. -/
theorem regevPrimalBDDFromLWE_of_numRows_eq_zero (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    {inp : BDDInput} (h0 : inp.basisB.numRows = 0) :
    regevPrimalBDDFromLWE P hP hW inp = PMF.pure [] :=
  regevPrimalBDDFromPool_of_numRows_eq_zero P _ _ h0

/-- Unconditional `IsHybridQPTOn` certificate for `regevPrimalBDDFromLWE` (valid on all
`BDDInput`s, including `n = 0`, singular bases, `distSq ≤ 0`, and `q = 0`). -/
theorem isHybridQPTOn_regevPrimalBDDFromLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsHybridQPTOn BDDInput.enc (encList encIntBin) (regevPrimalBDDFromLWE P hP hW) := by
  have _ := hP.q; have _ := hP.m; have _ := hP.alphaSq; have _ := hP.noiseBits
  refine isHybridQPTOn_regevPrimalBDDFromPool P hP
    (isHybridQPTOn_quantumDGSCoordsFromLWE (computableInPolyTime_regevDGSCfg hP)
      (isPPTOn_regevDGSSolver hW)) ?_
  exact isPPTOn_bddFromPoolAndLWE (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (hW.preprocess (prepare := fun p : ((ℕ × List (List ℤ)) × BDDInput) × List (List ℕ × ℕ) =>
      (p.1.1.1, p.2)) (by realize_ppt))

/-- Concrete finite-parameter primal-lattice `BDD.IsSolution` recovery bound for
`regevPrimalBDDFromLWE` on `intLattice B` with no exponential-modulus requirement: whenever
`n ≤ smoothBits`, `2 ≤ P.q κ`, `2 * √n ≤ √(P.alphaSq κ) * P.q κ`,
`2 * √distSq * √smoothBits ≤ √(P.alphaSq κ) * λ₁(intLattice B)`, and
`P.alphaSq κ < log (2 / (1 / 2) ^ smoothBits) / π`, every valid length-`n` `BDD` instance is solved
with probability at least
`1 - (2 * n - 1) * (δ_lwe + m * (3 * (1 / 2) ^ smoothBits + (δ_dgs + (1 / 2) ^ noiseBits)))`. -/
theorem regevPrimalBDDFromLWE_isSolution_prob_ge (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    {n smoothBits κ : ℕ} [NeZero (P.q κ)] (hsm : n ≤ smoothBits) (hq : 2 ≤ P.q κ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (target : List ℚ) (hlen : target.length = n) (distSq : ℚ) (hdistSq : 0 < distSq)
    (hαq : 2 * √(n : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) / π)
    (hsmooth : 2 * √(distSq : ℝ) * √(smoothBits : ℝ) ≤
      √(P.alphaSq κ : ℝ) * minimum (intLattice B))
    (hval : BDD.IsValidInstance (intLattice B) √(distSq : ℝ)
      (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)))
    {δ_lwe : ℝ}
    (hW_succ : ∀ (s : Fin n → ZMod (P.q κ)) (β : ℝ),
      β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (P.m κ) =>
        discreteLWESample (P.q κ) s (roundedGaussian (P.q κ) β)).bind fun X =>
        ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (P.q κ)) = s j}).toReal) :
    let ε : ℝ := (1 / 2 : ℝ) ^ smoothBits
    let δ_dgs : ℝ :=
      regevLLLDGSError n (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε δ_lwe
    1 - ((2 * n - 1 : ℕ) : ℝ) *
        (δ_lwe + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) ≤
      ((regevPrimalBDDFromLWE P hP hW ⟨κ, RowTable.ofMatrix B, target, distSq⟩).toOuterMeasure
        {x : List ℤ | BDD.IsSolution (intLattice B) √(distSq : ℝ)
          (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ))
          (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}).toReal := by
  have hD := det_scaledDualBasis_ne_zero hB
  let D' := lllColsMatrix (scaledDualBasis B)
  have hD' : D'.det ≠ 0 := abs_ne_zero.mp ((lllColsMatrix_spec hD).2.1 ▸ abs_ne_zero.mpr hD)
  refine regevPrimalBDDFromPool_isSolution_prob_ge P _ _ hsm B hB target hlen distSq hdistSq
    hαq hα_lt hsmooth hval
    (fun hn hrSq htarget => ?_) (fun hn hrSq hη_ok t₀ c₀ hdist_ok hsq_ok hμ => ?_)
  · have hα0 : 0 < P.alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge hn hαq
    have hε_half : (1 / 2 : ℝ) ^ smoothBits ≤ 1 / 2 := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (hn.trans_le hsm)
    exact (closeTo_quantumDGSCoordsFromLWE (computableInPolyTime_regevDGSCfg hP)
      (isPPTOn_regevDGSSolver hW) ⟨κ, RowTable.ofMatrix D', _⟩ rfl hD' hq hrSq hαq (by positivity)
      hα_lt htarget hW_succ).mono (ENNReal.ofReal_le_ofReal (dgsError_lll_le
        (inp := regevDGSCfg P ⟨κ, RowTable.ofMatrix D', _⟩) hD hn rfl hα0 (by positivity)
        hε_half hα_lt htarget))
  · exact bddFromPoolAndLWE_iid_succProb_ge (noiseBits := P.noiseBits κ) (secParam := κ) hq
      D' hD' t₀ c₀ (distSq / (B.det : ℚ) ^ 2) (P.alphaSq κ) (alphaSq_pos_of_alpha_mul_q_ge hn hαq)
      (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) (by positivity)
      (regevLLLDGSError_nonneg _ _ _ _ _ _ _) hη_ok hdist_ok hsq_ok _ hμ (W κ) hW_succ

/-- Finite-parameter hybrid-QPT `GapSVP` reduction composing `gapSVPOfBDDPMF` with
`regevPrimalBDDFromLWE` over `k` independent fine-grid Gaussian distance trials (finite-parameter
building block, not registered in `CslibFrontierResults/`). Outputs `true` (`YES`) or `false`
(`NO`). -/
noncomputable def regevGapSVPFromLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (k : ℕ) (inp : GapSVPInput) : PMF Bool :=
  gapSVPOfBDDPMF (regevPrimalBDDFromLWE P hP hW) k inp

/-- Unconditional `IsHybridQPTOn` certificate for `regevGapSVPFromLWE` for any unary-polytime trial
schedule `k` (valid on all `GapSVPInput`s, including `n = 0`, singular bases, and `dSq ≤ 0`). -/
theorem isHybridQPTOn_regevGapSVPFromLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    {k : GapSVPInput → ℕ} (hk : ComputableInPolyTime k GapSVPInput.enc encUnary) :
    IsHybridQPTOn GapSVPInput.enc encBool
      (fun inp => regevGapSVPFromLWE P hP hW (k inp) inp) :=
  isHybridQPTOn_gapSVPOfBDDPMF (isHybridQPTOn_regevPrimalBDDFromLWE P hP hW) hk

/-- Unconditional YES-instance soundness for `regevGapSVPFromLWE` (no correctness hypothesis on
`W`): whenever `1 ≤ n`, `B.det ≠ 0`, `0 < dSq`, and `GapSVP.IsYes (intLattice B) √dSq`, outputs
`true` with probability at least `1 - (2 / 3) ^ k` (at least `65 / 81 > 3 / 4` at `k = 4`). -/
theorem regevGapSVPFromLWE_yes_prob_ge (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (k κ : ℕ) {n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq) (hyes : GapSVP.IsYes (intLattice B) √(dSq : ℝ)) :
    1 - (2 / 3 : ℝ) ^ k ≤
      (regevGapSVPFromLWE P hP hW k ⟨κ, RowTable.ofMatrix B, dSq⟩ true).toReal :=
  gapSVPOfBDDPMF_yes_prob_ge _ hn k κ B hB hdSq hyes

/-- Concrete finite-parameter NO-instance completeness for `regevGapSVPFromLWE` (finite-parameter
building block) from an all-secret rounded search-LWE solver `W κ` across
`β ∈ [√(P.alphaSq κ) / √2, √(P.alphaSq κ)]`, with no exponential-modulus condition and no
entry-size bound on `B`. Under `n ≤ smoothBits`,
`16 * √n * √smoothBits ≤ √(P.alphaSq κ) * γ` (giving `γ = O(n / α)` at `smoothBits = n`),
`P.alphaSq κ < log (2 / (1 / 2) ^ smoothBits) / π`, and `2 * √n ≤ √(P.alphaSq κ) * P.q κ`, every
NO instance is rejected (`false`) with probability at least
`1 - k * (δ_BDD + (1 / 4) ^ n + 1 / (64 * (k + 1)))`. -/
theorem regevGapSVPFromLWE_no_prob_ge (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (k κ : ℕ) [NeZero (P.q κ)] {n smoothBits : ℕ} (hsm : n ≤ smoothBits) (hq : 2 ≤ P.q κ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) {dSq : ℚ} (hdSq : 0 < dSq)
    (hαq : 2 * √(n : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) / π)
    {γ δ_lwe : ℝ}
    (hγ_smooth : 16 * √(n : ℝ) * √(smoothBits : ℝ) ≤ √(P.alphaSq κ : ℝ) * γ)
    (hno : GapSVP.IsNo γ (intLattice B) √(dSq : ℝ))
    (hW_succ : ∀ (s : Fin n → ZMod (P.q κ)) (β : ℝ),
      β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (P.m κ) =>
        discreteLWESample (P.q κ) s (roundedGaussian (P.q κ) β)).bind fun X =>
        ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (P.q κ)) = s j}).toReal) :
    let ε : ℝ := (1 / 2 : ℝ) ^ smoothBits
    let δ_dgs : ℝ :=
      regevLLLDGSError n (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε δ_lwe
    1 - (k : ℝ) * (((2 * n - 1 : ℕ) : ℝ) *
          (δ_lwe + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) +
          (1 / 4 : ℝ) ^ n + 1 / (64 * ((k : ℝ) + 1))) ≤
      (regevGapSVPFromLWE P hP hW k ⟨κ, RowTable.ofMatrix B, dSq⟩ false).toReal := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [regevGapSVPFromLWE]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hzero : 1 - (k : ℝ) * (((2 * 0 - 1 : ℕ) : ℝ) *
          (δ_lwe + (P.m κ : ℝ) * (3 * ((1 / 2 : ℝ) ^ smoothBits) +
            (regevLLLDGSError 0 (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ)
              ((1 / 2 : ℝ) ^ smoothBits) δ_lwe + (1 / 2 : ℝ) ^ P.noiseBits κ))) +
          (1 / 4 : ℝ) ^ 0 + 1 / (64 * ((k : ℝ) + 1))) ≤ 0 := by
        simp only [mul_zero, Nat.zero_sub, Nat.cast_zero, zero_mul, pow_zero, zero_add]
        nlinarith [show (0 : ℝ) < 1 / (64 * ((k : ℝ) + 1)) by positivity]
      exact hzero.trans ENNReal.toReal_nonneg
  have hα0 : 0 < P.alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge hn hαq
  have hγ : 16 * √(n : ℝ) ≤ γ := by
    have hα_pos : 0 < √(P.alphaSq κ : ℝ) := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hα0)
    have hn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hsm_pos : (0 : ℝ) < √(smoothBits : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn.trans_le hsm))
    have hγ_pos : 0 < γ :=
      pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hγ_smooth) hα_pos.le
    have hlt := mul_lt_mul_of_pos_right (sqrt_lt_sqrt_smoothBits (hn.trans_le hsm) hα_lt) hγ_pos
    rw [mul_comm √(smoothBits : ℝ) γ] at hlt
    exact (lt_of_mul_lt_mul_right (hγ_smooth.trans_lt hlt) (Real.sqrt_nonneg _)).le
  obtain ⟨hd'_pos, hd'_sqrt, -, hsmooth⟩ :=
    gapSVP_no_primalBDD_bounds hdSq hγ hγ_smooth hno
  refine gapSVPOfBDDPMF_no_prob_ge _ k κ B hB hdSq hγ hno fun target hlen hval => ?_
  simpa only [hd'_sqrt] using regevPrimalBDDFromLWE_isSolution_prob_ge P hP hW hsm hq B hB target
    hlen (64 * (n : ℚ) * dSq) hd'_pos hαq hα_lt hsmooth (hd'_sqrt.symm ▸ hval) hW_succ

/-- Average-case (uniform-secret) finite-parameter NO-instance completeness for `regevGapSVPFromLWE`
(finite-parameter building block), wrapping `W j` in `rerandomizeLWESolver (n j) (P.q j) (width j)`
at an additive `n κ * P.q κ / 2 ^ width κ` increase in `δ_lwe`. -/
theorem regevGapSVPFromLWE_no_prob_ge_avgLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {n width : ℕ → ℕ} (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hwidth_pt : ComputableInPolyTime width encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (k κ : ℕ) [NeZero (P.q κ)] {smoothBits : ℕ} (hsm : n κ ≤ smoothBits) (hq : 2 ≤ P.q κ)
    (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0) {dSq : ℚ} (hdSq : 0 < dSq)
    (hαq : 2 * √(n κ : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) / π)
    {γ δ_lwe : ℝ}
    (hγ_smooth : 16 * √(n κ : ℝ) * √(smoothBits : ℝ) ≤ √(P.alphaSq κ : ℝ) * γ)
    (hno : GapSVP.IsNo γ (intLattice B) √(dSq : ℝ))
    (hW_succ : ∀ β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ),
      1 - δ_lwe ≤ (((PMF.uniformOfFintype (Fin (n κ) → ZMod (P.q κ))).bind fun s' =>
        (PMF.pi fun _ : Fin (P.m κ) =>
          discreteLWESample (P.q κ) s' (roundedGaussian (P.q κ) β)).bind fun X =>
          (ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (P.q κ)) = s' j)) true).toReal) :
    let ε : ℝ := (1 / 2 : ℝ) ^ smoothBits
    let δ_eff : ℝ := δ_lwe + (n κ : ℝ) * (P.q κ : ℝ) / (2 : ℝ) ^ width κ
    let δ_dgs : ℝ :=
      regevLLLDGSError (n κ) (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε δ_eff
    1 - (k : ℝ) * (((2 * n κ - 1 : ℕ) : ℝ) *
          (δ_eff + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) +
          (1 / 4 : ℝ) ^ n κ + 1 / (64 * ((k : ℝ) + 1))) ≤
      (regevGapSVPFromLWE P hP (W := fun j => rerandomizeLWESolver (n j) (P.q j) (width j) (W j))
        (isPPTOn_rerandomizeLWESolver hn_pt hP.q hwidth_pt hW)
        k ⟨κ, RowTable.ofMatrix B, dSq⟩ false).toReal :=
  regevGapSVPFromLWE_no_prob_ge P hP
    (W := fun j => rerandomizeLWESolver (n j) (P.q j) (width j) (W j))
    (isPPTOn_rerandomizeLWESolver hn_pt hP.q hwidth_pt hW)
    k κ hsm hq B hB hdSq hαq hα_lt hγ_smooth hno fun s β hβ =>
      succProb_rerandomizeLWESolver_ge s (roundedGaussian (P.q κ) β) (W κ) (hW_succ β hβ)

end Cslib.Crypto

end

/-! ### 3. Checked Finite-Parameter Non-Vacuity and Boundary Witnesses -/

section Witnesses

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Cslib.Quantum ProbabilityTheory Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped Real _root_.Matrix

/-- Unconditional `IsHybridQPTOn` witnesses for `regevSIVPFromLWE` (including `invEps = 10`) and
`regevGapSVPFromLWE` with an input-reading `wordSolverToListSolver` wrapped in
`rerandomizeLWESolver`, plus the `n = 0` boundary (`regevPrimalBDDFromLWE = PMF.pure []`,
`regevSIVPFromLWE` achieves success probability at least `1` (hence `1`), and `GapSVP.IsYes` holds
while `GapSVP.IsNo` fails). -/
private example :
    let P : RegevDGSParams :=
      ⟨fun _ => 5, fun _ => 1, fun _ => 1 / 4, fun _ => 8, fun _ => 8, fun _ => 16⟩
    let hP : P.PolyTime :=
      ⟨const 5, const 1, const (1 / 4), const 8, const 8, const 16⟩
    let W₀ : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ) := fun _ _ => pure []
    let hW₀ : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin)
        (fun p => W₀ p.1 p.2) := (const ([] : List ℤ)).isPPTOn
    let B₀ : Matrix (Fin 0) (Fin 0) ℤ := 1
    let W₁ : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ) :=
      fun _ => rerandomizeLWESolver 1 5 4 (wordSolverToListSolver 5 (fun w => pure (w.take 4)))
    (∃ (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W₁ p.1 p.2)),
        IsHybridQPTOn GIVPInput.enc IntTable.enc (regevSIVPFromLWE P hP hW 10 2) ∧
        IsHybridQPTOn GapSVPInput.enc encBool (regevGapSVPFromLWE P hP hW 4)) ∧
      regevPrimalBDDFromLWE P hP hW₀ ⟨0, RowTable.ofMatrix B₀, [], 1⟩ = PMF.pure [] ∧
      (1 : ℝ) ≤ ((regevSIVPFromLWE P hP hW₀ 10 2 ⟨0, RowTable.ofMatrix B₀⟩).toOuterMeasure
        {T | ∃ U : Matrix (Fin 0) (Fin 0) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution 0 (intLattice B₀) (intColCast B₀ U (by simp))}).toReal ∧
      GapSVP.IsYes (intLattice B₀) 1 ∧ ¬ GapSVP.IsNo 1 (intLattice B₀) 1 := by
  intro P hP W₀ hW₀ B₀ W₁
  have hword : IsPPTOn (encProd encUnary encBits) encBits (fun p => pure (p.2.take 4)) :=
    (by realize_ppt : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take 4)
      (encProd encUnary encBits) encBits).isPPTOn
  have hlist := isPPTOn_wordSolverToListSolver (W := fun _ w => pure (w.take 4)) (const 5) hword
  have hrerand : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin)
      (fun p => W₁ p.1 p.2) := isPPTOn_rerandomizeLWESolver
    (W := fun _ => wordSolverToListSolver 5 (fun w => pure (w.take 4)))
    (const 1) (const 5) (const 4) hlist
  have hα_lt : ((1 / 4 : ℚ) : ℝ) < Real.log (2 / (1 / 10 : ℝ)) / π := by
    have hlog : (1 : ℝ) < Real.log (2 / (1 / 10 : ℝ)) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
    exact (lt_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_lt_four])
  have hsivp0 := regevSIVPFromLWE_isSolution_prob_ge P hP hW₀ 10 2 0 B₀ (by simp)
    (by norm_num [P]) (ε := 1 / 10) (δ_lwe := 1) (by norm_num) hα_lt
    fun _ _ _ => by
      simp only [sub_self]
      exact ENNReal.toReal_nonneg
  have hbot : intLattice B₀ = ⊥ := Submodule.eq_bot_of_subsingleton
  refine ⟨⟨hrerand,
      isHybridQPTOn_regevSIVPFromLWE P hP hrerand (invEps := fun _ => 10)
        (blockCount := fun _ => 2) (const 10) (const 2),
      isHybridQPTOn_regevGapSVPFromLWE P hP hrerand (k := fun _ => 4) (const 4)⟩,
    regevPrimalBDDFromLWE_of_numRows_eq_zero P hP hW₀ rfl,
    by simpa only [Nat.cast_zero, Real.sqrt_zero, zero_mul, mul_zero, add_zero, sub_zero]
      using hsivp0,
    by simp [GapSVP.IsYes, hbot, minimum_bot],
    by simp [GapSVP.IsNo, hbot, minimum_bot]⟩

/-- Boundary witness explaining why `invEps` is a general binary parameter rather than fixed to
`10`: at `ε = 1 / 10` (forced by `1 ≤ 10 * ε` and `ε ≤ 1 / 10`), `n = 2`, and `m = 1`, even with
`δ_lwe = 0` and large precision budgets, `regevLLLDGSError` already exceeds `1`. -/
private example :
    (1 : ℝ) < √(2 * 3 * (3 / 10 : ℝ)) ∧
      (1 : ℝ) < regevLLLDGSError 2 1 100 100 1000 (1 / 10) 0 := by
  have h1 : (1 : ℝ) < √(2 * 3 * (3 / 10 : ℝ)) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨h1, ?_⟩
  dsimp only [regevLLLDGSError]
  have hsq : √(2 * 3 * (3 / 10 : ℝ)) ≤
      √2 * √(((2 * 2 - 1 : ℕ) : ℝ) * (0 + ((1 : ℕ) : ℝ) * (3 * (1 / 10) + (1 / 2 : ℝ) ^ 100))) :=
    by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hSN : (1 : ℝ) ≤
      (((4 * 2 + Nat.clog 2 (100 + 1) + 1) * ((2 * 2 - 1) * 1) + 1 : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.succ_pos _)
  have hstep : (1 : ℝ) < 1 / ((max 1 1000 : ℕ) : ℝ) + 8 * Real.exp (-4 * ((2 : ℕ) : ℝ)) +
      √2 * √(((2 * 2 - 1 : ℕ) : ℝ) * (0 + ((1 : ℕ) : ℝ) * (3 * (1 / 10) + (1 / 2 : ℝ) ^ 100))) :=
    (h1.trans_le hsq).trans_le (le_add_of_nonneg_left (by positivity))
  have hinit : (0 : ℝ) ≤ (((2 * 2 - 1) * 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 100 := by positivity
  nlinarith

end Witnesses
