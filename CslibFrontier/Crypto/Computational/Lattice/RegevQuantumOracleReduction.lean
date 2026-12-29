/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.QuantumOracleWire
public import CslibFrontier.Crypto.Computational.LWE.WidthSweep
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPHard
public import CslibFrontier.Crypto.Computational.Lattice.SIVPFromDGS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Crypto.Computational.Lattice.PrimalBDDFromDual
import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSFromLWE
import CslibFrontier.Crypto.Computational.Lattice.RegevParams
import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleDGS
import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleLift
import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleSweep
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.RealizePPT

/-!
# Quantum-Oracle Single-Width `DGS`, `SIVP`, and `GapSVP` Reductions from Search-LWE

Independent, unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]), wiring the
deferred-measurement unknown-width search-LWE sweep and discretization (`RegevQuantumOracleSweep`)
through iterative quantum `DGS` (`RegevQuantumOracleDGS`), `RegevParams`, `SIVPFromDGS`, and
`GapSVPFromBDD` to prove constructive asymptotic `IsHybridQPTOn` reductions for `DGS`,
`SIVP_{ω((n / α) √(log κ))}` (explicitly at factor
`16 * (n / α) * √(log (n * (m + 1) * (p + 1) + 2))`), and `GapSVP_{O(n / α)}` from single-width
`1 / poly`-success fixed-width `UniformCircuitFamily` and `UniformChannelCircuitFamily` multi-bit
search-LWE oracles. This module is **not** registered in `CslibFrontierResults/` and claims no
exact theorem-level correspondence with [Regev2009].

## Scope and model boundaries

* **Fixed-width quantum LWE oracles (`UniformCircuitFamily` / `UniformChannelCircuitFamily`):**
  Solvers receive the fixed-width multi-bit encoding `torusLWEInputWord` of `m` discrete fine-grid
  torus (`torusGridGaussian q g √alphaSq` on `ZMod (q * 2 ^ g)`) or rounded-Gaussian
  (`roundedGaussian q √alphaSq` on `ZMod q`, depth `g = 0`) samples and output a multi-bit secret
  guess decoded by `decodeSecretFixed`. Both unitary `{H, NOT, CNOT, Toffoli}` circuit families
  (`UniformCircuitFamily`) and general quantum channels with mid-circuit measurement, qubit reset,
  and classically controlled feed-forward (`UniformChannelCircuitFamily`, deferred via
  `toCircuitFamily`) are covered.
* **Hybrid quantum-classical model (`IsHybridQPTOn`, not `BQP`):** The resulting `DGS`, `SIVP`, and
  `GapSVP` algorithms are `noncomputable` `PMF` laws certified by `IsHybridQPTOn` (uniform strict
  oracle-PPT multi-tape Turing machines querying a stateless fresh-register, full
  computational-basis measurement oracle over `GateCode = {H, NOT, CNOT, Toffoli}`), rather than
  single-circuit `BQP`.
* **Discrete fine-grid torus / rounded Gaussian search-LWE (not decision-LWE or continuous `Ψ_α`):**
  Covers single-width fine-grid torus and rounded-Gaussian search-LWE solvers; search-to-decision
  reductions are outside this module.
* **Width threshold (`2 * √n` vs. `√(2 * n)`) and rank growth:** The `DGS` target threshold carries
  `2 * √n` rather than `√(2 * n)`, and the asymptotic theorems assume super-logarithmic rank
  `n = ω(log κ)` over nonsingular integer bases in `ℤ^{n × n}`; the `SIVP` approximation factor
  carries `√(log (n * (m + 1) * (p + 1) + 2))` (`O(√(log κ))` when `n = ω(log κ)` and
  `m, p = poly(κ)`, yielding `SIVP_{ω((n / α) √(log κ))}`).

## Main definitions

* `Cslib.Crypto.channelTorusLWEAvgProb`, `Cslib.Crypto.channelAvgSearchLWEProb`: average-case
  uniform-secret success probabilities for `UniformChannelCircuitFamily` solvers on fine-grid torus
  and rounded-Gaussian LWE samples.

## Main results

* `Cslib.Crypto.channelTorusLWEAvgProb_eq_toCircuitFamily`,
  `Cslib.Crypto.channelAvgSearchLWEProb_eq_toCircuitFamily`: exact equality between channel average
  success probabilities and `F.toCircuitFamily`.
* `Cslib.Crypto.exists_hybridQPT_dgs_of_singleWidth_quantumTorusLWE`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_singleWidth_quantumTorusLWE`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_singleWidth_quantumTorusLWE`,
  `Cslib.Crypto.exists_hybridQPT_dgs_of_singleWidth_quantumAvgSearchLWE`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_singleWidth_quantumAvgSearchLWE`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_singleWidth_quantumAvgSearchLWE`: asymptotic
  `IsHybridQPTOn` `DGS`, `SIVP_{ω((n / α) √(log κ))}`, and `GapSVP_{O(n / α)}` reductions from
  single-width `1 / poly`-success unitary `UniformCircuitFamily` solvers.
* `Cslib.Crypto.exists_hybridQPT_dgs_of_singleWidth_channelTorusLWE`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_singleWidth_channelTorusLWE`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_singleWidth_channelTorusLWE`,
  `Cslib.Crypto.exists_hybridQPT_dgs_of_singleWidth_channelAvgSearchLWE`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_singleWidth_channelAvgSearchLWE`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_singleWidth_channelAvgSearchLWE`: the same six
  asymptotic reductions for general `UniformChannelCircuitFamily` solvers. Classical multi-bit
  `IsPPTOn` solvers embed directly via `Cslib.Crypto.exists_quantumTorusLWESolver_of_isPPTOn`.

## References

Cited only as general background (internal section, theorem, and page locators were not separately
audited against the primary PDFs and are omitted):

* [A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982], via `LLLPolyTime` and `PrimalBDDFromDual`.
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], via `SIVPFromDGS` and `PrimalBDDFromDual`.
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009].
-/

namespace Cslib.Crypto

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto.LLL Cslib.Crypto.LWE.TorusGrid
open Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Probability.PMF
open Cslib.ProbComp Cslib.Quantum Filter Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal Real _root_.Matrix RealInnerProductSpace
open scoped Matrix.Norms.L2Operator Cslib.Crypto.LWE.TorusGrid
open scoped BDDInput DGSInput GapSVPInput GIVPInput IntTable QAdicLiftInput QuantumDGSInput
open scoped RatTable RegevScheduleInput RegevStepInput RegevStepParams RegevTorusInput

/-! ### 1. Private `RegevDGSParams`-Indexed Quantum-Oracle `DGS`, `SIVP`, and Primal `BDD` -/

section QuantumRegevAdapters

variable (P : RegevDGSParams) (hP : P.PolyTime) {n g : ℕ → ℕ}
  (hn : ComputableInPolyTime n encUnary encUnary)
  (hg : ComputableInPolyTime g encUnary encUnary)
  (O : QuantumLWESolverCircuit encUnary n P.q g P.m)

private def qDGSSolverOracle :
    QuantumLWESolverCircuit DGSInput.enc (fun d => (regevDGSCfg P d).basisB.numRows)
      (fun d => (regevDGSCfg P d).modulus) (fun d => g d.secParam)
      (fun d => (regevDGSCfg P d).sampleCount) :=
  O.padDim hn hP.q hg hP.m (DGSInput.enc_secParam_polyTime id')
    (IntTable.enc_numRows_polyTime (DGSInput.enc_basisB_polyTime id'))

private noncomputable def quantumTorusDGSCoords (d : DGSInput) : PMF (List ℤ) :=
  quantumDGSCoordsFromQuantumLWE (computableInPolyTime_regevDGSCfg hP)
    (hg.comp (DGSInput.enc_secParam_polyTime id')) (qDGSSolverOracle P hP hn hg O) d

private noncomputable def quantumTorusDGS (d : DGSInput) : PMF (List ℤ) :=
  quantumDGSFromQuantumLWE (computableInPolyTime_regevDGSCfg hP)
    (hg.comp (DGSInput.enc_secParam_polyTime id')) (qDGSSolverOracle P hP hn hg O) d

private theorem isHybridQPTOn_quantumTorusDGSCoords :
    IsHybridQPTOn DGSInput.enc (encList encIntBin) (quantumTorusDGSCoords P hP hn hg O) :=
  isHybridQPTOn_quantumDGSCoordsFromQuantumLWE _ _ _

private theorem isHybridQPTOn_quantumTorusDGS :
    IsHybridQPTOn DGSInput.enc (encList encIntBin) (quantumTorusDGS P hP hn hg O) :=
  isHybridQPTOn_quantumDGSFromQuantumLWE _ _ _

private theorem quantumTorusDGS_eq_map (d : DGSInput) :
    quantumTorusDGS P hP hn hg O d =
      (quantumTorusDGSCoords P hP hn hg O d).map (intTableMulVec d.basisB) :=
  quantumDGSFromQuantumLWE_eq_map _ _ _ d

private theorem closeTo_quantumTorusDGSCoords_lll {κ : ℕ}
    {B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ} (hB : B.det ≠ 0) (hq : 2 ≤ P.q κ)
    {w : ℚ} (hw : 0 < w)
    (hαq : 2 * √(n κ : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    {ε δ_lwe : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n κ : ℝ) / √(P.alphaSq κ : ℝ) *
        smoothingParameter (intLattice (lllColsMatrix B)) ε ≤ √(w : ℝ))
    (hO_succ : letI : NeZero (P.q κ) := ⟨by omega⟩
      ∀ (s : Fin (n κ) → ZMod (P.q κ)) (β : ℝ),
        β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ) →
        1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (P.m κ) =>
          torusGridLWESample (P.q κ) (g κ) s
            (torusGridGaussian (P.q κ) (g κ) β)).bind fun X =>
          O.evalPMF κ (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
          {raw | ∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (P.q κ)) = s j}).toReal) :
    let B' := lllColsMatrix B
    have hB' : B'.det ≠ 0 := abs_ne_zero.mp ((lllColsMatrix_spec hB).2.1 ▸ abs_ne_zero.mpr hB)
    CloseTo (quantumTorusDGSCoords P hP hn hg O ⟨κ, RowTable.ofMatrix B', w⟩)
      ((discreteGaussian (intLattice B') √(w : ℝ)
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B' hB').repr v j)
      (ENNReal.ofReal (regevLLLDGSError (n κ) (P.m κ) (P.noiseBits κ) (P.precBits κ)
        (P.invStepEps κ) ε δ_lwe)) := by
  intro B' hB'
  have : NeZero (P.q κ) := ⟨by omega⟩
  have hO_pad_eq (xs : List (List ℕ × ℕ)) :
      (qDGSSolverOracle P hP hn hg O).evalPMF ⟨κ, RowTable.ofMatrix B', w⟩ xs = O.evalPMF κ xs :=
    O.evalPMF_padDim hn hP.q hg hP.m (DGSInput.enc_secParam_polyTime id')
      (IntTable.enc_numRows_polyTime (DGSInput.enc_basisB_polyTime id'))
      (b := ⟨κ, RowTable.ofMatrix B', w⟩) (RowTable.numRows_ofMatrix B') xs
  have hO_pad : ∀ (s : Fin (n κ) → ZMod (P.q κ)) (β : ℝ),
      β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (P.m κ) =>
        torusGridLWESample (P.q κ) (g κ) s (torusGridGaussian (P.q κ) (g κ) β)).bind fun X =>
        (qDGSSolverOracle P hP hn hg O).evalPMF ⟨κ, RowTable.ofMatrix B', w⟩
          (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
        {raw | ∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (P.q κ)) = s j}).toReal :=
    fun s β hβ => by simpa only [hO_pad_eq] using hO_succ s β hβ
  have hcl := closeTo_quantumDGSCoordsFromQuantumLWE (computableInPolyTime_regevDGSCfg hP)
    (hg.comp (DGSInput.enc_secParam_polyTime id')) (qDGSSolverOracle P hP hn hg O)
    ⟨κ, RowTable.ofMatrix B', w⟩ rfl hB' hq hw hαq hε0 hα_lt htarget hO_pad
  rcases Nat.eq_zero_or_pos (n κ) with hn0 | hn_pos
  · have hzero : quantumTorusDGSCoords P hP hn hg O ⟨κ, RowTable.ofMatrix B', w⟩ = PMF.pure [] :=
      (quantumDGSFromQuantumLWE_of_numRows_eq_zero _ _ _ (by simp [regevDGSCfg, hn0])).1
    have hrhs : ((discreteGaussian (intLattice B') √(w : ℝ)
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B' hB').repr v j) = PMF.pure [] := by
      have hfn : (fun v : intLattice B' => List.ofFn fun j : Fin (n κ) =>
          (intLatticeBasis B' hB').repr v j) = Function.const _ [] :=
        funext fun _ => List.eq_nil_of_length_eq_zero (by simp [hn0])
      rw [hfn, PMF.map_const]
    rw [hzero, hrhs]
    exact (CloseTo.refl _).mono bot_le
  · have hα0 : 0 < P.alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge hn_pos hαq
    exact hcl.mono (ENNReal.ofReal_le_ofReal (dgsError_lll_le
      (inp := regevDGSCfg P ⟨κ, RowTable.ofMatrix B', w⟩) hB hn_pos rfl hα0 hε0 hε hα_lt
      htarget))

private noncomputable def quantumTorusSIVPFromLWE (invEps blockCount : ℕ) (inp : GIVPInput) :
    PMF IntTable :=
  regevSIVPFromDGS P.alphaSq (quantumTorusDGS P hP hn hg O) invEps blockCount inp

private theorem isHybridQPTOn_quantumTorusSIVPFromLWE {invEps blockCount : ℕ → ℕ}
    (hinvEps : ComputableInPolyTime invEps encUnary encNat)
    (hblockCount : ComputableInPolyTime blockCount encUnary encUnary) :
    IsHybridQPTOn GIVPInput.enc IntTable.enc
      (fun inp => quantumTorusSIVPFromLWE P hP hn hg O (invEps inp.secParam)
        (blockCount inp.secParam) inp) :=
  isHybridQPTOn_regevSIVPFromDGS hP.alphaSq (isHybridQPTOn_quantumTorusDGS P hP hn hg O) hinvEps
    hblockCount

private noncomputable def quantumTorusPrimalBDDFromLWE (inp : BDDInput) : PMF (List ℤ) :=
  regevPrimalBDDFromPoolPMF P (quantumTorusDGSCoords P hP hn hg O)
    (fun κ pool b => quantumDualBDDFromPool O κ (P.alphaSq κ) (P.noiseBits κ) pool b) inp

private theorem isHybridQPTOn_quantumTorusPrimalBDDFromLWE :
    IsHybridQPTOn BDDInput.enc (encList encIntBin) (quantumTorusPrimalBDDFromLWE P hP hn hg O) := by
  have hκ := (fst encUnary encDGSPool).comp (fst (encProd encUnary encDGSPool) BDDInput.enc)
  exact isHybridQPTOn_regevPrimalBDDFromPoolPMF P hP
    (isHybridQPTOn_quantumTorusDGSCoords P hP hn hg O)
    (isHybridQPTOn_quantumDualBDDFromPool O hn hP.q hg hP.m hκ (hP.alphaSq.comp hκ)
      (hP.noiseBits.comp hκ)
      ((snd encUnary encDGSPool).comp (fst (encProd encUnary encDGSPool) BDDInput.enc))
      (snd (encProd encUnary encDGSPool) BDDInput.enc))

private theorem quantumTorusPrimalBDDFromLWE_isSolution_prob_ge {smoothBits κ : ℕ}
    (hsm : n κ ≤ smoothBits) (hq : 2 ≤ P.q κ)
    (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0)
    (target : List ℚ) (hlen : target.length = n κ) (distSq : ℚ) (hdistSq : 0 < distSq)
    (hαq : 2 * √(n κ : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) / π)
    (hsmooth : 2 * √(distSq : ℝ) * √(smoothBits : ℝ) ≤
      √(P.alphaSq κ : ℝ) * minimum (intLattice B))
    (hval : BDD.IsValidInstance (intLattice B) √(distSq : ℝ)
      (WithLp.toLp 2 fun i : Fin (n κ) => (target.getD i.val 0 : ℝ)))
    {δ_lwe : ℝ}
    (hO_succ : letI : NeZero (P.q κ) := ⟨by omega⟩
      ∀ (s : Fin (n κ) → ZMod (P.q κ)) (β : ℝ),
        β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ) →
        1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (P.m κ) =>
          torusGridLWESample (P.q κ) (g κ) s
            (torusGridGaussian (P.q κ) (g κ) β)).bind fun X =>
          O.evalPMF κ (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
          {raw | ∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (P.q κ)) = s j}).toReal) :
    let ε : ℝ := (1 / 2 : ℝ) ^ smoothBits
    let δ_dgs : ℝ :=
      regevLLLDGSError (n κ) (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε δ_lwe
    1 - ((2 * n κ - 1 : ℕ) : ℝ) *
        (δ_lwe + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) ≤
      ((quantumTorusPrimalBDDFromLWE P hP hn hg O
          ⟨κ, RowTable.ofMatrix B, target, distSq⟩).toOuterMeasure
        {x : List ℤ | BDD.IsSolution (intLattice B) √(distSq : ℝ)
          (WithLp.toLp 2 fun i : Fin (n κ) => (target.getD i.val 0 : ℝ))
          (WithLp.toLp 2 fun i : Fin (n κ) => (x.getD i.val 0 : ℝ))}).toReal := by
  have : NeZero (P.q κ) := ⟨by omega⟩
  refine regevPrimalBDDFromPoolPMF_isSolution_prob_ge P (quantumTorusDGSCoords P hP hn hg O)
    (fun κ pool b => quantumDualBDDFromPool O κ (P.alphaSq κ) (P.noiseBits κ) pool b)
    hsm B hB target hlen distSq hdistSq hαq hα_lt hsmooth hval
    (fun hn_pos hrSq htarget => closeTo_quantumTorusDGSCoords_lll P hP hn hg O
      (det_scaledDualBasis_ne_zero hB) hq hrSq hαq (by positivity)
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ smoothBits)).trans_eq
        (pow_one _)) hα_lt htarget hO_succ)
    fun hn_pos hrSq hη_ok t₀ c₀ hdist_ok hsq_ok hcl => ?_
  have hα0 : 0 < P.alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge hn_pos hαq
  have hpool := (CloseTo.iid hcl (bddPoolSize (P.m κ)
    (RowTable.ofMatrix (lllColsMatrix (scaledDualBasis B))) (distSq / (B.det : ℚ) ^ 2))).map
    List.ofFn
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hpool
  have hbdd := quantumDualBDDFromPool_succProb_ge_of_closeTo (noiseBits := P.noiseBits κ)
    (secParam := κ) O κ hq _ _ t₀ c₀ (distSq / (B.det : ℚ) ^ 2) (P.alphaSq κ) hα0
    (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (regevLLLDGSError_nonneg ..)) hη_ok hdist_ok hsq_ok _ hpool
    hO_succ
  simp only [bddPoolSize, Nat.cast_mul] at hbdd ⊢
  exact le_trans (le_of_eq (by ring)) hbdd

end QuantumRegevAdapters

/-! ### 2. Channel Expectations and Asymptotic Single-Width Quantum-Oracle Reductions -/

public section ChannelExpectations

/-- Average-case uniform-secret success probability of a general quantum channel family
`F : UniformChannelCircuitFamily` on `m` independent fine-grid torus samples. -/
@[expose] noncomputable def channelTorusLWEAvgProb (F : UniformChannelCircuitFamily)
    (κ n q g m : ℕ) [NeZero q] (alphaSq : ℚ) : ℝ :=
  ∑' s' : Fin n → ZMod q, ((PMF.uniformOfFintype (Fin n → ZMod q)) s').toReal *
    ∑' X : Fin m → (Fin n → ZMod q) × ZMod (q * 2 ^ g),
      ((PMF.pi fun _ : Fin m =>
        torusGridLWESample q g s' (torusGridGaussian q g √(alphaSq : ℝ))) X).toReal *
      channelTorusLWESolverProb F κ n q g m (List.ofFn fun i => torusGridSampleToList (X i))
        (fun raw => ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)

/-- Average-case uniform-secret success probability of a general quantum channel family
`F : UniformChannelCircuitFamily` on `m` independent rounded-Gaussian LWE samples. -/
@[expose] noncomputable def channelAvgSearchLWEProb (F : UniformChannelCircuitFamily)
    (κ n q m : ℕ) [NeZero q] (alphaSq : ℚ) : ℝ :=
  ∑' s' : Fin n → ZMod q, ((PMF.uniformOfFintype (Fin n → ZMod q)) s').toReal *
    ∑' X : Fin m → (Fin n → ZMod q) × ZMod q,
      ((PMF.pi fun _ : Fin m =>
        discreteLWESample q s' (roundedGaussian q √(alphaSq : ℝ))) X).toReal *
      channelTorusLWESolverProb F κ n q 0 m (List.ofFn fun i => lweSampleToList (X i))
        (fun raw => ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)

private theorem toOuterMeasure_bind_pi_decide_eq {α β : Type} [Finite α] [Finite β]
    (μ : PMF α) (ν : α → PMF β) (K : α → β → PMF (List ℤ)) (P : α → List ℤ → Prop)
    [∀ a r, Decidable (P a r)] :
    ((μ.bind fun a => (ν a).bind fun b => (K a b).map fun r => decide (P a r)) true).toReal =
      ∑' a : α, (μ a).toReal * ∑' b : β, (ν a b).toReal *
        ((K a b).toOuterMeasure {r | P a r}).toReal := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have h1 : ((μ.bind fun a => (ν a).bind fun b => (K a b).map fun r => decide (P a r)) true) =
      ∑' a : α, μ a * ∑' b : β, ν a b * (K a b).toOuterMeasure {r | P a r} := by
    rw [PMF.bind_apply]
    refine tsum_congr fun a => congrArg (μ a * ·) ?_
    rw [PMF.bind_apply]
    refine tsum_congr fun b => congrArg (ν a b * ·) ?_
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    ext r
    simp
  rw [h1, tsum_fintype, ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (by
      rw [tsum_fintype]
      exact ENNReal.sum_ne_top.mpr fun b _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)))]
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul, tsum_fintype, tsum_fintype,
    ENNReal.toReal_sum (fun b _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.toOuterMeasure_ne_top _ _))]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul)

/-- Exact equality between `channelTorusLWEAvgProb F` and the average-case uniform-secret success
probability of `F.toCircuitFamily` on fine-grid torus samples. -/
theorem channelTorusLWEAvgProb_eq_toCircuitFamily (F : UniformChannelCircuitFamily)
    (κ n q g m : ℕ) [NeZero q] (alphaSq : ℚ) :
    channelTorusLWEAvgProb F κ n q g m alphaSq =
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m =>
            torusGridLWESample q g s' (torusGridGaussian q g √(alphaSq : ℝ))).bind fun X =>
          (quantumTorusLWESolverPMF F.toCircuitFamily κ n q g m
            (List.ofFn fun i => torusGridSampleToList (X i))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal := by
  rw [toOuterMeasure_bind_pi_decide_eq, channelTorusLWEAvgProb]
  exact tsum_congr fun s' => congrArg _ (tsum_congr fun X => congrArg _
    (quantumTorusLWESolverPMF_toCircuitFamily_eq F κ n q g m _ _).symm)

/-- Exact equality between `channelAvgSearchLWEProb F` and the average-case uniform-secret success
probability of `F.toCircuitFamily` on rounded-Gaussian samples. -/
theorem channelAvgSearchLWEProb_eq_toCircuitFamily (F : UniformChannelCircuitFamily)
    (κ n q m : ℕ) [NeZero q] (alphaSq : ℚ) :
    channelAvgSearchLWEProb F κ n q m alphaSq =
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m =>
            discreteLWESample q s' (roundedGaussian q √(alphaSq : ℝ))).bind fun X =>
          (quantumTorusLWESolverPMF F.toCircuitFamily κ n q 0 m
            (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal := by
  rw [toOuterMeasure_bind_pi_decide_eq, channelAvgSearchLWEProb]
  exact tsum_congr fun s' => congrArg _ (tsum_congr fun X => congrArg _
    (quantumTorusLWESolverPMF_toCircuitFamily_eq F κ n q 0 m _ _).symm)

end ChannelExpectations

section AsymptoticQuantumReductions

attribute [local irreducible] encRat encIntBin encNat encUnary

private noncomputable abbrev qTorusAvgProb (n q g m : ℕ) [NeZero q] (alphaSq : ℚ)
    (M : List (List ℕ × ℕ) → PMF (List ℤ)) : ℝ :=
  (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
    (PMF.pi fun _ : Fin m =>
        torusGridLWESample q g s' (torusGridGaussian q g √(alphaSq : ℝ))).bind fun X =>
      (M (List.ofFn fun i => torusGridSampleToList (X i))).map fun raw =>
        decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal

private def qswBaseU (n m p : ℕ → ℕ) (κ : ℕ) : ℕ :=
  n κ * (sweepTotalSamples (m κ) (p κ) (n κ) + 1)

private theorem qsw_baseU_polyTime {n m p : ℕ → ℕ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hp_pt : ComputableInPolyTime p encUnary encUnary) :
    ComputableInPolyTime (qswBaseU n m p) encUnary encUnary := by
  have _ := computableInPolyTime_sweepTotalSamples hm_pt hp_pt hn_pt
  realize_ppt [qswBaseU]

private abbrev qswParams (n q m p : ℕ → ℕ) (alphaSq : ℕ → ℚ) (U : ℕ → ℕ) : RegevDGSParams where
  q := q
  m := fun κ => sweepTotalSamples (m κ) (p κ) (n κ)
  alphaSq := alphaSq
  noiseBits := fun κ => 34 + 8 * Nat.clog 2 (U κ)
  precBits := fun κ => 12 + 2 * Nat.clog 2 (U κ)
  invStepEps := fun κ => 2 ^ 15 * (U κ * U κ * U κ)

private theorem qswParams_polyTime {n q m p U : ℕ → ℕ} {alphaSq : ℕ → ℚ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary) (hp : ComputableInPolyTime p encUnary encUnary)
    (hα : ComputableInPolyTime alphaSq encUnary encRat)
    (hU : ComputableInPolyTime U encUnary encUnary) :
    (qswParams n q m p alphaSq U).PolyTime := by
  have _ := binary_clog_two.comp (unary_to_binary.comp hU)
  exact ⟨hq, computableInPolyTime_sweepTotalSamples hm hp hn, hα, by polytime [qswParams],
    by polytime [qswParams], by polytime [qswParams]⟩

section QuantumCircuitCore

variable {n q g m p : ℕ → ℕ} {alphaSq : ℕ → ℚ}
  (hn_pt : ComputableInPolyTime n encUnary encUnary)
  (hq_pt : ComputableInPolyTime q encUnary encNat)
  (hg_pt : ComputableInPolyTime g encUnary encUnary)
  (hm_pt : ComputableInPolyTime m encUnary encUnary)
  (hp_pt : ComputableInPolyTime p encUnary encUnary)
  (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
  (O : QuantumLWESolverCircuit encUnary n q g m)

include hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt O

private theorem qsw_exists_swept :
    ∃ O_sw : QuantumLWESolverCircuit encUnary n q g
      (fun κ => sweepTotalSamples (m κ) (p κ) (n κ)),
      ∀ (κ : ℕ) [NeZero (q κ)], 0 < p κ → 0 < alphaSq κ → alphaSq κ ≤ 1 →
        sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ →
        (7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤
          qTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (O.evalPMF κ) →
        ∀ (s : Fin (n κ) → ZMod (q κ)) (β : ℝ),
          β ∈ Set.Icc (√(alphaSq κ : ℝ) / √2) √(alphaSq κ : ℝ) →
          1 - (1 / 2 : ℝ) ^ n κ ≤
            (((PMF.pi fun _ : Fin (sweepTotalSamples (m κ) (p κ) (n κ)) =>
                torusGridLWESample (q κ) (g κ) s (torusGridGaussian (q κ) (g κ) β)).bind fun X =>
              O_sw.evalPMF κ (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
              {raw | ∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j}).toReal := by
  obtain ⟨O_sw, hsw⟩ := exists_sweptQuantumLWESolverCircuit O hn_pt hq_pt hg_pt hm_pt
    (computableInPolyTime_sweepRerandWidth hn_pt hq_pt hp_pt) (const 10)
    (computableInPolyTime_ampTrials hp_pt hn_pt) (computableInPolyTime_sweepGridSteps hm_pt hp_pt)
    (computableInPolyTime_sweepNoisePrec hm_pt hp_pt)
    (computableInPolyTime_sweepVerSamples hm_pt hp_pt hn_pt) hα_pt
  exact ⟨O_sw, fun κ _ hpκ hα0 hα1 hgκ hOκ s β hβ =>
    succProb_sweptQuantumLWESolver_of_seven_eighths O O_sw hsw κ hpκ s hα0 hα1 hgκ le_rfl
      (le_trans (by positivity) hβ.1) hβ.2 hOκ⟩

private theorem qsw_eventually_coords_closeTo [∀ κ, NeZero (q κ)] {U : ℕ → ℕ}
    (hU_pt : ComputableInPolyTime U encUnary encUnary)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hp_pos : ∀ᶠ κ in atTop, 0 < p κ) (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (hU_ge : ∀ κ, n κ * (sweepTotalSamples (m κ) (p κ) (n κ) + 1) ≤ U κ) :
    let P := qswParams n q m p alphaSq U
    let hP := qswParams_polyTime hn_pt hq_pt hm_pt hp_pt hα_pt hU_pt
    ∃ O_sw : QuantumLWESolverCircuit encUnary n q g
      (fun κ => sweepTotalSamples (m κ) (p κ) (n κ)),
      ∀ᶠ κ in atTop, 36 ≤ n κ ∧ 2 ^ 36 * (U κ) ^ 8 ≤ 2 ^ n κ ∧ 2 ≤ q κ ∧ 0 < alphaSq κ ∧
        alphaSq κ ≤ 1 ∧ 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ) ∧
        ((7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤
          qTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (O.evalPMF κ) →
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / ((2 : ℝ) ^ 36 * (U κ : ℝ) ^ 8) →
          ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
            let B' := lllColsMatrix B
            have hB' : B'.det ≠ 0 :=
              abs_ne_zero.mp ((lllColsMatrix_spec hB).2.1 ▸ abs_ne_zero.mpr hB)
            2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) * smoothingParameter (intLattice B') ε ≤ √(w : ℝ) →
            CloseTo (quantumTorusDGSCoords P hP hn_pt hg_pt O_sw ⟨κ, RowTable.ofMatrix B', w⟩)
              ((discreteGaussian (intLattice B') √(w : ℝ)
                  (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map
                fun v => List.ofFn fun j => (intLatticeBasis B' hB').repr v j)
              (ENNReal.ofReal (1 / (512 * (U κ : ℝ))))) := by
  intro P hP
  obtain ⟨O_sw, hO_sw⟩ := qsw_exists_swept hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt O
  refine ⟨O_sw, ?_⟩
  filter_upwards [eventually_budget_le_two_pow 36 hU_pt hn_grow, hp_pos, hα, hαq, hg_ge]
    with κ ⟨hn36, hbud⟩ hpκ hα1 hαqκ hgκ
  have hα0 : 0 < alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge (by omega) hαqκ
  have hq2 : 2 ≤ q κ := two_le_q_of_alpha_mul_q_ge (by omega) hα1 hαqκ
  refine ⟨hn36, hbud, hq2, hα0, hα1, hαqκ, fun hOκ ε hε0 hε_bud B hB w hw htarget => ?_⟩
  have hU1 : 1 ≤ U κ := (Nat.mul_pos (by omega) (Nat.succ_pos _)).trans_le (hU_ge κ)
  obtain ⟨-, -, hδ_bud⟩ := regevAsymp_tail_bounds hU1 hbud
  have hε32 : ε ≤ 1 / 32 := hε_bud.trans <|
    one_div_le_one_div_of_le (by norm_num)
      (by nlinarith [one_le_pow₀ (Nat.one_le_cast (α := ℝ).mpr hU1) (n := 8)])
  have hcl := closeTo_quantumTorusDGSCoords_lll P hP hn_pt hg_pt O_sw hB hq2 hw hαqκ hε0
    (by linarith) (alphaSq_lt_log_of_le_one hε0 hε32 hα1) htarget (hO_sw κ hpκ hα0 hα1 hgκ hOκ)
  have herr := regevAsymp_dgsError_le 1 (M := P.m κ) (by omega) (hU_ge κ) hbud hε_bud hδ_bud
  rw [show (2 : ℝ) ^ (8 + 1) = 512 by norm_num] at herr
  exact hcl.mono (ENNReal.ofReal_le_ofReal herr)

private theorem qsw_dgs_core [∀ κ, NeZero (q κ)] {invErr : ℕ → ℕ}
    (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hp_pos : ∀ᶠ κ in atTop, 0 < p κ) (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∀ᶠ κ in atTop,
        ((7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤
          qTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (O.evalPMF κ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) := by
  let U (κ : ℕ) : ℕ := n κ * (sweepTotalSamples (m κ) (p κ) (n κ) + 1) * (invErr κ + 1)
  have hU_pt : ComputableInPolyTime U encUnary encUnary := by
    have _ := computableInPolyTime_sweepTotalSamples hm_pt hp_pt hn_pt
    realize_ppt [U]
  let P := qswParams n q m p alphaSq U
  have hP := qswParams_polyTime hn_pt hq_pt hm_pt hp_pt hα_pt hU_pt
  let lllPrep (d : DGSInput) : DGSInput := ⟨d.secParam, lllIntTableCols d.basisB, d.widthSq⟩
  have hlllPrep : ComputableInPolyTime lllPrep DGSInput.enc DGSInput.enc := by
    have _ := computableInPolyTime_lllIntTableCols
    polytime [lllPrep]
  obtain ⟨O_sw, hev⟩ := qsw_eventually_coords_closeTo hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt O hU_pt
    hn_grow hp_pos hα hαq hg_ge (fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨fun d => quantumTorusDGS P hP hn_pt hg_pt O_sw (lllPrep d),
    (isHybridQPTOn_quantumTorusDGS P hP hn_pt hg_pt O_sw).preprocess hlllPrep, ?_⟩
  filter_upwards [hev] with κ ⟨hn36, hbud, _, _, _, _, hcoords⟩ hOκ B hB w hw htarget
  obtain ⟨hB'_tbl, hB'_abs, hspan, -, -⟩ := lllColsMatrix_spec hB
  have hB' : (lllColsMatrix B).det ≠ 0 := abs_ne_zero.mp (hB'_abs ▸ abs_ne_zero.mpr hB)
  have hε_bud : (1 / 2 : ℝ) ^ n κ ≤ 1 / ((2 : ℝ) ^ 36 * (U κ : ℝ) ^ 8) := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbud)
  have hcl := (hcoords hOκ (by positivity) hε_bud B hB w hw (hspan.symm ▸ htarget)).map
    (intTableMulVec (RowTable.ofMatrix (lllColsMatrix B)))
  rw [PMF.map_comp, show intTableMulVec (RowTable.ofMatrix (lllColsMatrix B)) ∘
      (fun v : intLattice (lllColsMatrix B) =>
        List.ofFn fun j => (intLatticeBasis (lllColsMatrix B) hB').repr v j) = intLatticeCoords
      from funext fun v => intTableMulVec_repr_eq_intLatticeCoords hB' v] at hcl
  have herr : 1 / (512 * (U κ : ℝ)) ≤ 1 / ((invErr κ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by
      have hle : ((invErr κ : ℝ) + 1) ≤ (U κ : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (invErr κ + 1)
          (Nat.mul_pos (by omega) (Nat.succ_pos _))
      linarith)
  rw [show lllPrep ⟨κ, RowTable.ofMatrix B, w⟩ = ⟨κ, RowTable.ofMatrix (lllColsMatrix B), w⟩ by
    simp [lllPrep, hB'_tbl], quantumTorusDGS_eq_map,
    ← map_intLatticeCoords_discreteGaussian_eq hspan (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw))]
  exact hcl.mono (ENNReal.ofReal_le_ofReal herr)

private theorem qsw_sivp_core [∀ κ, NeZero (q κ)] {γ : ℕ → ℝ}
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hp_pos : ∀ᶠ κ in atTop, 0 < p κ) (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (hγ : ∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ κ) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ κ in atTop,
        ((7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤
          qTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (O.evalPMF κ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal := by
  have hU_pt := qsw_baseU_polyTime hn_pt hm_pt hp_pt
  have _ := unary_to_binary.comp hU_pt
  let P := qswParams n q m p alphaSq (qswBaseU n m p)
  have hP := qswParams_polyTime hn_pt hq_pt hm_pt hp_pt hα_pt hU_pt
  obtain ⟨O_sw, hev⟩ := qsw_eventually_coords_closeTo hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt O hU_pt
    hn_grow hp_pos hα hαq hg_ge (fun _ => le_rfl)
  refine ⟨fun inp => quantumTorusSIVPFromLWE P hP hn_pt hg_pt O_sw
      (2 ^ 36 * (qswBaseU n m p inp.secParam) ^ 8) 4 inp,
    isHybridQPTOn_quantumTorusSIVPFromLWE P hP hn_pt hg_pt O_sw
      (invEps := fun κ => 2 ^ 36 * (qswBaseU n m p κ) ^ 8) (by realize_ppt) (const 4), ?_⟩
  filter_upwards [hev, hγ] with κ ⟨hn36, _, _, hα0, hα1, _, hcoords⟩ hγκ hOκ B hB
  let B' := lllColsMatrix B
  obtain ⟨hB'_tbl, hB'_abs, hspan, -, -⟩ := lllColsMatrix_spec hB
  have hB' : B'.det ≠ 0 := abs_ne_zero.mp (hB'_abs ▸ abs_ne_zero.mpr hB)
  have hU1_nat : 1 ≤ qswBaseU n m p κ := by
    dsimp [qswBaseU]
    nlinarith
  set ε : ℝ := 1 / ((2 : ℝ) ^ 36 * (qswBaseU n m p κ : ℝ) ^ 8)
  have hε0 : 0 < ε := by positivity
  obtain ⟨(hε10 : ε ≤ 1 / 10), h4nδ⟩ := regevAsymp_sivp_eps_delta_bounds
    (Nat.le_mul_of_pos_right (n κ) (Nat.succ_pos _)) hU1_nat
  obtain ⟨hsc_ge, hsc2_fn⟩ := sivp_scaleSq_bounds (n := n κ) hα0
  set δ : ℝ := 1 / (512 * (qswBaseU n m p κ : ℝ))
  have hbase := sivpGridPMFOfDGS_isSolution_sivp_prob_ge (quantumTorusDGS P hP hn_pt hg_pt O_sw)
    ⌈4 * (n κ : ℚ) / alphaSq κ⌉₊ (2 ^ 36 * (qswBaseU n m p κ) ^ 8) 4 κ B' hB'
    (hsc2_fn (by omega) hα1) (by
      simp only [ε, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact (mul_one_div_cancel (by positivity)).ge) hε10 δ.toNNReal fun w hw1 hw_lo _ => by
        have hw_pos : 0 < w := Rat.cast_pos.mp (Real.sqrt_pos.mp (lt_of_lt_of_le one_pos hw1))
        have hcl := (hcoords hOκ hε0 le_rfl B hB w hw_pos
          ((mul_le_mul_of_nonneg_right hsc_ge (smoothingParameter_nonneg _ _)).trans hw_lo)).map
          (intTableMulVec (RowTable.ofMatrix B'))
        rw [PMF.map_comp, show intTableMulVec (RowTable.ofMatrix B') ∘
            (fun v : intLattice B' => List.ofFn fun j => (intLatticeBasis B' hB').repr v j) =
            intLatticeCoords from
              funext fun v => intTableMulVec_repr_eq_intLatticeCoords hB' v] at hcl
        simpa only [quantumTorusDGS_eq_map, ENNReal.ofReal, δ] using hcl
  rw [Real.coe_toNNReal δ (by positivity)] at hbase
  have hprob := sivp_prob_ge_of_dgsError (by omega) hα0 hα1 hε0.le hε10 h4nδ
  rw [quantumTorusSIVPFromLWE, regevSIVPFromDGS_eq]
  simp only [← hB'_tbl, RowTable.numRows_ofMatrix]
  exact (hprob.trans hbase).trans (toOuterMeasure_toReal_mono _ fun _ ⟨V, hV, hsol⟩ =>
    ⟨V, hV, sivp_isSolution_of_eq hspan _ _ _ (hsol.mono (sivp_factor_le_of_log_arg_le (by omega)
      hα1 hε0 (sweepTotalSamples_sivp_arg_le hn36) (by norm_num) (by norm_num) hγκ))⟩)

private theorem qsw_gapSVP_core [∀ κ, NeZero (q κ)] {γ : ℕ → ℝ}
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hp_pos : ∀ᶠ κ in atTop, 0 < p κ) (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ κ in atTop,
        ((7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤
          qTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (O.evalPMF κ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal := by
  obtain ⟨O_sw, hO_sw⟩ := qsw_exists_swept hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt O
  have hU_pt := qsw_baseU_polyTime hn_pt hm_pt hp_pt
  let P := qswParams n q m p alphaSq (qswBaseU n m p)
  have hP := qswParams_polyTime hn_pt hq_pt hm_pt hp_pt hα_pt hU_pt
  refine ⟨gapSVPOfBDDPMF (quantumTorusPrimalBDDFromLWE P hP hn_pt hg_pt O_sw) 4,
    isHybridQPTOn_gapSVPOfBDDPMF (isHybridQPTOn_quantumTorusPrimalBDDFromLWE P hP hn_pt hg_pt O_sw)
      (k := fun _ => 4) (const 4), ?_⟩
  filter_upwards [eventually_budget_le_two_pow 36 hU_pt hn_grow, hp_pos, hα, hαq, hg_ge, hγ] with
    κ ⟨hn36, hbud⟩ hpκ hα1 hαqκ hgκ hγκ hOκ B hB dSq hdSq
  have hα0 : 0 < alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge (by omega) hαqκ
  obtain ⟨hγ_sqrt, hγ1, hγ_sm⟩ := gapSVP_factor_bounds (by omega) hα1 hγκ
  refine GapSVP.isCorrect_prob_ge_of_yes_no hγ1 (by norm_num) (fun hyes => by
    have := gapSVPOfBDDPMF_yes_prob_ge (quantumTorusPrimalBDDFromLWE P hP hn_pt hg_pt O_sw)
      (by omega) 4 κ B hB hdSq hyes
    linarith [show (2 / 3 : ℝ) ≤ 1 - (2 / 3 : ℝ) ^ (4 : ℕ) by norm_num]) fun hno => ?_
  set U := qswBaseU n m p κ
  have hq2 : 2 ≤ q κ := two_le_q_of_alpha_mul_q_ge (by omega) hα1 hαqκ
  have hU1 : 1 ≤ U := Nat.mul_pos (by omega) (Nat.succ_pos _)
  obtain ⟨-, hε32, -⟩ := regevAsymp_tail_bounds hU1 hbud
  obtain ⟨hd'_pos, hd'_sqrt, -, hsmooth⟩ := gapSVP_no_primalBDD_bounds hdSq hγ_sqrt hγ_sm hno
  have herr := regevAsymp_gapSVP_bddErr_le (M := P.m κ) (U := U) le_rfl hU1 hbud
  have hno_p := gapSVPOfBDDPMF_no_prob_ge (quantumTorusPrimalBDDFromLWE P hP hn_pt hg_pt O_sw) 4 κ
    B hB hdSq hγ_sqrt hno (δ_BDD := 1 / 32 + 1 / 128) fun target hlen hval => by
      have : NeZero (P.q κ) := inferInstanceAs (NeZero (q κ))
      have hb := quantumTorusPrimalBDDFromLWE_isSolution_prob_ge P hP hn_pt hg_pt O_sw le_rfl hq2 B
        hB target hlen (64 * (n κ : ℚ) * dSq) hd'_pos hαqκ
        (alphaSq_lt_log_of_le_one (by positivity) hε32 hα1) hsmooth (hd'_sqrt.symm ▸ hval)
        (hO_sw κ hpκ hα0 hα1 hgκ hOκ)
      rw [hd'_sqrt] at hb
      exact (sub_le_sub_left herr 1).trans hb
  have h4 : (1 / 4 : ℝ) ^ n κ ≤ 1 / 256 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 4 ≤ n κ)).trans (by norm_num)
  rw [Nat.cast_ofNat] at hno_p
  linarith

end QuantumCircuitCore

public section PublicQuantumReductions

variable {n q m p : ℕ → ℕ} {alphaSq : ℕ → ℚ}
  (hn_pt : ComputableInPolyTime n encUnary encUnary)
  (hq_pt : ComputableInPolyTime q encUnary encNat)
  (hm_pt : ComputableInPolyTime m encUnary encUnary)
  (hp_pt : ComputableInPolyTime p encUnary encUnary)
  (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
  (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
  (hp_pos : ∀ᶠ κ in atTop, 0 < p κ)
  (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
  (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))

private theorem lift_unitary_torus {A : Type*} {Cert : A → Prop} {Q : A → ℕ → Prop}
    [∀ κ, NeZero (q κ)] {g : ℕ → ℕ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (F : UniformCircuitFamily)
    (hcore : ∀ O : QuantumLWESolverCircuit encUnary n q g m,
      ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
        ((7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤
          qTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (O.evalPMF κ)) → Q a κ) :
    ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
      ((p κ : ℝ)⁻¹ ≤
        qTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ)
          (quantumTorusLWESolverPMF F κ (n κ) (q κ) (g κ) (m κ))) → Q a κ := by
  obtain ⟨O, -, hO⟩ := exists_quantumLWESolverCircuit_of_uniformCircuitFamily
    (κ := id) (gOut := g) (sampleMap := fun _ x => x) id' hn_pt hq_pt hg_pt hg_pt hm_pt (snd _ _) F
  obtain ⟨a, ha, hev⟩ := hcore O
  refine ⟨a, ha, hev.mono fun κ hκ hF => hκ <|
    (mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg _)) (by norm_num)).trans ?_⟩
  have heq : ∀ (X : Fin (m κ) → (Fin (n κ) → ZMod (q κ)) × ZMod (q κ * 2 ^ g κ)),
      O.evalPMF κ (List.ofFn fun i => torusGridSampleToList (X i)) =
        quantumTorusLWESolverPMF F κ (n κ) (q κ) (g κ) (m κ)
          (List.ofFn fun i => torusGridSampleToList (X i)) := fun X =>
    hO κ _ (List.length_ofFn ..) fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨by simp [torusGridSampleToList], fun v hv => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
        exact ZMod.val_lt _, ZMod.val_lt _⟩
  simpa only [qTorusAvgProb, heq] using hF

private theorem lift_unitary_avg {A : Type*} {Cert : A → Prop} {Q : A → ℕ → Prop}
    [∀ κ, NeZero (q κ)]
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hp_pt : ComputableInPolyTime p encUnary encUnary)
    (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hp_pos : ∀ᶠ κ in atTop, 0 < p κ)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (F : UniformCircuitFamily)
    (hcore : ∀ (g : ℕ → ℕ), ComputableInPolyTime g encUnary encUnary →
      (∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ) →
      ∀ O : QuantumLWESolverCircuit encUnary n q g m,
        ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
          ((7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤
            qTorusAvgProb (n κ) (q κ) (g κ) (m κ) (alphaSq κ) (O.evalPMF κ)) → Q a κ) :
    ∃ a : A, Cert a ∧ ∀ᶠ κ in atTop,
      ((p κ : ℝ)⁻¹ ≤
        (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
          (PMF.pi fun _ : Fin (m κ) =>
              discreteLWESample (q κ) s' (roundedGaussian (q κ) √(alphaSq κ : ℝ))).bind fun X =>
            (quantumTorusLWESolverPMF F κ (n κ) (q κ) 0 (m κ)
              (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
              decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
      Q a κ := by
  obtain ⟨O, hO⟩ := exists_discretizedQuantumLWESolverCircuit hn_pt hq_pt hm_pt hp_pt hα_pt F
  obtain ⟨a, ha, hev⟩ := hcore _ (computableInPolyTime_sweepGridDepth hm_pt hp_pt hα_pt)
    (Eventually.of_forall fun _ => le_rfl) O
  refine ⟨a, ha, ?_⟩
  filter_upwards [hev, hp_pos, hαq, hn_grow 1, eventually_ge_atTop 1] with κ hκ hpκ hαqκ hn1 hκ1 hF
  have hlog1 : 1 ≤ Nat.log 2 (κ + 1) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  exact hκ (hO κ hpκ (alphaSq_pos_of_alpha_mul_q_ge (by nlinarith) hαqκ) hF)

include hn_pt hq_pt hm_pt hp_pt hα_pt hn_grow hp_pos hα hαq

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `DGS` reduction with `2 * √n` threshold (not `√(2 * n)`) from a
single-width `1 / poly`-success unitary `UniformCircuitFamily` discrete fine-grid torus
search-LWE solver. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem exists_hybridQPT_dgs_of_singleWidth_quantumTorusLWE [∀ κ, NeZero (q κ)] {g invErr : ℕ → ℕ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (F : UniformCircuitFamily) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                torusGridLWESample (q κ) (g κ) s'
                  (torusGridGaussian (q κ) (g κ) √(alphaSq κ : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F κ (n κ) (q κ) (g κ) (m κ)
                (List.ofFn fun i => torusGridSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) :=
  lift_unitary_torus hn_pt hq_pt hg_pt hm_pt F fun O =>
    qsw_dgs_core hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt O hinvErr_pt hn_grow hp_pos hα hαq hg_ge

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `DGS` reduction with `2 * √n` threshold (not `√(2 * n)`) from a
single-width `1 / poly`-success unitary `UniformCircuitFamily` discrete rounded-Gaussian
search-LWE solver. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem exists_hybridQPT_dgs_of_singleWidth_quantumAvgSearchLWE [∀ κ, NeZero (q κ)]
    {invErr : ℕ → ℕ} (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (F : UniformCircuitFamily) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                discreteLWESample (q κ) s' (roundedGaussian (q κ) √(alphaSq κ : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F κ (n κ) (q κ) 0 (m κ)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) :=
  lift_unitary_avg hn_pt hq_pt hm_pt hp_pt hα_pt hn_grow hp_pos hαq F fun _ hg_pt hg_ge O =>
    qsw_dgs_core hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt O hinvErr_pt hn_grow hp_pos hα hαq hg_ge

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `SIVP_{ω((n / α) √(log κ))}` reduction (explicitly at factor
`16 * (n / α) * √(log (n * (m + 1) * (p + 1) + 2))`) from a single-width `1 / poly`-success
unitary `UniformCircuitFamily` discrete fine-grid torus search-LWE solver. -/
theorem exists_hybridQPT_sivp_of_singleWidth_quantumTorusLWE [∀ κ, NeZero (q κ)] {g : ℕ → ℕ}
    {γ : ℕ → ℝ} (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (hγ : ∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ κ)
    (F : UniformCircuitFamily) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                torusGridLWESample (q κ) (g κ) s'
                  (torusGridGaussian (q κ) (g κ) √(alphaSq κ : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F κ (n κ) (q κ) (g κ) (m κ)
                (List.ofFn fun i => torusGridSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal :=
  lift_unitary_torus hn_pt hq_pt hg_pt hm_pt F fun O =>
    qsw_sivp_core hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt O hn_grow hp_pos hα hαq hg_ge hγ

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `SIVP_{ω((n / α) √(log κ))}` reduction (explicitly at factor
`16 * (n / α) * √(log (n * (m + 1) * (p + 1) + 2))`) from a single-width `1 / poly`-success
unitary `UniformCircuitFamily` discrete rounded-Gaussian search-LWE solver. -/
theorem exists_hybridQPT_sivp_of_singleWidth_quantumAvgSearchLWE [∀ κ, NeZero (q κ)] {γ : ℕ → ℝ}
    (hγ : ∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ κ)
    (F : UniformCircuitFamily) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                discreteLWESample (q κ) s' (roundedGaussian (q κ) √(alphaSq κ : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F κ (n κ) (q κ) 0 (m κ)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal :=
  lift_unitary_avg hn_pt hq_pt hm_pt hp_pt hα_pt hn_grow hp_pos hαq F fun _ hg_pt hg_ge O =>
    qsw_sivp_core hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt O hn_grow hp_pos hα hαq hg_ge hγ

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `GapSVP_{O(n / α)}` reduction from a single-width `1 / poly`-success
unitary `UniformCircuitFamily` discrete fine-grid torus search-LWE solver. -/
theorem exists_hybridQPT_gapSVP_of_singleWidth_quantumTorusLWE [∀ κ, NeZero (q κ)] {g : ℕ → ℕ}
    {γ : ℕ → ℝ} (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (F : UniformCircuitFamily) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                torusGridLWESample (q κ) (g κ) s'
                  (torusGridGaussian (q κ) (g κ) √(alphaSq κ : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F κ (n κ) (q κ) (g κ) (m κ)
                (List.ofFn fun i => torusGridSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal :=
  lift_unitary_torus hn_pt hq_pt hg_pt hm_pt F fun O =>
    qsw_gapSVP_core hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt O hn_grow hp_pos hα hαq hg_ge hγ

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `GapSVP_{O(n / α)}` reduction from a single-width `1 / poly`-success
unitary `UniformCircuitFamily` discrete rounded-Gaussian search-LWE solver. -/
theorem exists_hybridQPT_gapSVP_of_singleWidth_quantumAvgSearchLWE [∀ κ, NeZero (q κ)] {γ : ℕ → ℝ}
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (F : UniformCircuitFamily) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                discreteLWESample (q κ) s' (roundedGaussian (q κ) √(alphaSq κ : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F κ (n κ) (q κ) 0 (m κ)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal :=
  lift_unitary_avg hn_pt hq_pt hm_pt hp_pt hα_pt hn_grow hp_pos hαq F fun _ hg_pt hg_ge O =>
    qsw_gapSVP_core hn_pt hq_pt hg_pt hm_pt hp_pt hα_pt O hn_grow hp_pos hα hαq hg_ge hγ

/-! #### General `UniformChannelCircuitFamily` Reductions -/

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `DGS` reduction with `2 * √n` threshold (not `√(2 * n)`) from a
single-width `1 / poly`-success general `UniformChannelCircuitFamily` discrete fine-grid torus
search-LWE solver. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem exists_hybridQPT_dgs_of_singleWidth_channelTorusLWE [∀ κ, NeZero (q κ)] {g invErr : ℕ → ℕ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (F : UniformChannelCircuitFamily) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤ channelTorusLWEAvgProb F κ (n κ) (q κ) (g κ) (m κ) (alphaSq κ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) := by
  simp_rw [channelTorusLWEAvgProb_eq_toCircuitFamily]
  exact exists_hybridQPT_dgs_of_singleWidth_quantumTorusLWE hn_pt hq_pt hm_pt hp_pt hα_pt hn_grow
    hp_pos hα hαq hg_pt hinvErr_pt hg_ge F.toCircuitFamily

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `DGS` reduction with `2 * √n` threshold (not `√(2 * n)`) from a
single-width `1 / poly`-success general `UniformChannelCircuitFamily` discrete rounded-Gaussian
search-LWE solver. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem exists_hybridQPT_dgs_of_singleWidth_channelAvgSearchLWE [∀ κ, NeZero (q κ)]
    {invErr : ℕ → ℕ} (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (F : UniformChannelCircuitFamily) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤ channelAvgSearchLWEProb F κ (n κ) (q κ) (m κ) (alphaSq κ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ (w : ℚ) (hw : 0 < w),
          2 * √(n κ : ℝ) / √(alphaSq κ : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n κ) ≤ √(w : ℝ) →
          CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr κ : ℝ) + 1))) := by
  simp_rw [channelAvgSearchLWEProb_eq_toCircuitFamily]
  exact exists_hybridQPT_dgs_of_singleWidth_quantumAvgSearchLWE hn_pt hq_pt hm_pt hp_pt hα_pt
    hn_grow hp_pos hα hαq hinvErr_pt F.toCircuitFamily

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `SIVP_{ω((n / α) √(log κ))}` reduction (explicitly at factor
`16 * (n / α) * √(log (n * (m + 1) * (p + 1) + 2))`) from a single-width `1 / poly`-success
general `UniformChannelCircuitFamily` discrete fine-grid torus search-LWE solver. -/
theorem exists_hybridQPT_sivp_of_singleWidth_channelTorusLWE [∀ κ, NeZero (q κ)] {g : ℕ → ℕ}
    {γ : ℕ → ℝ} (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (hγ : ∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ κ)
    (F : UniformChannelCircuitFamily) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤ channelTorusLWEAvgProb F κ (n κ) (q κ) (g κ) (m κ) (alphaSq κ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal := by
  simp_rw [channelTorusLWEAvgProb_eq_toCircuitFamily]
  exact exists_hybridQPT_sivp_of_singleWidth_quantumTorusLWE hn_pt hq_pt hm_pt hp_pt hα_pt hn_grow
    hp_pos hα hαq hg_pt hg_ge hγ F.toCircuitFamily

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `SIVP_{ω((n / α) √(log κ))}` reduction (explicitly at factor
`16 * (n / α) * √(log (n * (m + 1) * (p + 1) + 2))`) from a single-width `1 / poly`-success
general `UniformChannelCircuitFamily` discrete rounded-Gaussian search-LWE solver. -/
theorem exists_hybridQPT_sivp_of_singleWidth_channelAvgSearchLWE [∀ κ, NeZero (q κ)] {γ : ℕ → ℝ}
    (hγ : ∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ κ)
    (F : UniformChannelCircuitFamily) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤ channelAvgSearchLWEProb F κ (n κ) (q κ) (m κ) (alphaSq κ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal := by
  simp_rw [channelAvgSearchLWEProb_eq_toCircuitFamily]
  exact exists_hybridQPT_sivp_of_singleWidth_quantumAvgSearchLWE hn_pt hq_pt hm_pt hp_pt hα_pt
    hn_grow hp_pos hα hαq hγ F.toCircuitFamily

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `GapSVP_{O(n / α)}` reduction from a single-width `1 / poly`-success
general `UniformChannelCircuitFamily` discrete fine-grid torus search-LWE solver. -/
theorem exists_hybridQPT_gapSVP_of_singleWidth_channelTorusLWE [∀ κ, NeZero (q κ)] {g : ℕ → ℕ}
    {γ : ℕ → ℝ} (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hg_ge : ∀ᶠ κ in atTop, sweepGridDepth (m κ) (p κ) (alphaSq κ) ≤ g κ)
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (F : UniformChannelCircuitFamily) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤ channelTorusLWEAvgProb F κ (n κ) (q κ) (g κ) (m κ) (alphaSq κ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal := by
  simp_rw [channelTorusLWEAvgProb_eq_toCircuitFamily]
  exact exists_hybridQPT_gapSVP_of_singleWidth_quantumTorusLWE hn_pt hq_pt hm_pt hp_pt hα_pt hn_grow
    hp_pos hα hαq hg_pt hg_ge hγ F.toCircuitFamily

/-- Unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]): asymptotic
`IsHybridQPTOn` (not `BQP`) `GapSVP_{O(n / α)}` reduction from a single-width `1 / poly`-success
general `UniformChannelCircuitFamily` discrete rounded-Gaussian search-LWE solver. -/
theorem exists_hybridQPT_gapSVP_of_singleWidth_channelAvgSearchLWE [∀ κ, NeZero (q κ)] {γ : ℕ → ℝ}
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (F : UniformChannelCircuitFamily) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ κ in atTop,
        ((p κ : ℝ)⁻¹ ≤ channelAvgSearchLWEProb F κ (n κ) (q κ) (m κ) (alphaSq κ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal := by
  simp_rw [channelAvgSearchLWEProb_eq_toCircuitFamily]
  exact exists_hybridQPT_gapSVP_of_singleWidth_quantumAvgSearchLWE hn_pt hq_pt hm_pt hp_pt hα_pt
    hn_grow hp_pos hα hαq hγ F.toCircuitFamily

end PublicQuantumReductions

end AsymptoticQuantumReductions

end Cslib.Crypto
