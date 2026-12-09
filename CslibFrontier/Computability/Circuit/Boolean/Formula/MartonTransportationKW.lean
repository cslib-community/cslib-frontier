/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Probability.MartonTransportation
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Marton–Talagrand $T_1$ 1-Round Contraction on Karchmer–Wigderson Rectangles

Worst-case Dodis–Ostrovsky–Reyzin–Smith (DORS) / Sibson maximal leakage collapses identically to
`log₂ |L|` on every finite partition of a nonempty domain, erasing all combinatorial rectangle
geometry [DodisOstrovskyReyzinSmith2008]. In contrast, pinning a prior lifted distribution
`liftedBlockPMF μ_out ν` over outer Karchmer–Wigderson witnesses `θ ∈ Θ` and joint inner block
fibers `PMF.pi (ν θ)` (`∀ i : ι, α i`, where `α i` may hold correlated Alice–Bob block pairs
`(X_i, Y_i)`) preserves exact rectangle mass and multi-block Hamming geometry across communication
rounds [KarchmerWigderson1990], [KarchmerRazWigderson1995]:

1. **Exact 1-round KL split & outer/inner conservation (`expected_eventKL_step_eq`,
   `eventKL_liftedBlockPMF_eq_outer_add_inner`, `expected_innerEventKL_step_le`):**
   Splitting any supported event or combinatorial rectangle `R` by a 1-bit message `msg` (whether
   Alice sends `send : X → Bool` splitting `A ×ˢ B` into `A₀ ×ˢ B` and `A₁ ×ˢ B`, or Bob sends
   `send : Y → Bool` splitting `A ×ˢ B` into `A ×ˢ B₀` and `A ×ˢ B₁`) increases expected
   prior-pinned divergence by **exactly** `binaryNatEntropy q ≤ Real.log 2` (`1` bit). Moreover,
   total divergence decomposes into outer witness KL plus expected prior-pinned inner block KL, the
   1-round outer increment `Δ_out` is nonnegative (`outerEventKL_le_expected_step`), and hence the
   expected inner block KL increases by at most `binaryNatEntropy q - Δ_out ≤ Real.log 2`.

2. **Weighted Marton–Talagrand $T_1$ 1-round & $d$-round KW rectangle contraction
   (`expected_martonRectTransportSq_step_le`, `expected_martonRectTransport1_step_le`,
   `expected_martonRectTransport1_protocol_leaves_le`):**
   Applying `MartonTransportation.sq_weightedWasserstein1_pi_le` fiberwise with any nonnegative
   coordinate weights `w : Θ → ι → ℝ` satisfying `∑ i, (w θ i)² ≤ σSq` bounds the 1-round expected
   weighted $W_1$ transportation potential after any Alice or Bob message by
   `√(σSq * (innerEventKL R + binaryNatEntropy q) / 2) ≤
    √(σSq * (innerEventKL R + Real.log 2) / 2)`.
   With uniform weights `activeUniformWeight (S θ)` on `k` active differing outer blocks (`σSq =
   1 / k`), a 1-round step from the root prior contracts expected weighted $W_1$ distance by
   `1 / √k` to at most `√(Real.log 2 / (2 * k))` (`one_round_active_block_contraction`), and a
   depth-`d` deterministic `Protocol` achieves leafwise expected weighted $W_1$ at most
   `√(σSq * d * Real.log 2 / 2)`.

3. **Singleton-spike suppression & concrete 2-bit `KW_{parity 2}` contraction check
   (`expected_transport_singleton_spike_le`, `solves_pXor2`,
   `expected_transport_twoBit_protocol_lt_half`, `no_twoBit_protocol_all_blocks_differsAt`):**
   - Isolating a singleton corner `{z₀}` on `{0, 1}^m` (where Sibson maximal leakage spikes to `1`
     bit for every `m`) produces expected Marton $T_1$ shift at most
     `√(binaryNatEntropy ((2 ^ m : ℝ)⁻¹) / (2 * m))`.
   - On `m` independent copies of `KW_{parity 2}`, `pXor2` solves a single block in `2` bits
     (`depth = 2`, `leafCount = 4`), whereas **every** 2-bit protocol (`p.depth ≤ 2`) satisfies
     strict contraction `< 1 / 2` across `m ≥ 3` blocks (`√(Real.log 2 / m) < 1 / 2`) and therefore
     cannot resolve `DiffersAt` simultaneously across `m ≥ 3` blocks.

## Main definitions

* `Cslib.Circuits.Boolean.binaryNatEntropy`: binary Shannon entropy `-q ln q - (1 - q) ln (1 - q)`
  in nats.
* `Cslib.Circuits.Boolean.eventKL`, `Cslib.Circuits.Boolean.liftedBlockPMF`,
  `Cslib.Circuits.Boolean.outerEventKL`, `Cslib.Circuits.Boolean.innerEventKL`: prior-pinned
  conditional KL divergence and its outer/inner decomposition on lifted block distributions.
* `Cslib.Circuits.Boolean.martonRectTransport1`, `Cslib.Circuits.Boolean.martonRectTransportSq`,
  `Cslib.Circuits.Boolean.activeUniformWeight`: fiber-averaged weighted $W_1$ rectangle potentials
  and uniform active-block weights.
* `Cslib.Circuits.Boolean.protocolLeafEvent`, `Cslib.Circuits.Boolean.pXor2`,
  `Cslib.Circuits.Boolean.parity2KWPMF`: deterministic protocol leaf events and the concrete 2-bit
  `KW_{parity 2}` protocol and hard distribution.

## Main results

* `Cslib.Circuits.Boolean.expected_eventKL_step_eq`: exact 1-round KL split identity.
* `Cslib.Circuits.Boolean.eventKL_liftedBlockPMF_eq_outer_add_inner`,
  `Cslib.Circuits.Boolean.outerEventKL_le_expected_step`,
  `Cslib.Circuits.Boolean.expected_innerEventKL_step_le`: prior-pinned outer/inner KL conservation
  and 1-round inner KL contraction.
* `Cslib.Circuits.Boolean.expected_martonRectTransportSq_step_le`,
  `Cslib.Circuits.Boolean.expected_martonRectTransport1_step_le`,
  `Cslib.Circuits.Boolean.one_round_active_block_contraction`: 1-round weighted Marton–Talagrand
  $T_1$ contraction on KW rectangles.
* `Cslib.Circuits.Boolean.expected_martonRectTransport1_protocol_leaves_le`: $d$-round deterministic
  protocol leaf contraction.
* `Cslib.Circuits.Boolean.expected_transport_singleton_spike_le`: singleton-spike suppression
  contrasting with `CONJ-12` Sibson collapse.
* `Cslib.Circuits.Boolean.solves_pXor2`,
  `Cslib.Circuits.Boolean.expected_transport_twoBit_protocol_lt_half`,
  `Cslib.Circuits.Boolean.no_twoBit_protocol_all_blocks_differsAt`: concrete 2-bit `KW_{parity 2}`
  protocol verification and multi-block contraction impossibility for `m ≥ 3`.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
* [Y. Dodis, R. Ostrovsky, L. Reyzin, and A. Smith, *Fuzzy Extractors: How to Generate Strong Keys
  from Biometrics and Other Noisy Data*][DodisOstrovskyReyzinSmith2008]
* [M. Karchmer and A. Wigderson, *Monotone Circuits for Connectivity Require Super-Logarithmic
  Depth*][KarchmerWigderson1990]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF Finset MeasureTheory
open scoped BigOperators ENNReal Cslib.Circuits Cslib.Probability.PMF

/-! ### Section 1: Binary nat entropy and 1-round event-split KL identity -/

/-- Binary Shannon entropy `-q * ln q - (1 - q) * ln (1 - q)` in nats. -/
noncomputable def binaryNatEntropy (q : ℝ) : ℝ :=
  Real.negMulLog q + Real.negMulLog (1 - q)

@[simp] theorem binaryNatEntropy_zero : binaryNatEntropy 0 = 0 := by
  simp [binaryNatEntropy]

@[simp] theorem binaryNatEntropy_one : binaryNatEntropy 1 = 0 := by
  simp [binaryNatEntropy]

theorem binaryNatEntropy_symm (q : ℝ) : binaryNatEntropy (1 - q) = binaryNatEntropy q := by
  unfold binaryNatEntropy
  rw [sub_sub_cancel, add_comm]

theorem binaryNatEntropy_half : binaryNatEntropy (1 / 2) = Real.log 2 := by
  unfold binaryNatEntropy Real.negMulLog
  rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  ring

theorem binaryNatEntropy_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ binaryNatEntropy q :=
  add_nonneg (Real.negMulLog_nonneg hq0 hq1) (Real.negMulLog_nonneg (by linarith) (by linarith))

/-- Universal 1-bit ceiling `binaryNatEntropy q ≤ Real.log 2` for `q ∈ [0, 1]`. -/
theorem binaryNatEntropy_le_log_two {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binaryNatEntropy q ≤ Real.log 2 := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  rcases hq1.eq_or_lt with rfl | hq_lt
  · simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have ht1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos two_pos hq_pos))) hq_pos.le
  have ht2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos two_pos h1q))) h1q.le
  rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hq_pos.ne'] at ht1
  rw [one_div, Real.log_inv, Real.log_mul two_ne_zero h1q.ne'] at ht2
  have hc1 : q * ((2 * q)⁻¹ - 1) = 1 / 2 - q := by field_simp [hq_pos.ne']
  have hc2 : (1 - q) * ((2 * (1 - q))⁻¹ - 1) = 1 / 2 - (1 - q) := by field_simp [h1q.ne']
  unfold binaryNatEntropy Real.negMulLog
  linarith

/-- Rational telescoping upper bound `Real.log 2 < 3 / 4` (via
`2 = (6/5) * (7/6) * (8/7) * (9/8) * (10/9)` and `ln x ≤ x - 1`), used for concrete `m ≥ 3`
2-bit protocol contraction without external numeric tables. -/
theorem log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have h2 : (2 : ℝ) = (6 / 5) * (7 / 6) * (8 / 7) * (9 / 8) * (10 / 9) := by norm_num
  rw [h2, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have b1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)
  have b2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 6)
  have b3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)
  have b4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  have b5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
  linarith

/-- False-branch sub-event `R ∩ {z | msg z = false}` of a 1-bit communication step. -/
def splitFalse {Ω : Type*} (R : Set Ω) (msg : Ω → Bool) : Set Ω :=
  R ∩ {z | msg z = false}

/-- True-branch sub-event `R ∩ {z | msg z = true}` of a 1-bit communication step. -/
def splitTrue {Ω : Type*} (R : Set Ω) (msg : Ω → Bool) : Set Ω :=
  R ∩ {z | msg z = true}

/-- Conditional true-branch probability `Pr_{μ | R}[msg = true]`. -/
noncomputable def stepTrueProb {Ω : Type*} (μ : PMF Ω) (R : Set Ω)
    (hR : ∃ z ∈ R, z ∈ μ.support) (msg : Ω → Bool) : ℝ :=
  ((μ.filter R hR).toOuterMeasure {z | msg z = true}).toReal

theorem stepTrueProb_nonneg {Ω : Type*} (μ : PMF Ω) (R : Set Ω)
    (hR : ∃ z ∈ R, z ∈ μ.support) (msg : Ω → Bool) :
    0 ≤ stepTrueProb μ R hR msg :=
  ENNReal.toReal_nonneg

theorem stepTrueProb_le_one {Ω : Type*} (μ : PMF Ω) (R : Set Ω)
    (hR : ∃ z ∈ R, z ∈ μ.support) (msg : Ω → Bool) :
    stepTrueProb μ R hR msg ≤ 1 :=
  toOuterMeasure_toReal_le_one _ _

theorem toOuterMeasure_splitTrue_eq {Ω : Type*} (μ : PMF Ω) (R : Set Ω)
    (hR : ∃ z ∈ R, z ∈ μ.support) (msg : Ω → Bool) :
    (μ.toOuterMeasure (splitTrue R msg)).toReal =
      stepTrueProb μ R hR msg * (μ.toOuterMeasure R).toReal := by
  have h := congrArg ENNReal.toReal (toOuterMeasure_filter_mul_eq_inter μ R {z | msg z = true} hR)
  rw [ENNReal.toReal_mul] at h
  exact h.symm

theorem toOuterMeasure_splitFalse_add_splitTrue {Ω : Type*} [Finite Ω] (μ : PMF Ω) (R : Set Ω)
    (msg : Ω → Bool) :
    (μ.toOuterMeasure (splitFalse R msg)).toReal +
      (μ.toOuterMeasure (splitTrue R msg)).toReal = (μ.toOuterMeasure R).toReal := by
  classical
  let := Fintype.ofFinite Ω
  simp only [toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ R <;> cases hm : msg z <;> simp [splitFalse, splitTrue, hz, hm]

theorem toOuterMeasure_splitFalse_eq {Ω : Type*} [Finite Ω] (μ : PMF Ω) (R : Set Ω)
    (hR : ∃ z ∈ R, z ∈ μ.support) (msg : Ω → Bool) :
    (μ.toOuterMeasure (splitFalse R msg)).toReal =
      (1 - stepTrueProb μ R hR msg) * (μ.toOuterMeasure R).toReal := by
  have hsum := toOuterMeasure_splitFalse_add_splitTrue μ R msg
  have ht := toOuterMeasure_splitTrue_eq μ R hR msg
  linarith

open Classical in
/-- Prior-pinned conditional KL divergence `klSum (μ.filter R hR) μ` of an event `R` (or `0` when
`R` has zero mass under `μ`). -/
noncomputable def eventKL {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (R : Set Ω) : ℝ :=
  if hR : ∃ z ∈ R, z ∈ μ.support then klSum (μ.filter R hR) μ else 0

theorem eventKL_of_pos {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (R : Set Ω)
    (hR : ∃ z ∈ R, z ∈ μ.support) :
    eventKL μ R = Real.log (1 / (μ.toOuterMeasure R).toReal) := by
  simp only [eventKL, hR, dite_true, klSum_filter_eq]

theorem eventKL_nonneg {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (R : Set Ω) :
    0 ≤ eventKL μ R := by
  unfold eventKL
  split_ifs with hR
  · refine klSum_nonneg ?_
    rw [PMF.support_filter]
    exact Set.inter_subset_right
  · exact le_rfl

@[simp] theorem eventKL_univ {Ω : Type*} [Fintype Ω] (μ : PMF Ω) :
    eventKL μ Set.univ = 0 := by
  obtain ⟨z, hz⟩ := μ.support_nonempty
  have huniv : ∃ a ∈ (Set.univ : Set Ω), a ∈ μ.support := ⟨z, Set.mem_univ z, hz⟩
  rw [eventKL_of_pos μ Set.univ huniv,
    show (μ.toOuterMeasure Set.univ).toReal = 1 by
      rw [(μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _), ENNReal.toReal_one],
    div_one, Real.log_one]

/-- Helper evaluating `p_branch * eventKL μ R_branch` uniformly whether `p_branch = 0` or `> 0`. -/
private theorem mul_eventKL_eq_negMulLog_sub {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    {R Rb : Set Ω} {q : ℝ} (hR_pos : 0 < (μ.toOuterMeasure R).toReal) (hq0 : 0 ≤ q)
    (hRb : (μ.toOuterMeasure Rb).toReal = q * (μ.toOuterMeasure R).toReal) :
    q * eventKL μ Rb = Real.negMulLog q + q * Real.log (1 / (μ.toOuterMeasure R).toReal) := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · simp
  have hRb_pos : 0 < (μ.toOuterMeasure Rb).toReal := by rw [hRb]; exact mul_pos hq_pos hR_pos
  have hRb_supp : ∃ z ∈ Rb, z ∈ μ.support := (toOuterMeasure_toReal_pos_iff μ Rb).mp hRb_pos
  rw [eventKL_of_pos μ Rb hRb_supp, hRb, one_div, mul_inv,
    Real.log_mul (inv_ne_zero hq_pos.ne') (inv_ne_zero hR_pos.ne'), Real.log_inv, ← one_div]
  unfold Real.negMulLog
  ring

/-- **Exact 1-round prior-pinned KL step identity**: splitting any supported event `R` by `msg`
increases expected conditional KL divergence by `binaryNatEntropy (stepTrueProb μ R hR msg)`. -/
theorem expected_eventKL_step_eq {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (R : Set Ω)
    (hR : ∃ z ∈ R, z ∈ μ.support) (msg : Ω → Bool) :
    (1 - stepTrueProb μ R hR msg) * eventKL μ (splitFalse R msg) +
      stepTrueProb μ R hR msg * eventKL μ (splitTrue R msg) =
      eventKL μ R + binaryNatEntropy (stepTrueProb μ R hR msg) := by
  have hR_pos : 0 < (μ.toOuterMeasure R).toReal := (toOuterMeasure_toReal_pos_iff μ R).mpr hR
  set q := stepTrueProb μ R hR msg
  have hq0 : 0 ≤ q := stepTrueProb_nonneg μ R hR msg
  have hq1 : q ≤ 1 := stepTrueProb_le_one μ R hR msg
  have hf := mul_eventKL_eq_negMulLog_sub μ hR_pos (sub_nonneg.mpr hq1)
    (toOuterMeasure_splitFalse_eq μ R hR msg)
  have ht := mul_eventKL_eq_negMulLog_sub μ hR_pos hq0
    (toOuterMeasure_splitTrue_eq μ R hR msg)
  rw [hf, ht, eventKL_of_pos μ R hR]
  unfold binaryNatEntropy
  ring

/-- Mass-weighted conditional KL `(μ.toOuterMeasure R).toReal * eventKL μ R`, which satisfies the
1-round step bound unconditionally (including on empty/zero-mass branches). -/
noncomputable def weightedEventKL {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (R : Set Ω) : ℝ :=
  (μ.toOuterMeasure R).toReal * eventKL μ R

theorem weightedEventKL_step_le {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (R : Set Ω)
    (msg : Ω → Bool) :
    weightedEventKL μ (splitFalse R msg) + weightedEventKL μ (splitTrue R msg) ≤
      weightedEventKL μ R + (μ.toOuterMeasure R).toReal * Real.log 2 := by
  by_cases hR : ∃ z ∈ R, z ∈ μ.support
  · have hR_pos : 0 < (μ.toOuterMeasure R).toReal := (toOuterMeasure_toReal_pos_iff μ R).mpr hR
    have hbin := binaryNatEntropy_le_log_two (stepTrueProb_nonneg μ R hR msg)
      (stepTrueProb_le_one μ R hR msg)
    have heq := expected_eventKL_step_eq μ R hR msg
    unfold weightedEventKL
    rw [toOuterMeasure_splitFalse_eq μ R hR msg, toOuterMeasure_splitTrue_eq μ R hR msg]
    nlinarith
  · have hR0 : (μ.toOuterMeasure R).toReal = 0 :=
      le_antisymm (le_of_not_gt fun hp => hR ((toOuterMeasure_toReal_pos_iff μ R).mp hp))
        ENNReal.toReal_nonneg
    have hF0 : (μ.toOuterMeasure (splitFalse R msg)).toReal = 0 :=
      le_antisymm ((toOuterMeasure_toReal_mono μ Set.inter_subset_left).trans_eq hR0)
        ENNReal.toReal_nonneg
    have hT0 : (μ.toOuterMeasure (splitTrue R msg)).toReal = 0 :=
      le_antisymm ((toOuterMeasure_toReal_mono μ Set.inter_subset_left).trans_eq hR0)
        ENNReal.toReal_nonneg
    unfold weightedEventKL
    rw [hR0, hF0, hT0]
    simp

/-! ### Section 2: Prior-pinned lifted block distributions & outer/inner KL conservation -/

section LiftedBlock

variable {Θ ι : Type*} [Fintype Θ] [DecidableEq ι] [Fintype ι]
  {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Prior-pinned lifted block distribution: draws outer witness `θ ~ μ_out` and conditioned on `θ`
draws `m` independent block fibers `z ~ PMF.pi (ν θ)` (where each `α i` may hold a joint
non-product Alice–Bob inner block pair `(X_i, Y_i)`, avoiding marginal prior-collapse). -/
noncomputable def liftedBlockPMF (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i)) :
    PMF (Θ × (∀ i, α i)) :=
  μ_out.bind fun θ => (PMF.pi (ν θ)).map (θ, ·)

open Classical in
/-- Outer witness KL divergence `D(P_{Θ | R} ‖ μ_out)` on an event `R`. -/
noncomputable def outerEventKL (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i))
    (R : Set (Θ × (∀ i, α i))) : ℝ :=
  if hR : ∃ z ∈ R, z ∈ (liftedBlockPMF μ_out ν).support then
    klSum (((liftedBlockPMF μ_out ν).filter R hR).map Prod.fst) μ_out
  else 0

open Classical in
/-- Expected prior-pinned inner block KL divergence `E_{θ ~ P_{Θ | R}}[D(P_{Z | R, θ} ‖ pi (ν θ))]`
on an event `R`. -/
noncomputable def innerEventKL (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i))
    (R : Set (Θ × (∀ i, α i))) : ℝ :=
  if hR : ∃ z ∈ R, z ∈ (liftedBlockPMF μ_out ν).support then
    let Q := (liftedBlockPMF μ_out ν).filter R hR
    ∑ θ, ((Q.map Prod.fst) θ).toReal * klSum (conditionalSnd Q θ) (PMF.pi (ν θ))
  else 0

/-- **Exact prior-pinned outer + inner KL chain rule**: `eventKL (liftedBlockPMF μ_out ν) R` splits
into `outerEventKL` plus `innerEventKL`. -/
theorem eventKL_liftedBlockPMF_eq_outer_add_inner (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i))
    (R : Set (Θ × (∀ i, α i))) :
    eventKL (liftedBlockPMF μ_out ν) R = outerEventKL μ_out ν R + innerEventKL μ_out ν R := by
  unfold eventKL outerEventKL innerEventKL
  split_ifs with hR
  · have hsupp : ((liftedBlockPMF μ_out ν).filter R hR).support ⊆
        (μ_out.bind fun θ => (PMF.pi (ν θ)).map (θ, ·)).support := by
      rw [PMF.support_filter]; exact Set.inter_subset_right
    exact klSum_pair_bind_eq _ μ_out (fun θ => PMF.pi (ν θ)) hsupp
  · simp

theorem outerEventKL_nonneg (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i))
    (R : Set (Θ × (∀ i, α i))) :
    0 ≤ outerEventKL μ_out ν R := by
  unfold outerEventKL
  split_ifs with hR
  · have hsupp : ((liftedBlockPMF μ_out ν).filter R hR).support ⊆
        (μ_out.bind fun θ => (PMF.pi (ν θ)).map (θ, ·)).support := by
      rw [PMF.support_filter]; exact Set.inter_subset_right
    exact klSum_nonneg (support_fst_and_conditionalSnd_of_pair_bind hsupp).1
  · exact le_rfl

theorem innerEventKL_nonneg (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i))
    (R : Set (Θ × (∀ i, α i))) :
    0 ≤ innerEventKL μ_out ν R := by
  unfold innerEventKL
  split_ifs with hR
  · dsimp only
    have hsupp : ((liftedBlockPMF μ_out ν).filter R hR).support ⊆
        (μ_out.bind fun θ => (PMF.pi (ν θ)).map (θ, ·)).support := by
      rw [PMF.support_filter]; exact Set.inter_subset_right
    have hcond := (support_fst_and_conditionalSnd_of_pair_bind hsupp).2
    refine Finset.sum_nonneg fun θ _ => ?_
    by_cases hθ : θ ∈ (((liftedBlockPMF μ_out ν).filter R hR).map Prod.fst).support
    · exact mul_nonneg ENNReal.toReal_nonneg (klSum_nonneg (hcond θ hθ))
    · rw [PMF.mem_support_iff, Classical.not_not] at hθ
      simp [hθ]
  · exact le_rfl

@[simp] theorem innerEventKL_univ (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i)) :
    innerEventKL μ_out ν Set.univ = 0 := by
  have hsum := eventKL_liftedBlockPMF_eq_outer_add_inner μ_out ν Set.univ
  rw [eventKL_univ] at hsum
  linarith [outerEventKL_nonneg μ_out ν Set.univ, innerEventKL_nonneg μ_out ν Set.univ]

/-- Conditional slice of `Q.map fun z => (msg z, z.1)` given `b` equals the first marginal of
`Q.filter {z | msg z = b}`. -/
private theorem conditionalSnd_map_msg_fst {Γ Ω : Type*} [Finite Γ] [Finite Ω]
    (Q : PMF (Γ × Ω)) (msg : Γ × Ω → Bool) (b : Bool)
    (hb : ∃ z ∈ {z : Γ × Ω | msg z = b}, z ∈ Q.support) :
    conditionalSnd (Q.map fun z => (msg z, z.1)) b =
      (Q.filter {z | msg z = b} hb).map Prod.fst := by
  classical
  let := Fintype.ofFinite Γ
  let := Fintype.ofFinite Ω
  set J := Q.map fun z => (msg z, z.1)
  have ⟨z₀, hz₀_b, hz₀_supp⟩ := hb
  have hb_supp : b ∈ (J.map Prod.fst).support := by
    rw [PMF.map_comp]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z₀, hz₀_supp, hz₀_b⟩
  have hm_eq : ((J.map Prod.fst) b).toReal = (Q.toOuterMeasure {z | msg z = b}).toReal := by
    rw [PMF.map_comp, map_apply_toReal, toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun z _ => by by_cases h : msg z = b <;> simp [h, eq_comm]
  ext θ
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [conditionalSnd_apply J b hb_supp, ENNReal.toReal_div, hm_eq, map_apply_toReal,
    map_apply_toReal, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [filter_apply_toReal]
  by_cases h1 : msg z = b
  · subst h1
    by_cases h2 : θ = z.1 <;> simp [h2]
  · have h1' : b ≠ msg z := Ne.symm h1
    simp [h1, h1']

/-- Data-processing convexity bound for the first-marginal KL divergence of a joint law `Q` split
by a non-degenerate Boolean message `0 < Pr_Q[msg = true] < 1`. -/
private theorem klSum_map_fst_le_split {Ω : Type*} [Finite Ω] (Q : PMF (Θ × Ω))
    (μ_out : PMF Θ) (hQ1 : (Q.map Prod.fst).support ⊆ μ_out.support) (msg : Θ × Ω → Bool)
    (hbF : ∃ z ∈ {z | msg z = false}, z ∈ Q.support)
    (hbT : ∃ z ∈ {z | msg z = true}, z ∈ Q.support) :
    klSum (Q.map Prod.fst) μ_out ≤
      (1 - (Q.toOuterMeasure {z | msg z = true}).toReal) *
          klSum ((Q.filter {z | msg z = false} hbF).map Prod.fst) μ_out +
        (Q.toOuterMeasure {z | msg z = true}).toReal *
          klSum ((Q.filter {z | msg z = true} hbT).map Prod.fst) μ_out := by
  classical
  let := Fintype.ofFinite Ω
  set J : PMF (Bool × Θ) := Q.map fun z => (msg z, z.1)
  set M : PMF Bool := J.map Prod.fst
  have hsupp_J : J.support ⊆ (M.bind fun b => μ_out.map (b, ·)).support := by
    rintro ⟨b, θ⟩ hmem
    rw [PMF.mem_support_iff, bind_map_prodMk_apply, mul_ne_zero_iff]
    refine ⟨ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hmem))
      (le_map_apply J Prod.fst (b, θ))), ?_⟩
    obtain ⟨z, hz, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    have hθ : θ ∈ (Q.map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, congrArg Prod.snd heq⟩
    exact (PMF.mem_support_iff _ _).mp (hQ1 hθ)
  let : MeasurableSpace (Bool × Θ) := ⊤
  let : MeasurableSpace Θ := ⊤
  have hdp : (InformationTheory.klDiv (J.map Prod.snd).toMeasure
      ((M.bind fun b => μ_out.map (b, ·)).map Prod.snd).toMeasure).toReal ≤
      (InformationTheory.klDiv J.toMeasure (M.bind fun b => μ_out.map (b, ·)).toMeasure).toReal :=
    ENNReal.toReal_mono (klDiv_toMeasure_ne_top_iff.mpr hsupp_J)
      (klDiv_toMeasure_map_le J (M.bind fun b => μ_out.map (b, ·)) Prod.snd)
  have hsnd_J : J.map Prod.snd = Q.map Prod.fst := by rw [PMF.map_comp]; rfl
  have hsnd_ref : (M.bind fun b => μ_out.map (b, ·)).map Prod.snd = μ_out :=
    (isCoupling_indepCoupling M μ_out).2
  rw [hsnd_J, hsnd_ref, toReal_klDiv_toMeasure hQ1, toReal_klDiv_toMeasure hsupp_J] at hdp
  change klSum (Q.map Prod.fst) μ_out ≤ klSum J (M.bind fun b => μ_out.map (b, ·)) at hdp
  have hchain := klSum_pair_bind_eq J M (fun _ => μ_out) hsupp_J
  rw [klSum_self, zero_add, Fintype.sum_bool] at hchain
  have hMT : (M true).toReal = (Q.toOuterMeasure {z | msg z = true}).toReal := by
    dsimp only [M, J]
    rw [PMF.map_comp, map_apply_toReal, toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun z _ => by cases msg z <;> simp
  have hMF : (M false).toReal = 1 - (Q.toOuterMeasure {z | msg z = true}).toReal := by
    have := sum_toReal M
    rw [Fintype.sum_bool, hMT] at this; linarith
  rw [hMT, hMF, conditionalSnd_map_msg_fst Q msg false hbF,
    conditionalSnd_map_msg_fst Q msg true hbT] at hchain
  linarith [hdp, hchain]

private theorem outerEventKL_inter_eq_of_measure_eq_one (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i))
    (R : Set (Θ × (∀ i, α i))) (hR : ∃ z ∈ R, z ∈ (liftedBlockPMF μ_out ν).support)
    (msg : Θ × (∀ i, α i) → Bool) (b : Bool)
    (hb1 : (((liftedBlockPMF μ_out ν).filter R hR).toOuterMeasure {z | msg z = b}).toReal = 1) :
    outerEventKL μ_out ν (R ∩ {z | msg z = b}) = outerEventKL μ_out ν R := by
  classical
  set L := liftedBlockPMF μ_out ν
  set Q := L.filter R hR
  have hsub : Q.support ⊆ {z | msg z = b} := fun z hz => by
    by_contra hnb
    have hcompl := toOuterMeasure_toReal_add_compl Q {w | msg w = b}
    have hc_pos : 0 < (Q.toOuterMeasure {w | msg w = b}ᶜ).toReal :=
      (toOuterMeasure_toReal_pos_iff Q _).mpr ⟨z, hnb, hz⟩
    linarith
  obtain ⟨z₀, hz₀⟩ := Q.support_nonempty
  have hb : ∃ z ∈ {z | msg z = b}, z ∈ Q.support := ⟨z₀, hsub hz₀, hz₀⟩
  have hRb : ∃ z ∈ R ∩ {z | msg z = b}, z ∈ L.support :=
    ⟨z₀, ⟨((PMF.mem_support_filter_iff hR).mp hz₀).1, hsub hz₀⟩,
      ((PMF.mem_support_filter_iff hR).mp hz₀).2⟩
  have hQeq : L.filter (R ∩ {z | msg z = b}) hRb = Q :=
    (filter_filter L R _ hR hb hRb).symm.trans (filter_eq_self_of_support_subset Q _ hb hsub)
  unfold outerEventKL
  rw [dite_eq_left hRb, dite_eq_left hR]
  exact congrArg (fun P => klSum (P.map Prod.fst) μ_out) hQeq

/-- **Nonnegativity of 1-round outer witness KL progress** (convexity of KL divergence under
conditioning): splitting `R` by any 1-bit message `msg` never decreases expected `outerEventKL`. -/
theorem outerEventKL_le_expected_step (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i))
    (R : Set (Θ × (∀ i, α i))) (hR : ∃ z ∈ R, z ∈ (liftedBlockPMF μ_out ν).support)
    (msg : Θ × (∀ i, α i) → Bool) :
    outerEventKL μ_out ν R ≤
      (1 - stepTrueProb (liftedBlockPMF μ_out ν) R hR msg) *
          outerEventKL μ_out ν (splitFalse R msg) +
        stepTrueProb (liftedBlockPMF μ_out ν) R hR msg *
          outerEventKL μ_out ν (splitTrue R msg) := by
  classical
  set L := liftedBlockPMF μ_out ν
  set Q := L.filter R hR
  have hR_pos : 0 < (L.toOuterMeasure R).toReal := (toOuterMeasure_toReal_pos_iff L R).mpr hR
  have hQ_false_eq : (Q.toOuterMeasure {z | msg z = false}).toReal =
      1 - stepTrueProb L R hR msg := by
    have h := toOuterMeasure_toReal_add_compl Q {z | msg z = true}
    have hc : ({z : Θ × (∀ i, α i) | msg z = true}ᶜ : Set _) = {z | msg z = false} := by
      ext z; simp
    rw [hc] at h; change stepTrueProb L R hR msg + _ = 1 at h; linarith
  rcases (stepTrueProb_nonneg L R hR msg).eq_or_lt with hq0 | hq_pos
  · have hF1 : (Q.toOuterMeasure {z | msg z = false}).toReal = 1 := by linarith
    rw [← hq0, sub_zero, one_mul, zero_mul, add_zero]
    exact (outerEventKL_inter_eq_of_measure_eq_one μ_out ν R hR msg false hF1).symm.le
  rcases (stepTrueProb_le_one L R hR msg).eq_or_lt with hq1 | hq_lt
  · rw [hq1, sub_self, zero_mul, one_mul, zero_add]
    exact (outerEventKL_inter_eq_of_measure_eq_one μ_out ν R hR msg true hq1).symm.le
  have h1q_pos : 0 < 1 - stepTrueProb L R hR msg := sub_pos.mpr hq_lt
  have hbT : ∃ z ∈ {z | msg z = true}, z ∈ Q.support :=
    (toOuterMeasure_toReal_pos_iff Q _).mp hq_pos
  have hbF : ∃ z ∈ {z | msg z = false}, z ∈ Q.support :=
    (toOuterMeasure_toReal_pos_iff Q _).mp (by rw [hQ_false_eq]; exact h1q_pos)
  have hRT : ∃ z ∈ splitTrue R msg, z ∈ L.support :=
    (toOuterMeasure_toReal_pos_iff L _).mp
      (by rw [toOuterMeasure_splitTrue_eq L R hR msg]; exact mul_pos hq_pos hR_pos)
  have hRF : ∃ z ∈ splitFalse R msg, z ∈ L.support :=
    (toOuterMeasure_toReal_pos_iff L _).mp
      (by rw [toOuterMeasure_splitFalse_eq L R hR msg]; exact mul_pos h1q_pos hR_pos)
  have hsupp_Q : Q.support ⊆ (μ_out.bind fun θ => (PMF.pi (ν θ)).map (θ, ·)).support := by
    rw [PMF.support_filter]; exact Set.inter_subset_right
  have hsp := klSum_map_fst_le_split Q μ_out
    (support_fst_and_conditionalSnd_of_pair_bind hsupp_Q).1 msg hbF hbT
  rw [filter_filter L R _ hR hbF hRF, filter_filter L R _ hR hbT hRT] at hsp
  unfold outerEventKL
  rw [dite_eq_left hR, dite_eq_left hRF, dite_eq_left hRT]
  exact hsp

/-- **1-round prior-pinned inner KL contraction**: splitting `R` by a 1-bit message `msg` increases
expected `innerEventKL` by at most `binaryNatEntropy q - Δ_out ≤ Real.log 2`. -/
theorem expected_innerEventKL_step_le (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i))
    (R : Set (Θ × (∀ i, α i))) (hR : ∃ z ∈ R, z ∈ (liftedBlockPMF μ_out ν).support)
    (msg : Θ × (∀ i, α i) → Bool) :
    (1 - stepTrueProb (liftedBlockPMF μ_out ν) R hR msg) *
        innerEventKL μ_out ν (splitFalse R msg) +
      stepTrueProb (liftedBlockPMF μ_out ν) R hR msg *
        innerEventKL μ_out ν (splitTrue R msg) ≤
      innerEventKL μ_out ν R +
        binaryNatEntropy (stepTrueProb (liftedBlockPMF μ_out ν) R hR msg) := by
  have htot := expected_eventKL_step_eq (liftedBlockPMF μ_out ν) R hR msg
  rw [eventKL_liftedBlockPMF_eq_outer_add_inner μ_out ν (splitFalse R msg),
    eventKL_liftedBlockPMF_eq_outer_add_inner μ_out ν (splitTrue R msg),
    eventKL_liftedBlockPMF_eq_outer_add_inner μ_out ν R] at htot
  have hout := outerEventKL_le_expected_step μ_out ν R hR msg
  linarith

/-! ### Section 3: Weighted Marton–Talagrand $T_1$ rectangle potentials & 1-round contraction -/

open Classical in
/-- Fiber-averaged linear weighted $W_1$ transportation potential
`E_{θ ~ P_{Θ | R}}[W_{1, w θ}(P_{Z | R, θ}, pi (ν θ))]` on a rectangle/event `R`. -/
noncomputable def martonRectTransport1 (w : Θ → ι → ℝ) (μ_out : PMF Θ)
    (ν : Θ → ∀ i, PMF (α i)) (R : Set (Θ × (∀ i, α i))) : ℝ :=
  if hR : ∃ z ∈ R, z ∈ (liftedBlockPMF μ_out ν).support then
    let Q := (liftedBlockPMF μ_out ν).filter R hR
    ∑ θ, ((Q.map Prod.fst) θ).toReal *
      weightedWasserstein1 (w θ) (conditionalSnd Q θ) (PMF.pi (ν θ))
  else 0

open Classical in
/-- Fiber-averaged quadratic weighted $W_1$ transportation potential
`E_{θ ~ P_{Θ | R}}[W_{1, w θ}(P_{Z | R, θ}, pi (ν θ))²]` on a rectangle/event `R`. -/
noncomputable def martonRectTransportSq (w : Θ → ι → ℝ) (μ_out : PMF Θ)
    (ν : Θ → ∀ i, PMF (α i)) (R : Set (Θ × (∀ i, α i))) : ℝ :=
  if hR : ∃ z ∈ R, z ∈ (liftedBlockPMF μ_out ν).support then
    let Q := (liftedBlockPMF μ_out ν).filter R hR
    ∑ θ, ((Q.map Prod.fst) θ).toReal *
      weightedWasserstein1 (w θ) (conditionalSnd Q θ) (PMF.pi (ν θ)) ^ 2
  else 0

theorem martonRectTransport1_nonneg {w : Θ → ι → ℝ} (hw : ∀ θ i, 0 ≤ w θ i)
    (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i)) (R : Set (Θ × (∀ i, α i))) :
    0 ≤ martonRectTransport1 w μ_out ν R := by
  unfold martonRectTransport1
  split_ifs with hR
  · exact Finset.sum_nonneg fun θ _ =>
      mul_nonneg ENNReal.toReal_nonneg (weightedWasserstein1_nonneg (hw θ) _ _)
  · exact le_rfl

theorem sq_martonRectTransport1_le_sq (w : Θ → ι → ℝ) (μ_out : PMF Θ)
    (ν : Θ → ∀ i, PMF (α i)) (R : Set (Θ × (∀ i, α i))) :
    martonRectTransport1 w μ_out ν R ^ 2 ≤ martonRectTransportSq w μ_out ν R := by
  unfold martonRectTransport1 martonRectTransportSq
  split_ifs with hR
  · exact sq_sum_toReal_mul_le _ _
  · simp

/-- Pointwise quadratic Marton–Talagrand $T_1$ bound on any rectangle/event `R`. -/
theorem martonRectTransportSq_le {w : Θ → ι → ℝ} (hw : ∀ θ i, 0 ≤ w θ i) {σSq : ℝ}
    (hσ : ∀ θ, ∑ i, (w θ i) ^ 2 ≤ σSq) (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i))
    (R : Set (Θ × (∀ i, α i))) :
    martonRectTransportSq w μ_out ν R ≤ σSq * innerEventKL μ_out ν R / 2 := by
  unfold martonRectTransportSq innerEventKL
  split_ifs with hR
  · dsimp only
    set Q := (liftedBlockPMF μ_out ν).filter R hR
    have hsupp : Q.support ⊆ (μ_out.bind fun θ => (PMF.pi (ν θ)).map (θ, ·)).support := by
      rw [PMF.support_filter]; exact Set.inter_subset_right
    have hcond := (support_fst_and_conditionalSnd_of_pair_bind hsupp).2
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun θ _ => ?_
    by_cases hθ : θ ∈ (Q.map Prod.fst).support
    · have hkl0 := klSum_nonneg (hcond θ hθ)
      have hW := sq_weightedWasserstein1_pi_le (hw θ) (conditionalSnd Q θ) (ν θ) (hcond θ hθ)
      have hW' : weightedWasserstein1 (w θ) (conditionalSnd Q θ) (PMF.pi (ν θ)) ^ 2 ≤
          σSq * klSum (conditionalSnd Q θ) (PMF.pi (ν θ)) / 2 :=
        hW.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hσ θ) hkl0) zero_le_two)
      calc ((Q.map Prod.fst) θ).toReal *
            weightedWasserstein1 (w θ) (conditionalSnd Q θ) (PMF.pi (ν θ)) ^ 2
          ≤ ((Q.map Prod.fst) θ).toReal *
              (σSq * klSum (conditionalSnd Q θ) (PMF.pi (ν θ)) / 2) :=
            mul_le_mul_of_nonneg_left hW' ENNReal.toReal_nonneg
        _ = σSq * (((Q.map Prod.fst) θ).toReal *
              klSum (conditionalSnd Q θ) (PMF.pi (ν θ))) / 2 := by ring
    · rw [PMF.mem_support_iff, Classical.not_not] at hθ
      simp [hθ]
  · simp

/-- Pointwise linear Marton–Talagrand $T_1$ bound on any rectangle/event `R`. -/
theorem martonRectTransport1_le {w : Θ → ι → ℝ} (hw : ∀ θ i, 0 ≤ w θ i) {σSq : ℝ}
    (hσ : ∀ θ, ∑ i, (w θ i) ^ 2 ≤ σSq) (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i))
    (R : Set (Θ × (∀ i, α i))) :
    martonRectTransport1 w μ_out ν R ≤ Real.sqrt (σSq * innerEventKL μ_out ν R / 2) :=
  Real.le_sqrt_of_sq_le
    ((sq_martonRectTransport1_le_sq w μ_out ν R).trans (martonRectTransportSq_le hw hσ μ_out ν R))

/-- **1-round weighted Marton–Talagrand $T_1$ quadratic contraction** on a KW communication
rectangle/event `R`: splitting `R` by a 1-bit message `msg` bounds the expected child quadratic
transportation potential by `σSq * (innerEventKL R + binaryNatEntropy q) / 2`. -/
theorem expected_martonRectTransportSq_step_le {w : Θ → ι → ℝ} (hw : ∀ θ i, 0 ≤ w θ i)
    {σSq : ℝ} (hσ0 : 0 ≤ σSq) (hσ : ∀ θ, ∑ i, (w θ i) ^ 2 ≤ σSq)
    (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i)) (R : Set (Θ × (∀ i, α i)))
    (hR : ∃ z ∈ R, z ∈ (liftedBlockPMF μ_out ν).support) (msg : Θ × (∀ i, α i) → Bool) :
    (1 - stepTrueProb (liftedBlockPMF μ_out ν) R hR msg) *
        martonRectTransportSq w μ_out ν (splitFalse R msg) +
      stepTrueProb (liftedBlockPMF μ_out ν) R hR msg *
        martonRectTransportSq w μ_out ν (splitTrue R msg) ≤
      σSq * (innerEventKL μ_out ν R +
        binaryNatEntropy (stepTrueProb (liftedBlockPMF μ_out ν) R hR msg)) / 2 := by
  set q := stepTrueProb (liftedBlockPMF μ_out ν) R hR msg
  have hq0 : 0 ≤ q := stepTrueProb_nonneg _ R hR msg
  have hq1 : q ≤ 1 := stepTrueProb_le_one _ R hR msg
  have hF := mul_le_mul_of_nonneg_left
    (martonRectTransportSq_le hw hσ μ_out ν (splitFalse R msg)) (sub_nonneg.mpr hq1)
  have hT := mul_le_mul_of_nonneg_left
    (martonRectTransportSq_le hw hσ μ_out ν (splitTrue R msg)) hq0
  have hin := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (expected_innerEventKL_step_le μ_out ν R hR msg) hσ0) zero_le_two
  linarith

/-- **1-round weighted Marton–Talagrand $T_1$ linear contraction** on a KW communication
rectangle/event `R`: splitting `R` by any 1-bit message `msg` (Alice or Bob) bounds the expected
child `martonRectTransport1` potential by `√(σSq * (innerEventKL R + binaryNatEntropy q) / 2)`. -/
theorem expected_martonRectTransport1_step_le {w : Θ → ι → ℝ} (hw : ∀ θ i, 0 ≤ w θ i)
    {σSq : ℝ} (hσ0 : 0 ≤ σSq) (hσ : ∀ θ, ∑ i, (w θ i) ^ 2 ≤ σSq)
    (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i)) (R : Set (Θ × (∀ i, α i)))
    (hR : ∃ z ∈ R, z ∈ (liftedBlockPMF μ_out ν).support) (msg : Θ × (∀ i, α i) → Bool) :
    (1 - stepTrueProb (liftedBlockPMF μ_out ν) R hR msg) *
        martonRectTransport1 w μ_out ν (splitFalse R msg) +
      stepTrueProb (liftedBlockPMF μ_out ν) R hR msg *
        martonRectTransport1 w μ_out ν (splitTrue R msg) ≤
      Real.sqrt (σSq * (innerEventKL μ_out ν R +
        binaryNatEntropy (stepTrueProb (liftedBlockPMF μ_out ν) R hR msg)) / 2) := by
  set q := stepTrueProb (liftedBlockPMF μ_out ν) R hR msg
  have hq0 : 0 ≤ q := stepTrueProb_nonneg _ R hR msg
  have hq1 : q ≤ 1 := stepTrueProb_le_one _ R hR msg
  set tF := martonRectTransport1 w μ_out ν (splitFalse R msg)
  set tT := martonRectTransport1 w μ_out ν (splitTrue R msg)
  have h2pt : ((1 - q) * tF + q * tT) ^ 2 ≤ (1 - q) * tF ^ 2 + q * tT ^ 2 := by
    have hdiff : 0 ≤ q * (1 - q) * (tF - tT) ^ 2 :=
      mul_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hq1)) (sq_nonneg _)
    nlinarith
  have hsqF := mul_le_mul_of_nonneg_left
    (sq_martonRectTransport1_le_sq w μ_out ν (splitFalse R msg)) (sub_nonneg.mpr hq1)
  have hsqT := mul_le_mul_of_nonneg_left
    (sq_martonRectTransport1_le_sq w μ_out ν (splitTrue R msg)) hq0
  have hstep := expected_martonRectTransportSq_step_le hw hσ0 hσ μ_out ν R hR msg
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Uniform weight `(S.card : ℝ)⁻¹` supported on an active block subset `S : Finset ι`. -/
noncomputable def activeUniformWeight (S : Finset ι) (i : ι) : ℝ :=
  if i ∈ S then (S.card : ℝ)⁻¹ else 0

omit [Fintype ι] in
theorem activeUniformWeight_nonneg (S : Finset ι) (i : ι) : 0 ≤ activeUniformWeight S i := by
  unfold activeUniformWeight
  split_ifs <;> positivity

theorem sum_sq_activeUniformWeight {S : Finset ι} (hS : S.Nonempty) :
    ∑ i : ι, activeUniformWeight S i ^ 2 = (S.card : ℝ)⁻¹ := by
  have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hterm : ∀ i : ι, activeUniformWeight S i ^ 2 =
      if i ∈ S then ((S.card : ℝ)⁻¹) ^ 2 else 0 := fun i => by
    unfold activeUniformWeight; split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp [hc]

/-- **Active-block $1 / \sqrt{k}$ 1-round root contraction**: when every outer witness `θ` has at
least `k ≥ 1` active blocks `S θ`, any 1-round split of `Set.univ` contracts expected active-block
transportation distance to at most `√(Real.log 2 / (2 * k))`. -/
theorem one_round_active_block_contraction (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i))
    (S : Θ → Finset ι) {k : ℕ} (hk : 1 ≤ k) (hS : ∀ θ, k ≤ (S θ).card)
    (huniv : ∃ z ∈ (Set.univ : Set (Θ × (∀ i, α i))), z ∈ (liftedBlockPMF μ_out ν).support)
    (msg : Θ × (∀ i, α i) → Bool) :
    (1 - stepTrueProb (liftedBlockPMF μ_out ν) Set.univ huniv msg) *
        martonRectTransport1 (fun θ => activeUniformWeight (S θ)) μ_out ν
          (splitFalse Set.univ msg) +
      stepTrueProb (liftedBlockPMF μ_out ν) Set.univ huniv msg *
        martonRectTransport1 (fun θ => activeUniformWeight (S θ)) μ_out ν
          (splitTrue Set.univ msg) ≤
      Real.sqrt (Real.log 2 / (2 * k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hσ : ∀ θ, ∑ i, activeUniformWeight (S θ) i ^ 2 ≤ (k : ℝ)⁻¹ := fun θ => by
    have hcard : 0 < (S θ).card := lt_of_lt_of_le hk (hS θ)
    rw [sum_sq_activeUniformWeight (Finset.card_pos.mp hcard)]
    exact inv_anti₀ hk_pos (Nat.cast_le.mpr (hS θ))
  have hstep := expected_martonRectTransport1_step_le
    (fun θ i => activeUniformWeight_nonneg (S θ) i) (inv_nonneg.mpr hk_pos.le) hσ
    μ_out ν Set.univ huniv msg
  rw [innerEventKL_univ, zero_add] at hstep
  refine hstep.trans (Real.sqrt_le_sqrt ?_)
  have hbin := binaryNatEntropy_le_log_two (stepTrueProb_nonneg _ _ huniv msg)
    (stepTrueProb_le_one _ _ huniv msg)
  calc (k : ℝ)⁻¹ * binaryNatEntropy (stepTrueProb (liftedBlockPMF μ_out ν) Set.univ huniv msg) / 2
      ≤ (k : ℝ)⁻¹ * Real.log 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbin (inv_nonneg.mpr hk_pos.le))
          zero_le_two
    _ = Real.log 2 / (2 * k) := by ring

end LiftedBlock

/-! ### Section 4: $d$-round deterministic `Protocol` leaf contraction -/

/-- Sub-event of `R` reaching leaf `ℓ` of a deterministic protocol `p : Protocol X Y Z` through an
input projection `proj : Ω → X × Y`. -/
def protocolLeafEvent {Ω X Y Z : Type*} (p : Protocol X Y Z) (proj : Ω → X × Y)
    (R : Set Ω) (ℓ : Fin p.leafCount) : Set Ω :=
  R ∩ {z | (proj z).1 ∈ p.leafAlice ℓ ∧ (proj z).2 ∈ p.leafBob ℓ}

theorem sum_toOuterMeasure_protocolLeafEvent {Ω X Y Z : Type*} [Finite Ω] (μ : PMF Ω)
    (p : Protocol X Y Z) (proj : Ω → X × Y) (R : Set Ω) :
    ∑ ℓ : Fin p.leafCount, (μ.toOuterMeasure (protocolLeafEvent p proj R ℓ)).toReal =
      (μ.toOuterMeasure R).toReal := by
  classical
  let := Fintype.ofFinite Ω
  simp_rw [toOuterMeasure_apply_toReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ R
  · rw [Finset.sum_eq_single (p.leaf (proj z).1 (proj z).2)]
    · have hmem := Protocol.leaf_eq_iff (p := p) (x := (proj z).1) (y := (proj z).2)
        (i := p.leaf (proj z).1 (proj z).2) |>.mp rfl
      simp [protocolLeafEvent, hz, hmem]
    · intro ℓ _ hne
      have hnot : ¬((proj z).1 ∈ p.leafAlice ℓ ∧ (proj z).2 ∈ p.leafBob ℓ) :=
        fun h => hne (Protocol.leaf_eq_iff.mpr h).symm
      simp [protocolLeafEvent, hz, hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp [protocolLeafEvent, hz]

private theorem sum_weightedEventKL_branch_le {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (R : Set Ω)
    (msg : Ω → Bool) {c₀ c₁ d₀ d₁ : ℕ} {f₀ : Fin c₀ → Set Ω} {f₁ : Fin c₁ → Set Ω}
    (h0 : ∑ i, weightedEventKL μ (f₀ i) ≤
      weightedEventKL μ (splitFalse R msg) +
        (μ.toOuterMeasure (splitFalse R msg)).toReal * (d₀ * Real.log 2))
    (h1 : ∑ i, weightedEventKL μ (f₁ i) ≤
      weightedEventKL μ (splitTrue R msg) +
        (μ.toOuterMeasure (splitTrue R msg)).toReal * (d₁ * Real.log 2)) :
    (∑ i, weightedEventKL μ (f₀ i)) + ∑ i, weightedEventKL μ (f₁ i) ≤
      weightedEventKL μ R +
        (μ.toOuterMeasure R).toReal * (((max d₀ d₁ + 1 : ℕ) : ℝ) * Real.log 2) := by
  have hd0 : (d₀ : ℝ) * Real.log 2 ≤ max d₀ d₁ * Real.log 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) (Real.log_nonneg (by norm_num))
  have hd1 : (d₁ : ℝ) * Real.log 2 ≤ max d₀ d₁ * Real.log 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (Real.log_nonneg (by norm_num))
  have hm0 := mul_le_mul_of_nonneg_left hd0
    (ENNReal.toReal_nonneg (a := μ.toOuterMeasure (splitFalse R msg)))
  have hm1 := mul_le_mul_of_nonneg_left hd1
    (ENNReal.toReal_nonneg (a := μ.toOuterMeasure (splitTrue R msg)))
  calc (∑ i, weightedEventKL μ (f₀ i)) + ∑ i, weightedEventKL μ (f₁ i)
      ≤ (weightedEventKL μ (splitFalse R msg) + weightedEventKL μ (splitTrue R msg)) +
          ((μ.toOuterMeasure (splitFalse R msg)).toReal +
            (μ.toOuterMeasure (splitTrue R msg)).toReal) *
              (max d₀ d₁ * Real.log 2) := by linarith
    _ ≤ (weightedEventKL μ R + (μ.toOuterMeasure R).toReal * Real.log 2) +
          (μ.toOuterMeasure R).toReal * (max d₀ d₁ * Real.log 2) := by
        rw [toOuterMeasure_splitFalse_add_splitTrue μ R msg]
        linarith [weightedEventKL_step_le μ R msg]
    _ = weightedEventKL μ R +
          (μ.toOuterMeasure R).toReal * (((max d₀ d₁ + 1 : ℕ) : ℝ) * Real.log 2) := by
        push_cast; ring

/-- Structural induction over `p : Protocol X Y Z` applying the 1-round step inequality
`weightedEventKL_step_le` at every Alice and Bob communication node. -/
theorem sum_weightedEventKL_protocolLeafEvent_le {Ω X Y Z : Type*} [Fintype Ω] (μ : PMF Ω)
    (p : Protocol X Y Z) (proj : Ω → X × Y) (R : Set Ω) :
    ∑ ℓ : Fin p.leafCount, weightedEventKL μ (protocolLeafEvent p proj R ℓ) ≤
      weightedEventKL μ R + (μ.toOuterMeasure R).toReal * (p.depth * Real.log 2) := by
  induction p generalizing R with
  | output out =>
    have heq : ∀ i : Fin 1, protocolLeafEvent (Protocol.output out) proj R i = R := fun i => by
      ext z; simp [protocolLeafEvent, Protocol.leafAlice, Protocol.leafBob]
    have hsum : ∑ ℓ : Fin (Protocol.output out).leafCount,
        weightedEventKL μ (protocolLeafEvent (Protocol.output out) proj R ℓ) =
        weightedEventKL μ R := by
      change ∑ ℓ : Fin 1, weightedEventKL μ (protocolLeafEvent (Protocol.output out) proj R ℓ) = _
      rw [Fin.sum_univ_one, heq 0]
    rw [hsum, Protocol.depth_output, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  | alice send p₀ p₁ ih₀ ih₁ =>
    set msg : Ω → Bool := fun z => send (proj z).1
    have hcast (i : Fin p₀.leafCount) :
        protocolLeafEvent (Protocol.alice send p₀ p₁) proj R (Fin.castAdd p₁.leafCount i) =
          protocolLeafEvent p₀ proj (splitFalse R msg) i := by
      ext z; simp [protocolLeafEvent, splitFalse, msg, and_assoc, and_left_comm]
    have hnat (i : Fin p₁.leafCount) :
        protocolLeafEvent (Protocol.alice send p₀ p₁) proj R (Fin.natAdd p₀.leafCount i) =
          protocolLeafEvent p₁ proj (splitTrue R msg) i := by
      ext z; simp [protocolLeafEvent, splitTrue, msg, and_assoc, and_left_comm]
    change ∑ ℓ : Fin (p₀.leafCount + p₁.leafCount),
      weightedEventKL μ (protocolLeafEvent (Protocol.alice send p₀ p₁) proj R ℓ) ≤ _
    rw [Fin.sum_univ_add, Protocol.depth_alice]
    simp_rw [hcast, hnat]
    exact sum_weightedEventKL_branch_le μ R msg (ih₀ (splitFalse R msg)) (ih₁ (splitTrue R msg))
  | bob send p₀ p₁ ih₀ ih₁ =>
    set msg : Ω → Bool := fun z => send (proj z).2
    have hcast (i : Fin p₀.leafCount) :
        protocolLeafEvent (Protocol.bob send p₀ p₁) proj R (Fin.castAdd p₁.leafCount i) =
          protocolLeafEvent p₀ proj (splitFalse R msg) i := by
      ext z; simp [protocolLeafEvent, splitFalse, msg, and_assoc, and_left_comm]
    have hnat (i : Fin p₁.leafCount) :
        protocolLeafEvent (Protocol.bob send p₀ p₁) proj R (Fin.natAdd p₀.leafCount i) =
          protocolLeafEvent p₁ proj (splitTrue R msg) i := by
      ext z; simp [protocolLeafEvent, splitTrue, msg, and_assoc, and_left_comm]
    change ∑ ℓ : Fin (p₀.leafCount + p₁.leafCount),
      weightedEventKL μ (protocolLeafEvent (Protocol.bob send p₀ p₁) proj R ℓ) ≤ _
    rw [Fin.sum_univ_add, Protocol.depth_bob]
    simp_rw [hcast, hnat]
    exact sum_weightedEventKL_branch_le μ R msg (ih₀ (splitFalse R msg)) (ih₁ (splitTrue R msg))

/-- **$d$-round deterministic protocol leaf contraction** under weighted Marton–Talagrand $T_1$:
for any deterministic protocol `p : Protocol X Y Z`, the leaf-averaged `martonRectTransport1`
potential across all leaf rectangles of `p` is bounded by `√(σSq * p.depth * Real.log 2 / 2)`. -/
theorem expected_martonRectTransport1_protocol_leaves_le
    {Θ ι X Y Z : Type*} [Fintype Θ] [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {w : Θ → ι → ℝ} (hw : ∀ θ i, 0 ≤ w θ i) {σSq : ℝ} (hσ0 : 0 ≤ σSq)
    (hσ : ∀ θ, ∑ i, (w θ i) ^ 2 ≤ σSq)
    (μ_out : PMF Θ) (ν : Θ → ∀ i, PMF (α i))
    (p : Protocol X Y Z) (proj : Θ × (∀ i, α i) → X × Y) :
    ∑ ℓ : Fin p.leafCount,
        ((liftedBlockPMF μ_out ν).toOuterMeasure
          (protocolLeafEvent p proj Set.univ ℓ)).toReal *
          martonRectTransport1 w μ_out ν (protocolLeafEvent p proj Set.univ ℓ) ≤
      Real.sqrt (σSq * p.depth * Real.log 2 / 2) := by
  set L := liftedBlockPMF μ_out ν
  set prob : Fin p.leafCount → ℝ := fun ℓ =>
    (L.toOuterMeasure (protocolLeafEvent p proj Set.univ ℓ)).toReal
  set tr : Fin p.leafCount → ℝ := fun ℓ =>
    martonRectTransport1 w μ_out ν (protocolLeafEvent p proj Set.univ ℓ)
  have hprob0 : ∀ ℓ, 0 ≤ prob ℓ := fun _ => ENNReal.toReal_nonneg
  have hprob_sum : ∑ ℓ, prob ℓ = 1 := by
    dsimp only [prob]
    rw [sum_toOuterMeasure_protocolLeafEvent,
      (L.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _), ENNReal.toReal_one]
  have hcs : (∑ ℓ, prob ℓ * tr ℓ) ^ 2 ≤ ∑ ℓ, prob ℓ * tr ℓ ^ 2 := by
    have hrew : ∀ ℓ, prob ℓ * tr ℓ = Real.sqrt (prob ℓ) * (Real.sqrt (prob ℓ) * tr ℓ) := fun ℓ => by
      rw [← mul_assoc, Real.mul_self_sqrt (hprob0 ℓ)]
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun ℓ => Real.sqrt (prob ℓ)) (fun ℓ => Real.sqrt (prob ℓ) * tr ℓ)
    simp only [← hrew, mul_pow, Real.sq_sqrt (hprob0 _), hprob_sum, one_mul] at h
    exact h
  have hsq_le : ∑ ℓ, prob ℓ * tr ℓ ^ 2 ≤
      σSq * (∑ ℓ, weightedEventKL L (protocolLeafEvent p proj Set.univ ℓ)) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    set Rℓ := protocolLeafEvent p proj Set.univ ℓ
    have h1 := (sq_martonRectTransport1_le_sq w μ_out ν Rℓ).trans
      (martonRectTransportSq_le hw hσ μ_out ν Rℓ)
    have h2 : innerEventKL μ_out ν Rℓ ≤ eventKL L Rℓ := by
      rw [eventKL_liftedBlockPMF_eq_outer_add_inner]
      linarith [outerEventKL_nonneg μ_out ν Rℓ]
    have h3 : tr ℓ ^ 2 ≤ σSq * eventKL L Rℓ / 2 :=
      h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hσ0) zero_le_two)
    calc prob ℓ * tr ℓ ^ 2
        ≤ prob ℓ * (σSq * eventKL L Rℓ / 2) :=
          mul_le_mul_of_nonneg_left h3 ENNReal.toReal_nonneg
      _ = σSq * weightedEventKL L Rℓ / 2 := by unfold weightedEventKL; ring
  have hleaves := sum_weightedEventKL_protocolLeafEvent_le L p proj Set.univ
  have huniv_w : weightedEventKL L Set.univ = 0 := by simp [weightedEventKL]
  have huniv_p : (L.toOuterMeasure Set.univ).toReal = 1 := by
    rw [(L.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _), ENNReal.toReal_one]
  rw [huniv_w, huniv_p, zero_add, one_mul] at hleaves
  have hfin := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hleaves hσ0) zero_le_two
  exact Real.le_sqrt_of_sq_le (hcs.trans (hsq_le.trans (by linarith)))

/-! ### Section 5: Singleton-spike suppression (`CONJ-12` contrast) & concrete 2-bit check -/

/-- Trivial-outer lifted uniform `m`-bit hypercube law `liftedBlockPMF (PMF.pure ()) (fun _ _ =>
uniformOfFintype Bool)`. -/
noncomputable abbrev hypercubeLiftedPMF (m : ℕ) : PMF (Unit × BitString m) :=
  liftedBlockPMF (PMF.pure ()) (fun _ _ => PMF.uniformOfFintype Bool)

theorem univ_nonempty_hypercubeLiftedPMF (m : ℕ) :
    ∃ z ∈ (Set.univ : Set (Unit × BitString m)), z ∈ (hypercubeLiftedPMF m).support := by
  obtain ⟨z, hz⟩ := (hypercubeLiftedPMF m).support_nonempty
  exact ⟨z, Set.mem_univ z, hz⟩

/-- Uniform `1 / m` quadratic weight sum across all `m ≥ 1` coordinates of `Fin m`. -/
theorem sum_sq_activeUniformWeight_fin {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin m, activeUniformWeight univ i ^ 2 = (m : ℝ)⁻¹ := by
  have hne : (univ : Finset (Fin m)).Nonempty :=
    Finset.card_pos.mp (by rw [card_univ, Fintype.card_fin]; omega)
  rw [sum_sq_activeUniformWeight hne, card_univ, Fintype.card_fin]

/-- **Singleton-spike suppression (contrasting with `CONJ-12` Sibson collapse)**: on the `m`-bit
uniform hypercube (`m ≥ 1`), splitting off any single corner `z₀ : BitString m` produces a 2-block
partition whose Sibson maximal leakage is `log₂ 2 = 1` bit for all `m`, whereas its expected
uniform-weight Marton–Talagrand $T_1$ distance is bounded by
`√(binaryNatEntropy ((2 ^ m : ℝ)⁻¹) / (2 * m))`. -/
theorem expected_transport_singleton_spike_le {m : ℕ} (hm : 1 ≤ m) (z₀ : BitString m) :
    (1 - stepTrueProb (hypercubeLiftedPMF m) Set.univ (univ_nonempty_hypercubeLiftedPMF m)
          (fun uz => decide (uz.2 = z₀))) *
        martonRectTransport1 (fun _ => activeUniformWeight univ) (PMF.pure ())
          (fun _ _ => PMF.uniformOfFintype Bool)
          (splitFalse Set.univ fun uz => decide (uz.2 = z₀)) +
      stepTrueProb (hypercubeLiftedPMF m) Set.univ (univ_nonempty_hypercubeLiftedPMF m)
          (fun uz => decide (uz.2 = z₀)) *
        martonRectTransport1 (fun _ => activeUniformWeight univ) (PMF.pure ())
          (fun _ _ => PMF.uniformOfFintype Bool)
          (splitTrue Set.univ fun uz => decide (uz.2 = z₀)) ≤
      Real.sqrt (binaryNatEntropy ((2 ^ m : ℝ)⁻¹) / (2 * m)) := by
  classical
  set huniv := univ_nonempty_hypercubeLiftedPMF m
  set msg : Unit × BitString m → Bool := fun uz => decide (uz.2 = z₀)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hσ : ∀ _ : Unit, ∑ i : Fin m, activeUniformWeight univ i ^ 2 ≤ (m : ℝ)⁻¹ :=
    fun _ => (sum_sq_activeUniformWeight_fin hm).le
  have hstep := expected_martonRectTransport1_step_le
    (fun _ i => activeUniformWeight_nonneg univ i) (inv_nonneg.mpr hm_pos.le) hσ
    (PMF.pure ()) (fun _ _ => PMF.uniformOfFintype Bool) Set.univ huniv msg
  rw [innerEventKL_univ, zero_add] at hstep
  have hq : stepTrueProb (hypercubeLiftedPMF m) Set.univ huniv msg = (2 ^ m : ℝ)⁻¹ := by
    have hfilt : (hypercubeLiftedPMF m).filter Set.univ huniv = hypercubeLiftedPMF m :=
      filter_eq_self_of_support_subset _ _ huniv (Set.subset_univ _)
    unfold stepTrueProb
    rw [hfilt, toOuterMeasure_apply_toReal, Finset.sum_eq_single ((), z₀)]
    · have happ : hypercubeLiftedPMF m ((), z₀) =
          (PMF.uniformOfFintype (BitString m)) z₀ := by
        unfold hypercubeLiftedPMF liftedBlockPMF
        rw [PMF.pure_bind, pi_uniformOfFintype,
          map_apply_of_injective _ (Prod.mk_right_injective ())]
      simp only [msg, Set.mem_ofPred_eq, decide_true, ↓reduceIte, happ,
        PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat]
    · rintro ⟨⟨⟩, z⟩ _ hne_z
      have hz : z ≠ z₀ := fun h => hne_z (congrArg ((), ·) h)
      simp [msg, hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine hstep.trans_eq ?_
  rw [hq]
  congr 1
  ring

/-- Canonical 2-bit Karchmer–Wigderson protocol for `parity 2`: Alice sends `x 0`, Bob sends `y 0`,
and they output `0` when `x 0 ≠ y 0` and `1` when `x 0 = y 0` (since `x 0 ^^ x 1 = true` and
`y 0 ^^ y 1 = false` force `x 1 ≠ y 1` whenever `x 0 = y 0`). -/
def pXor2 : KWProtocol (Fin 2) :=
  .alice (fun x => x 0)
    (.bob (fun y => y 0) (.output 1) (.output 0))
    (.bob (fun y => y 0) (.output 0) (.output 1))

@[simp] theorem depth_pXor2 : pXor2.depth = 2 := rfl

@[simp] theorem leafCount_pXor2 : pXor2.leafCount = 4 := rfl

/-- `pXor2` solves the Karchmer–Wigderson relation `DiffersAt` on `(parity 2)⁻¹(true) ×
(parity 2)⁻¹(false)`. -/
theorem solves_pXor2 :
    pXor2.Solves DiffersAt {x | parity 2 x = true} {y | parity 2 y = false} := by
  intro x hx y hy
  have hx' : (x 0 ^^ x 1) = true := by
    simpa [parity, parityOn_eq_sum, Fin.sum_univ_two, Bool.add_eq_xor] using hx
  have hy' : (y 0 ^^ y 1) = false := by
    simpa [parity, parityOn_eq_sum, Fin.sum_univ_two, Bool.add_eq_xor] using hy
  rcases Bool.dichotomy (x 0) with hx0 | hx0 <;> rcases Bool.dichotomy (x 1) with hx1 | hx1 <;>
    rcases Bool.dichotomy (y 0) with hy0 | hy0 <;> rcases Bool.dichotomy (y 1) with hy1 | hy1 <;>
    simp [pXor2, DiffersAt, hx0, hx1, hy0, hy1] at hx' hy' ⊢

/-- Hard uniform distribution over the 4 valid `KW_{parity 2}` input pairs `{(10, 00), (10, 11),
(01, 00), (01, 11)}`, constructed by drawing `(bX, bY) ~ Unif(Bool × Bool)` and setting
`x = (bX, !bX)`, `y = (bY, bY)`. -/
noncomputable def parity2KWPMF : PMF (BitString 2 × BitString 2) :=
  (PMF.uniformOfFintype (Bool × Bool)).map fun bb =>
    (Fin.cases bb.1 (fun _ => !bb.1), Fin.cases bb.2 (fun _ => bb.2))

theorem support_parity2KWPMF {xy : BitString 2 × BitString 2} (hxy : xy ∈ parity2KWPMF.support) :
    parity 2 xy.1 = true ∧ parity 2 xy.2 = false := by
  obtain ⟨⟨bX, bY⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hxy
  rcases Bool.dichotomy bX with rfl | rfl <;> rcases Bool.dichotomy bY with rfl | rfl <;>
    decide

/-- Under `parity2KWPMF`, each coordinate `j : Fin 2` agrees (`x j = y j`) with exact probability
`1 / 2`. -/
theorem parity2KWPMF_agree_eq_half (j : Fin 2) :
    (parity2KWPMF.toOuterMeasure {xy | xy.1 j = xy.2 j}).toReal = 1 / 2 := by
  classical
  unfold parity2KWPMF
  rw [PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_ite]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Fintype.sum_prod_type, PMF.uniformOfFintype_apply]; norm_num
  · simp [Fintype.sum_prod_type, PMF.uniformOfFintype_apply]; norm_num

/-- **2-bit protocol contraction check (`m ≥ 3`)**: for any `m ≥ 3` independent copies of
`parity2KWPMF` and **every** deterministic protocol `p` of depth at most `2` (`≤ 2` bits
communicated), the leaf-averaged uniform-weight Marton–Talagrand $T_1$ distance is strictly `< 1/2`
(`≤ √(Real.log 2 / m) < 1 / 2`). -/
theorem expected_transport_twoBit_protocol_lt_half {m : ℕ} (hm : 3 ≤ m)
    {X Y Z : Type*} (p : Protocol X Y Z) (hp : p.depth ≤ 2)
    (proj : Unit × (Fin m → BitString 2 × BitString 2) → X × Y) :
    let ν : Unit → Fin m → PMF (BitString 2 × BitString 2) := fun _ _ => parity2KWPMF
    ∑ ℓ : Fin p.leafCount,
        ((liftedBlockPMF (PMF.pure ()) ν).toOuterMeasure
          (protocolLeafEvent p proj Set.univ ℓ)).toReal *
          martonRectTransport1 (fun _ => activeUniformWeight univ) (PMF.pure ()) ν
            (protocolLeafEvent p proj Set.univ ℓ) < 1 / 2 := by
  intro ν
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hσ : ∀ _ : Unit, ∑ i : Fin m, activeUniformWeight univ i ^ 2 ≤ (m : ℝ)⁻¹ :=
    fun _ => (sum_sq_activeUniformWeight_fin hm1).le
  have hle := expected_martonRectTransport1_protocol_leaves_le
    (fun _ i => activeUniformWeight_nonneg univ i) (inv_nonneg.mpr hm_pos.le) hσ
    (PMF.pure ()) ν p proj
  have hd : (m : ℝ)⁻¹ * p.depth * Real.log 2 / 2 ≤ Real.log 2 / m := by
    have hdp : (p.depth : ℝ) ≤ 2 := Nat.cast_le.mpr hp
    have hln : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc (m : ℝ)⁻¹ * p.depth * Real.log 2 / 2
        ≤ (m : ℝ)⁻¹ * 2 * Real.log 2 / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdp (inv_nonneg.mpr hm_pos.le)) hln) zero_le_two
      _ = Real.log 2 / m := by ring
  have hlt : Real.sqrt (Real.log 2 / m) < 1 / 2 := by
    have hm3 : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
    have hq : Real.log 2 / m < (1 / 2 : ℝ) ^ 2 := by
      rw [div_lt_iff₀ hm_pos]
      nlinarith [log_two_lt_three_fourths]
    exact (Real.sqrt_lt' (by norm_num)).mpr hq
  exact (hle.trans (Real.sqrt_le_sqrt hd)).trans_lt hlt

/-- Resolving `DiffersAt` on every block `i : Fin m` of a supported leaf event forces its
uniform-weight `martonRectTransport1` distance from `parity2KWPMF^⊗m` to be at least `1 / 2`. -/
theorem half_le_martonRectTransport1_of_all_blocks_differsAt {m : ℕ} (hm : 1 ≤ m)
    (R : Set (Unit × (Fin m → BitString 2 × BitString 2)))
    (hR : ∃ z ∈ R, z ∈ (liftedBlockPMF (PMF.pure ()) (fun _ _ => parity2KWPMF)).support)
    (coord : Fin m → Fin 2)
    (hdiff : ∀ z ∈ R,
      z ∈ (liftedBlockPMF (PMF.pure ()) (fun _ _ => parity2KWPMF)).support →
        ∀ i : Fin m, DiffersAt (z.2 i).1 (z.2 i).2 (coord i)) :
    (1 / 2 : ℝ) ≤
      martonRectTransport1 (fun _ => activeUniformWeight univ) (PMF.pure ())
        (fun _ _ => parity2KWPMF) R := by
  set L := liftedBlockPMF (PMF.pure ()) (fun _ : Unit => fun _ : Fin m => parity2KWPMF)
  set Q := L.filter R hR
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hQ1 : ((Q.map Prod.fst) ()).toReal = 1 := by
    have := sum_toReal (Q.map Prod.fst)
    simpa [Fintype.sum_unique] using this
  have hcond_supp : ∀ u ∈ (conditionalSnd Q ()).support, ((), u) ∈ R ∧ ((), u) ∈ L.support := by
    intro u hu
    have hunit : () ∈ (Q.map Prod.fst).support := by
      rw [PMF.mem_support_iff]; intro hz; simp [hz] at hQ1
    have hmem := (mem_support_conditionalSnd_iff Q () hunit u).mp hu
    exact (PMF.mem_support_filter_iff hR).mp hmem
  have hdist_block (i : Fin m) :
      (1 / 2 : ℝ) ≤
        dist ((conditionalSnd Q ()).map fun u => u i) parity2KWPMF := by
    let agreeSet : Set (BitString 2 × BitString 2) := {xy | xy.1 (coord i) = xy.2 (coord i)}
    have hzero : (((conditionalSnd Q ()).map fun u => u i).toOuterMeasure agreeSet).toReal = 0 := by
      rw [PMF.toOuterMeasure_map_apply]
      refine le_antisymm (le_of_not_gt fun hp => ?_) ENNReal.toReal_nonneg
      obtain ⟨u, hu_ag, hu_s⟩ := (toOuterMeasure_toReal_pos_iff _ _).mp hp
      obtain ⟨huR, huL⟩ := hcond_supp u hu_s
      exact hdiff ((), u) huR huL i hu_ag
    have hhalf := parity2KWPMF_agree_eq_half (coord i)
    have hle := abs_toOuterMeasure_toReal_sub_le_dist
      ((conditionalSnd Q ()).map fun u => u i) parity2KWPMF agreeSet
    rw [hzero, hhalf] at hle
    norm_num at hle
    exact hle
  have hW : (1 / 2 : ℝ) ≤ weightedWasserstein1 (activeUniformWeight univ)
      (conditionalSnd Q ()) (PMF.pi fun _ : Fin m => parity2KWPMF) := by
    have hsum := sum_mul_dist_map_eval_le_weightedWasserstein1
      (fun i => activeUniformWeight_nonneg univ i)
      (conditionalSnd Q ()) (PMF.pi fun _ : Fin m => parity2KWPMF)
    simp_rw [pi_map_eval] at hsum
    refine le_trans ?_ hsum
    have hconst : ∑ i : Fin m, activeUniformWeight univ i * (1 / 2 : ℝ) = 1 / 2 := by
      simp only [activeUniformWeight, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
        Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    rw [← hconst]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hdist_block i) (activeUniformWeight_nonneg univ i)
  unfold martonRectTransport1
  rw [dite_eq_left hR]
  dsimp only
  rw [Fintype.sum_unique, hQ1, one_mul]
  exact hW

/-- **Concrete 2-bit impossibility corollary (`m ≥ 3`)**: no deterministic protocol communicating
at most `2` bits (`p.depth ≤ 2`) can label every leaf `ℓ` with block witness coordinates
`coord ℓ : Fin m → Fin 2` resolving `DiffersAt` across all `m ≥ 3` independent `parity 2` blocks. -/
theorem no_twoBit_protocol_all_blocks_differsAt {m : ℕ} (hm : 3 ≤ m)
    (p : Protocol (Fin m → BitString 2) (Fin m → BitString 2) (Fin m → Fin 2))
    (hp : p.depth ≤ 2) :
    ¬p.Solves (fun x y c => ∀ i : Fin m, DiffersAt (x i) (y i) (c i))
      {x | ∀ i, parity 2 (x i) = true} {y | ∀ i, parity 2 (y i) = false} := by
  intro hsolves
  let proj : Unit × (Fin m → BitString 2 × BitString 2) →
      (Fin m → BitString 2) × (Fin m → BitString 2) :=
    fun uz => (fun i => (uz.2 i).1, fun i => (uz.2 i).2)
  let ν : Unit → Fin m → PMF (BitString 2 × BitString 2) := fun _ _ => parity2KWPMF
  set L := liftedBlockPMF (PMF.pure ()) ν
  have hlt := expected_transport_twoBit_protocol_lt_half hm p hp proj
  have hprob_sum : ∑ ℓ : Fin p.leafCount,
      (L.toOuterMeasure (protocolLeafEvent p proj Set.univ ℓ)).toReal = 1 := by
    rw [sum_toOuterMeasure_protocolLeafEvent,
      (L.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _), ENNReal.toReal_one]
  have hge : (1 / 2 : ℝ) ≤ ∑ ℓ : Fin p.leafCount,
      (L.toOuterMeasure (protocolLeafEvent p proj Set.univ ℓ)).toReal *
        martonRectTransport1 (fun _ => activeUniformWeight univ) (PMF.pure ()) ν
          (protocolLeafEvent p proj Set.univ ℓ) := by
    calc (1 / 2 : ℝ)
        = ∑ ℓ : Fin p.leafCount,
            (L.toOuterMeasure (protocolLeafEvent p proj Set.univ ℓ)).toReal * (1 / 2) := by
          rw [← Finset.sum_mul, hprob_sum, one_mul]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          set Rℓ := protocolLeafEvent p proj Set.univ ℓ
          rcases (ENNReal.toReal_nonneg : 0 ≤ (L.toOuterMeasure Rℓ).toReal).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · have hRℓ := (toOuterMeasure_toReal_pos_iff L Rℓ).mp hpos
            refine mul_le_mul_of_nonneg_left
              (half_le_martonRectTransport1_of_all_blocks_differsAt (by omega) Rℓ hRℓ
                (p.leafOutput ℓ) fun z hzR hzS i => ?_) hpos.le
            have hmem_pi : z.2 ∈ (PMF.pi fun _ : Fin m => parity2KWPMF).support := by
              have hzS' : z ∈ ((PMF.pure ()).bind fun _ =>
                  (PMF.pi fun _ : Fin m => parity2KWPMF).map ((), ·)).support := hzS
              rw [PMF.pure_bind] at hzS'
              obtain ⟨u, hu, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hzS'
              simpa [← congrArg Prod.snd heq] using hu
            have hx : ∀ j, parity 2 (z.2 j).1 = true := fun j =>
              (support_parity2KWPMF ((mem_support_pi_iff _ z.2).mp hmem_pi j)).1
            have hy : ∀ j, parity 2 (z.2 j).2 = false := fun j =>
              (support_parity2KWPMF ((mem_support_pi_iff _ z.2).mp hmem_pi j)).2
            have hout := Protocol.run_eq_leafOutput (p := p) (i := ℓ) hzR.2.1 hzR.2.2
            exact hout ▸ hsolves _ hx _ hy i
  linarith

end Cslib.Circuits.Boolean
