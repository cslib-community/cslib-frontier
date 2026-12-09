/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore
public import CslibFrontier.Probability.ApproximateCounting.Relative
public import CslibFrontier.Probability.BitString.LinearHash
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.PMF.Coin

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.EntropyExtraction
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.LinarithCast

/-!
# Probability-Level `DistOWPuzz ⇒ Weak OWPuzz` and Pairwise-Hash Conditional Sampler Steps

This module formalizes two probability-level, black-box intermediate steps over finite `PMF`
distributions and unbounded `PMF` maps (without instantiating concrete `BQP`, `QPT`, or
`FBPP^{NP}` machine/oracle complexity classes; uniform complexity-class wrappers are tracked in
#12301):

1. **Probability-level distributional-to-weak one-way puzzle reduction step** (a step after
   Chung–Goldin–Gray [ChungGoldinGray2024] and Impagliazzo–Luby [ImpagliazzoLuby1989]): given any
   1-bit distributional puzzle sampler `S : PMF (P × Bool)`, taking `m` i.i.d. copies `(p⃗, a⃗)`
   and revealing a 2-universal linear hash `h_k(a⃗)` at uniform length `k ∈ {0, …, kMax}` produces
   a weak one-way puzzle whose unbounded verifier checks hash consistency and clipped-surprisal
   typicality. Both a fixed-`k` step
   (`Cslib.Crypto.Quantum.Microcrypt.distOWPuzz_to_weakOWPuzz_fixedK`) and a uniform, zero-advice,
   zero-verifier-call self-estimating step
   (`Cslib.Crypto.Quantum.Microcrypt.distOWPuzz_to_weakOWPuzz_core`) convert any weak-puzzle
   breaker `B` into a distributional inverter via conditioned KL divergence, product-reference KL
   superadditivity, Pinsker's inequality, and the leftover hash lemma. Because the reduction is
   black-box in `S` and `B`, it chains directly with
   `CslibFrontier.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore`
   (`Cslib.Crypto.Quantum.Microcrypt.weakOWPuzz_of_hardZeroProbApprox`).
2. **Probability-level pairwise-hash approximate-counting conditional sampler step** (a step after
   [Stockmeyer1983]): reusing `Cslib.Probability.ApproximateCounting.Relative` over
   pairwise-independent affine hash families (`affineHash`) on finite randomness fibers
   (`prefixBitFiber`), defines a `PMF`-level conditional bit sampler `approxCountCondBitSampler`
   and bounds its expected conditional TV error
   (`Cslib.Crypto.Quantum.Microcrypt.pairwiseHash_approxCount_conditionalSampler`,
   `Cslib.Crypto.Quantum.Microcrypt.approxCountPrefixInverter_tv_le_inv_pow`). No `NP` oracle
   machine or `FBPP^{NP}` query-count semantics is formalized here (#12301).

## Main definitions

* `Cslib.Crypto.Quantum.Microcrypt.distInverterTVError`,
  `Cslib.Crypto.Quantum.Microcrypt.OneWayPuzzle`,
  `Cslib.Crypto.Quantum.Microcrypt.puzzleCompletenessError`,
  `Cslib.Crypto.Quantum.Microcrypt.puzzleFailProb`: distributional and weak one-way puzzle
  interfaces and error metrics.
* `Cslib.Crypto.Quantum.Microcrypt.OneBitPuzzleEnsemble`,
  `Cslib.Crypto.Quantum.Microcrypt.prefixPuzzleEnsemble`,
  `Cslib.Crypto.Quantum.Microcrypt.WeakOWPuzzEnsemble`,
  `Cslib.Crypto.Quantum.Microcrypt.HasNegligibleCompletenessError`,
  `Cslib.Crypto.Quantum.Microcrypt.IsWeakOWPuzzAgainst`: asymptotic ensemble interfaces.
* `Cslib.Crypto.Quantum.Microcrypt.clippedSurprisal`,
  `Cslib.Crypto.Quantum.Microcrypt.clippedCondEntropy`,
  `Cslib.Crypto.Quantum.Microcrypt.condProd`,
  `Cslib.Crypto.Quantum.Microcrypt.IsTypicalAnswer`: rare-bit clipping and typical answer sets.
* `Cslib.Crypto.Quantum.Microcrypt.HashPuzzle`,
  `Cslib.Crypto.Quantum.Microcrypt.prefixLinearHash`,
  `Cslib.Crypto.Quantum.Microcrypt.hashPuzzleSampler`,
  `Cslib.Crypto.Quantum.Microcrypt.hashPuzzleVer`,
  `Cslib.Crypto.Quantum.Microcrypt.hashWeakOWPuzz`,
  `Cslib.Crypto.Quantum.Microcrypt.hashPuzzleFailAt`,
  `Cslib.Crypto.Quantum.Microcrypt.exactMatchProb`: 2-universal linear hash weak one-way puzzle.
* `Cslib.Crypto.Quantum.Microcrypt.fixedKInverter`,
  `Cslib.Crypto.Quantum.Microcrypt.exactMatchTrialPMF`,
  `Cslib.Crypto.Quantum.Microcrypt.exactMatchTranscriptPMF`,
  `Cslib.Crypto.Quantum.Microcrypt.estThreshold`,
  `Cslib.Crypto.Quantum.Microcrypt.estHashLen`,
  `Cslib.Crypto.Quantum.Microcrypt.uniformSelfEstInverter`,
  `Cslib.Crypto.Quantum.Microcrypt.hashWeakOWPuzzEnsemble`: fixed-`k` and uniform self-estimating
  black-box distributional inverters.
* `Cslib.Crypto.Quantum.Microcrypt.classicalSamplerDist`,
  `Cslib.Crypto.Quantum.Microcrypt.prefixBitFiber`,
  `Cslib.Crypto.Quantum.Microcrypt.KeyedClassicalSampler`,
  `Cslib.Crypto.Quantum.Microcrypt.ClassicalSamplerEnsemble`,
  `Cslib.Crypto.Quantum.Microcrypt.ratioToUnitInterval`,
  `Cslib.Crypto.Quantum.Microcrypt.approxCountCondBitSampler`,
  `Cslib.Crypto.Quantum.Microcrypt.approxCountPrefixInverter`: probability-level
  pairwise-independent approximate-counting conditional sampler for finite-randomness classical
  samplers.

## Main results

* `Cslib.Crypto.Quantum.Microcrypt.conditionalEntropy_sub_clippedCondEntropy_le`,
  `Cslib.Crypto.Quantum.Microcrypt.typical_condProd_bounds`,
  `Cslib.Crypto.Quantum.Microcrypt.typical_card_le`,
  `Cslib.Crypto.Quantum.Microcrypt.not_isTypicalAnswer_prob_le`: rare-bit clipping entropy loss,
  typical-set probability/cardinality bounds, and Hoeffding typical-set concentration.
* `Cslib.Crypto.Quantum.Microcrypt.hashWeakOWPuzz_completeness_le`,
  `Cslib.Crypto.Quantum.Microcrypt.hashPuzzleFailAt_le_mul_puzzleFailProb`,
  `Cslib.Crypto.Quantum.Microcrypt.exactMatchProb_le_of_low_k`,
  `Cslib.Crypto.Quantum.Microcrypt.exactMatchProb_ge_of_high_k`: hash puzzle completeness,
  level-wise failure bound, and low-`k`/high-`k` exact-match phase transition.
* `Cslib.Crypto.Quantum.Microcrypt.kl_sum_marginals_le_kl_pi`,
  `Cslib.Crypto.Quantum.Microcrypt.distOWPuzz_to_weakOWPuzz_fixedK`,
  `Cslib.Crypto.Quantum.Microcrypt.distOWPuzz_to_weakOWPuzz_core`: product-reference KL
  superadditivity, fixed-`k` and uniform self-estimated `DistOWPuzz ⇒ Weak OWPuzz` TV bounds.
* `Cslib.Crypto.Quantum.Microcrypt.hashWeakOWPuzzEnsemble_negligible_completeness`,
  `Cslib.Crypto.Quantum.Microcrypt.weakOWPuzz_of_distOWPuzz`,
  `Cslib.Crypto.Quantum.Microcrypt.weakOWPuzz_of_hardZeroProbApprox`: asymptotic negligible
  completeness, `DistOWPuzz ⇒ Weak OWPuzz` contrapositive, and end-to-end chaining with
  `SamplingOWPuzzCore` (`HardSampling ⇒ DistOWPuzz ⇒ Weak OWPuzz`).
* `Cslib.Crypto.Quantum.Microcrypt.pairwiseHash_approxCount_condBit_tv_le`,
  `Cslib.Crypto.Quantum.Microcrypt.pairwiseHash_approxCount_conditionalSampler`,
  `Cslib.Crypto.Quantum.Microcrypt.approxCountPrefixInverter_tv_le_inv_pow`: probability-level
  conditional TV error bounds for the `relativeHashEstimate`-based conditional bit sampler.

## References

* [K.-M. Chung, E. Goldin, M. Gray, *On Central Primitives for Quantum Cryptography with
  Classical Communication*][ChungGoldinGray2024].
* [R. Impagliazzo, M. Luby, *One-Way Functions are Essential for Complexity Based
  Cryptography*][ImpagliazzoLuby1989].
* [L. Stockmeyer, *The complexity of approximate counting*][Stockmeyer1983].
-/

set_option autoImplicit false

open Finset
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Quantum.Microcrypt

open Cslib Cslib.Probability

public section

/-! ### Section 1: Distributional and Weak One-Way Puzzle Interfaces -/

/-- Expected conditional total variation (statistical) error of a distributional inverter
`A : P → PMF Bool` against a 1-bit puzzle sampler `S : PMF (P × Bool)`. -/
@[expose] noncomputable def distInverterTVError {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (A : P → PMF Bool) : ℝ :=
  dist S ((S.map Prod.fst).bind fun p => (A p).map (p, ·))

/-- A one-way puzzle over finite puzzle and answer spaces, consisting of a joint sampler `samp`
and an unbounded verification predicate `ver`. -/
structure OneWayPuzzle (Puzz Ans : Type*) where
  /-- Joint puzzle-answer sampler `(puzz, ans) ~ samp`. -/
  samp : PMF (Puzz × Ans)
  /-- Unbounded verification predicate accepting valid `(puzz, ans)` pairs. -/
  ver : Puzz → Ans → Prop

/-- Completeness error `Pr_{(puzz, ans) ~ O.samp}[¬ O.ver puzz ans]` of a one-way puzzle. -/
@[expose] noncomputable def puzzleCompletenessError {Puzz Ans : Type*}
    (O : OneWayPuzzle Puzz Ans) : ℝ :=
  (O.samp.toOuterMeasure {pa | ¬ O.ver pa.1 pa.2}).toReal

/-- Failure probability `Pr_{puzz, ans' ~ B puzz}[¬ O.ver puzz ans']` of a puzzle breaker `B`. -/
@[expose] noncomputable def puzzleFailProb {Puzz Ans : Type*}
    (O : OneWayPuzzle Puzz Ans) (B : Puzz → PMF Ans) : ℝ :=
  (((O.samp.map Prod.fst).bind fun z => (B z).map (z, ·)).toOuterMeasure
    {pa | ¬ O.ver pa.1 pa.2}).toReal

/-- An indexed asymptotic family of 1-bit distributional puzzle samplers. -/
structure OneBitPuzzleEnsemble where
  /-- Puzzle space at security parameter `lam`. -/
  Puzz : ℕ → Type
  /-- Finiteness of the puzzle space at each `lam`. -/
  fintypePuzz : ∀ lam, Fintype (Puzz lam)
  /-- 1-bit puzzle sampler at security parameter `lam`. -/
  samp : ∀ lam, PMF (Puzz lam × Bool)

attribute [instance] OneBitPuzzleEnsemble.fintypePuzz

/-- View a `SamplingEnsemble` from `SamplingOWPuzzCore` directly as a `OneBitPuzzleEnsemble` via
`prefixPuzzleSampler`. -/
@[expose] noncomputable def prefixPuzzleEnsemble (E : SamplingEnsemble) : OneBitPuzzleEnsemble where
  Puzz lam := KeyedPrefixPuzzle (E.Key lam) (E.outLen lam)
  fintypePuzz _ := inferInstance
  samp lam := prefixPuzzleSampler (E.family lam) (E.outLen_pos lam)

/-- An indexed asymptotic family of one-way puzzles. -/
structure WeakOWPuzzEnsemble where
  /-- Puzzle space at security parameter `lam`. -/
  Puzz : ℕ → Type
  /-- Answer space at security parameter `lam`. -/
  Ans : ℕ → Type
  /-- Finiteness of the puzzle space at each `lam`. -/
  fintypePuzz : ∀ lam, Fintype (Puzz lam)
  /-- Finiteness of the answer space at each `lam`. -/
  fintypeAns : ∀ lam, Fintype (Ans lam)
  /-- One-way puzzle at security parameter `lam`. -/
  puzzle : ∀ lam, OneWayPuzzle (Puzz lam) (Ans lam)

attribute [instance] WeakOWPuzzEnsemble.fintypePuzz WeakOWPuzzEnsemble.fintypeAns

/-- Negligible completeness error: for every `c : ℕ`, `puzzleCompletenessError ≤ (lam + 1)^{-c}`
for all sufficiently large `lam`. -/
@[expose] def HasNegligibleCompletenessError (W : WeakOWPuzzEnsemble) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ lam, N ≤ lam →
    puzzleCompletenessError (W.puzzle lam) ≤ 1 / ((lam + 1 : ℝ) ^ c)

/-- Weak one-way puzzle security of `W` against a breaker family `B`: failure probability exceeds
`(lam + 1)^{-d}` for all sufficiently large `lam`. -/
@[expose] def IsWeakOWPuzzAgainst (W : WeakOWPuzzEnsemble)
    (B : ∀ lam, W.Puzz lam → PMF (W.Ans lam)) : Prop :=
  ∃ d N : ℕ, ∀ lam, N ≤ lam →
    1 / ((lam + 1 : ℝ) ^ d) < puzzleFailProb (W.puzzle lam) (B lam)

/-- Exact expectation formula for `distInverterTVError` over the puzzle marginal. -/
theorem distInverterTVError_eq_sum_dist {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (A : P → PMF Bool) :
    distInverterTVError S A =
      ∑ p : P, ((S.map Prod.fst) p).toReal * dist (PMF.conditionalSnd S p) (A p) := by
  rw [distInverterTVError]
  conv_lhs => arg 1; rw [← PMF.bind_conditionalSnd S]
  exact PMF.dist_bind_pair (S.map Prod.fst) (PMF.conditionalSnd S) A

/-! ### Section 2: Rare-Bit Clipping, Surprisal Concentration, and Typical Sets -/

/-- Clipped conditional surprisal `min (-log₂ P(b | p)) (log₂ (1 / γ))`. -/
@[expose] noncomputable def clippedSurprisal {P : Type*} (S : PMF (P × Bool))
    (γ : ℝ) (p : P) (b : Bool) : ℝ :=
  min (PMF.surprisal (PMF.conditionalSnd S p) b) (Real.logb 2 γ⁻¹)

/-- Expected clipped conditional surprisal under `(p, b) ~ S`. -/
@[expose] noncomputable def clippedCondEntropy {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (γ : ℝ) : ℝ :=
  ∑ pa : P × Bool, (S pa).toReal * clippedSurprisal S γ pa.1 pa.2

/-- Product conditional answer distribution `P(a⃗ | p⃗) = ∏ j, P(a_j | p_j)`. -/
@[expose] noncomputable def condProd {P : Type*} {m : ℕ}
    (S : PMF (P × Bool)) (ps : Fin m → P) : PMF (BitString m) :=
  PMF.pi fun j : Fin m => PMF.conditionalSnd S (ps j)

/-- Clipped typical answer set `T_{p⃗}`: every coordinate bit has conditional probability `≥ γ`, and
total conditional surprisal stays within `Δ` of `m · H(a | p)`. -/
@[expose] def IsTypicalAnswer {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m : ℕ) (γ Δ : ℝ) (ps : Fin m → P) (as : BitString m) : Prop :=
  (∀ j : Fin m, γ ≤ (PMF.conditionalSnd S (ps j) (as j)).toReal) ∧
    |∑ j : Fin m, PMF.surprisal (PMF.conditionalSnd S (ps j)) (as j) -
      (m : ℝ) * PMF.conditionalEntropy S| ≤ Δ

private theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by positivity)
  rw [Real.log_inv] at h
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private theorem mul_logb_inv_le_one {u : ℝ} (hu0 : 0 < u) :
    u * Real.logb 2 u⁻¹ ≤ 1 := by
  have hlog : Real.log (2 * u)⁻¹ ≤ (2 * u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hsplit : Real.log (2 * u)⁻¹ = Real.log u⁻¹ - Real.log 2 := by
    rw [mul_inv, Real.log_mul (by positivity) (by positivity), Real.log_inv]; ring
  have hmul : u * Real.log u⁻¹ ≤ 1 / 2 + u * (Real.log 2 - 1) := by
    have h1 : Real.log u⁻¹ ≤ (2 * u)⁻¹ - 1 + Real.log 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
    have hcancel : u * (2 * u)⁻¹ = 1 / 2 := by field_simp [hu0.ne']
    linarith [show u * ((2 * u)⁻¹ - 1 + Real.log 2) = u * (2 * u)⁻¹ + u * (Real.log 2 - 1) by ring]
  have hle_half : u * Real.log u⁻¹ ≤ 1 / 2 := by nlinarith [log_two_le_one]
  rw [Real.logb, ← mul_div_assoc]
  exact (div_le_one (by linarith [log_two_ge_half])).mpr (hle_half.trans log_two_ge_half)

private theorem bool_clipped_surprisal_term_le (p : PMF Bool) {γ : ℝ} (hγ0 : 0 < γ) (b : Bool) :
    (p b).toReal * (PMF.surprisal p b - min (PMF.surprisal p b) (Real.logb 2 γ⁻¹)) ≤
      if (p b).toReal < γ then γ else 0 := by
  by_cases hlt : (p b).toReal < γ
  · simp only [hlt, ↓reduceIte]
    rcases (ENNReal.toReal_nonneg (a := p b)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; exact hγ0.le
    · have hle_min : min (PMF.surprisal p b) (Real.logb 2 γ⁻¹) = Real.logb 2 γ⁻¹ := by
        refine min_eq_right ?_
        rw [PMF.surprisal, ← Real.logb_inv]
        exact Real.logb_le_logb_of_le one_lt_two (inv_pos.mpr hγ0)
          ((inv_le_inv₀ hγ0 hpos).mpr hlt.le)
      rw [hle_min, PMF.surprisal, ← Real.logb_inv, ← Real.logb_div (inv_ne_zero hpos.ne')
        (inv_ne_zero hγ0.ne'), inv_div_inv]
      have hbd := mul_le_mul_of_nonneg_left (mul_logb_inv_le_one (div_pos hpos hγ0)) hγ0.le
      have hinv : ((p b).toReal / γ)⁻¹ = γ / (p b).toReal := inv_div _ _
      have hmul : γ * ((p b).toReal / γ * Real.logb 2 (γ / (p b).toReal)) =
          (p b).toReal * Real.logb 2 (γ / (p b).toReal) := by field_simp [hγ0.ne']
      rw [hinv, hmul, mul_one] at hbd
      exact hbd
  · simp only [hlt, ↓reduceIte]
    have hge : γ ≤ (p b).toReal := le_of_not_gt hlt
    have hpos : 0 < (p b).toReal := lt_of_lt_of_le hγ0 hge
    have hsurp : PMF.surprisal p b ≤ Real.logb 2 γ⁻¹ := by
      rw [PMF.surprisal, ← Real.logb_inv]
      exact Real.logb_le_logb_of_le one_lt_two (inv_pos.mpr hpos)
        ((inv_le_inv₀ hpos hγ0).mpr hge)
    rw [min_eq_left hsurp, sub_self, mul_zero]

private theorem bool_clipped_surprisal_gap_le (p : PMF Bool) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1 / 2) :
    (∑ b : Bool, (p b).toReal * (PMF.surprisal p b - min (PMF.surprisal p b) (Real.logb 2 γ⁻¹))) ≤
      γ := by
  refine (Finset.sum_le_sum fun b _ => bool_clipped_surprisal_term_le p hγ0 b).trans ?_
  rw [Fintype.sum_bool]
  have hsum : (p true).toReal + (p false).toReal = 1 := PMF.toReal_true_add_toReal_false p
  by_cases ht : (p true).toReal < γ
  · have hf : ¬ (p false).toReal < γ := by linarith
    simp only [ht, hf, ↓reduceIte, add_zero, le_refl]
  · by_cases hf : (p false).toReal < γ
    · simp only [ht, hf, ↓reduceIte, zero_add, le_refl]
    · simp only [ht, hf, ↓reduceIte, add_zero, hγ0.le]

/-- Clipped conditional entropy never exceeds true conditional entropy. -/
theorem clippedCondEntropy_le_conditionalEntropy {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (γ : ℝ) :
    clippedCondEntropy S γ ≤ PMF.conditionalEntropy S := by
  rw [clippedCondEntropy, PMF.conditionalEntropy_eq_sum_surprisal]
  exact Finset.sum_le_sum fun pa _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) ENNReal.toReal_nonneg

/-- **Rare-bit clipping entropy loss:** clipping conditional surprisal at `log₂ (1 / γ)` reduces
conditional entropy by at most `γ` bits for every `0 < γ ≤ 1 / 2`. -/
theorem conditionalEntropy_sub_clippedCondEntropy_le {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    PMF.conditionalEntropy S - clippedCondEntropy S γ ≤ γ := by
  rw [PMF.conditionalEntropy_eq_sum_surprisal, clippedCondEntropy, ← Finset.sum_sub_distrib]
  have hbind :
      (∑ pa : P × Bool,
          ((S pa).toReal * PMF.surprisal (PMF.conditionalSnd S pa.1) pa.2 -
            (S pa).toReal * clippedSurprisal S γ pa.1 pa.2)) =
        ∑ p : P, ((S.map Prod.fst) p).toReal *
          ∑ b : Bool, (PMF.conditionalSnd S p b).toReal *
            (PMF.surprisal (PMF.conditionalSnd S p) b - clippedSurprisal S γ p b) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hm := congrArg ENNReal.toReal (PMF.marginal_mul_conditionalSnd S p b)
    rw [ENNReal.toReal_mul] at hm
    rw [← hm]; ring
  rw [hbind]
  calc ∑ p : P, ((S.map Prod.fst) p).toReal *
          ∑ b : Bool, (PMF.conditionalSnd S p b).toReal *
            (PMF.surprisal (PMF.conditionalSnd S p) b - clippedSurprisal S γ p b)
      ≤ ∑ p : P, ((S.map Prod.fst) p).toReal * γ :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (bool_clipped_surprisal_gap_le (PMF.conditionalSnd S p) hγ0 hγ1) ENNReal.toReal_nonneg
    _ = γ := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

/-- Every typical answer lies strictly in the support of `condProd S ps` whenever `γ > 0`. -/
theorem typical_mem_support_condProd {P : Type*} [Fintype P] {S : PMF (P × Bool)}
    {m : ℕ} {γ Δ : ℝ} (hγ0 : 0 < γ) {ps : Fin m → P} {as : BitString m}
    (htyp : IsTypicalAnswer S m γ Δ ps as) :
    as ∈ (condProd S ps).support := by
  rw [condProd, PMF.mem_support_pi_iff]
  intro j
  rw [PMF.mem_support_iff]
  intro h0
  have hge := htyp.1 j
  rw [h0, ENNReal.toReal_zero] at hge
  linarith

/-- **Typical-set conditional probability bounds:** every typical answer `as` satisfies
`2^{-(m H̄ + Δ)} ≤ P(as | ps) ≤ 2^{-(m H̄ - Δ)}`. -/
theorem typical_condProd_bounds {P : Type*} [Fintype P] {S : PMF (P × Bool)}
    {m : ℕ} {γ Δ : ℝ} (hγ0 : 0 < γ) {ps : Fin m → P} {as : BitString m}
    (htyp : IsTypicalAnswer S m γ Δ ps as) :
    (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ)) ≤ (condProd S ps as).toReal ∧
      (condProd S ps as).toReal ≤ (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)) := by
  have hsupp := typical_mem_support_condProd hγ0 htyp
  have hsurp : PMF.surprisal (condProd S ps) as =
      ∑ j : Fin m, PMF.surprisal (PMF.conditionalSnd S (ps j)) (as j) :=
    PMF.surprisal_pi (fun j => PMF.conditionalSnd S (ps j)) as hsupp
  rcases abs_sub_le_iff.mp htyp.2 with ⟨hhi, hlo⟩
  have hpos : 0 < (condProd S ps as).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hsupp) (PMF.apply_ne_top _ _)
  refine ⟨?_, ?_⟩
  · rw [← PMF.surprisal_le_iff_mass_ge (condProd S ps) as hsupp, hsurp]; linarith
  · rw [← Real.logb_le_iff_le_rpow one_lt_two hpos]
    have hge : (m : ℝ) * PMF.conditionalEntropy S - Δ ≤ PMF.surprisal (condProd S ps) as := by
      rw [hsurp]; linarith
    rw [PMF.surprisal] at hge; linarith

/-- **Typical-set cardinality bound:** `|{as | IsTypicalAnswer S m γ Δ ps as}| ≤ 2^{m H̄ + Δ}`. -/
theorem typical_card_le {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ) (ps : Fin m → P)
    [DecidablePred (IsTypicalAnswer S m γ Δ ps)] :
    (#{as : BitString m | IsTypicalAnswer S m γ Δ ps as} : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ) := by positivity
  have hsum :
      (#{as : BitString m | IsTypicalAnswer S m γ Δ ps as} : ℝ) *
          (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ)) ≤ 1 := by
    calc (#{as : BitString m | IsTypicalAnswer S m γ Δ ps as} : ℝ) *
            (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ))
        = ∑ _as ∈ Finset.univ.filter (IsTypicalAnswer S m γ Δ ps),
            (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ as ∈ Finset.univ.filter (IsTypicalAnswer S m γ Δ ps), (condProd S ps as).toReal :=
          Finset.sum_le_sum fun _ h => (typical_condProd_bounds hγ0 (Finset.mem_filter.mp h).2).1
      _ ≤ ∑ as : BitString m, (condProd S ps as).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := PMF.sum_toReal (condProd S ps)
  rw [Real.rpow_neg zero_le_two] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsum h2pos.le
  rw [mul_assoc, inv_mul_cancel₀ h2pos.ne', mul_one, one_mul] at hmul
  exact hmul

private theorem single_rare_bit_prob_le {P : Type*} [Finite P] (S : PMF (P × Bool))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    (S.toOuterMeasure {pa | (PMF.conditionalSnd S pa.1 pa.2).toReal < γ}).toReal ≤ γ := by
  let _ := Fintype.ofFinite P
  have hinner : ∀ p : P,
      (((PMF.conditionalSnd S p).map (p, ·)).toOuterMeasure
        {pa | (PMF.conditionalSnd S pa.1 pa.2).toReal < γ}).toReal ≤ γ := by
    intro p
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_toReal, Fintype.sum_bool]
    have hsum := PMF.toReal_true_add_toReal_false (PMF.conditionalSnd S p)
    change (if (PMF.conditionalSnd S p true).toReal < γ then (PMF.conditionalSnd S p true).toReal
        else 0) +
      (if (PMF.conditionalSnd S p false).toReal < γ then (PMF.conditionalSnd S p false).toReal
        else 0) ≤ γ
    by_cases ht : (PMF.conditionalSnd S p true).toReal < γ
    · have hf : ¬ (PMF.conditionalSnd S p false).toReal < γ := by linarith
      simp only [ht, hf, ↓reduceIte, add_zero, ht.le]
    · by_cases hf : (PMF.conditionalSnd S p false).toReal < γ
      · simp only [ht, hf, ↓reduceIte, zero_add, hf.le]
      · simp only [ht, hf, ↓reduceIte, add_zero, hγ0.le]
  conv_lhs => arg 1; arg 1; rw [← PMF.bind_conditionalSnd S]
  rw [PMF.toOuterMeasure_bind_toReal]
  calc _ ≤ ∑ p : P, ((S.map Prod.fst) p).toReal * γ :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hinner p) ENNReal.toReal_nonneg
    _ = γ := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

private theorem clippedSurprisal_mem_Icc {P : Type*} (S : PMF (P × Bool))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (p : P) (b : Bool) :
    clippedSurprisal S γ p b ∈ Set.Icc 0 (Real.logb 2 γ⁻¹) := by
  have hlog : 0 ≤ Real.logb 2 γ⁻¹ :=
    Real.logb_nonneg one_lt_two (by rw [one_le_inv₀ hγ0]; linarith)
  exact ⟨le_min (PMF.surprisal_nonneg _ _) hlog, min_le_right _ _⟩

private theorem not_typical_subset_rare_union_hoeffding {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    {ω : Fin m → P × Bool | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)} ⊆
      (⋃ j : Fin m, {ω : Fin m → P × Bool |
          (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ}) ∪
      {ω : Fin m → P × Bool |
        Δ - (m : ℝ) * γ ≤
          |∑ j : Fin m, clippedSurprisal S γ (ω j).1 (ω j).2 -
            ∑ _j : Fin m, ∑ pa : P × Bool, (S pa).toReal * clippedSurprisal S γ pa.1 pa.2|} := by
  intro ω hω
  by_cases hrare : ∃ j : Fin m, (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ
  · exact Or.inl (Set.mem_iUnion.mpr hrare)
  · right
    push Not at hrare
    have heq : (∑ j : Fin m, PMF.surprisal (PMF.conditionalSnd S (ω j).1) (ω j).2) =
        ∑ j : Fin m, clippedSurprisal S γ (ω j).1 (ω j).2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hge := hrare j
      have hpos : 0 < (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal := lt_of_lt_of_le hγ0 hge
      have hle : PMF.surprisal (PMF.conditionalSnd S (ω j).1) (ω j).2 ≤ Real.logb 2 γ⁻¹ := by
        rw [PMF.surprisal, ← Real.logb_inv]
        exact Real.logb_le_logb_of_le one_lt_two (inv_pos.mpr hpos)
          ((inv_le_inv₀ hpos hγ0).mpr hge)
      exact (min_eq_left hle).symm
    have hnot : Δ < |∑ j : Fin m, PMF.surprisal (PMF.conditionalSnd S (ω j).1) (ω j).2 -
        (m : ℝ) * PMF.conditionalEntropy S| := by
      by_contra hle; exact hω ⟨hrare, le_of_not_gt hle⟩
    have hmean :
        (∑ _j : Fin m, ∑ pa : P × Bool, (S pa).toReal * clippedSurprisal S γ pa.1 pa.2) =
          (m : ℝ) * clippedCondEntropy S γ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, clippedCondEntropy]
    have hgap1 := clippedCondEntropy_le_conditionalEntropy S γ
    have hgap2 := conditionalEntropy_sub_clippedCondEntropy_le S hγ0 hγ1
    have h1 := abs_sub_le (∑ j : Fin m, clippedSurprisal S γ (ω j).1 (ω j).2)
      ((m : ℝ) * clippedCondEntropy S γ) ((m : ℝ) * PMF.conditionalEntropy S)
    have h2 : |(m : ℝ) * clippedCondEntropy S γ - (m : ℝ) * PMF.conditionalEntropy S| ≤
        (m : ℝ) * γ := by
      rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]
    rw [heq] at hnot; change Δ - (m : ℝ) * γ ≤ _; rw [hmean]; linarith

/-- **Typical-set concentration (Hoeffding + rare-bit union bound):** for `0 < γ ≤ 1 / 2` and
`m * γ ≤ Δ`, an `m`-fold i.i.d. draw `(p⃗, a⃗) ~ S^m` fails typicality with probability at most
`m * γ + 2 * exp(-2 * (Δ - m * γ)^2 / (m * (log₂ (1 / γ))^2))`. -/
theorem not_isTypicalAnswer_prob_le {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hΔ : (m : ℝ) * γ ≤ Δ) :
    ((PMF.pi fun _ : Fin m => S).toOuterMeasure
      {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal ≤
      (m : ℝ) * γ +
        2 * Real.exp (-2 * (Δ - (m : ℝ) * γ) ^ 2 / ((m : ℝ) * (Real.logb 2 γ⁻¹) ^ 2)) := by
  let P_m := PMF.pi fun _ : Fin m => S
  let badRare : Set (Fin m → P × Bool) :=
    ⋃ j : Fin m, {ω | (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ}
  let badDev : Set (Fin m → P × Bool) :=
    {ω | Δ - (m : ℝ) * γ ≤ |∑ j : Fin m, clippedSurprisal S γ (ω j).1 (ω j).2 -
      ∑ _j : Fin m, ∑ pa : P × Bool, (S pa).toReal * clippedSurprisal S γ pa.1 pa.2|}
  have hunion :
      (P_m.toOuterMeasure
        {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal ≤
        (P_m.toOuterMeasure badRare).toReal + (P_m.toOuterMeasure badDev).toReal :=
    (PMF.toOuterMeasure_toReal_mono P_m (not_typical_subset_rare_union_hoeffding S m hγ0 hγ1)).trans
      (ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
        (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _))
  have hrare_bd : (P_m.toOuterMeasure badRare).toReal ≤ (m : ℝ) * γ := by
    have hbi : badRare = ⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {ω : Fin m → P × Bool | (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ} := by
      ext ω; simp only [badRare, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    rw [hbi]
    calc (P_m.toOuterMeasure _).toReal
        ≤ ∑ j : Fin m, (P_m.toOuterMeasure
            {ω | (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ}).toReal :=
          PMF.toOuterMeasure_toReal_biUnion_finset_le P_m Finset.univ _
      _ ≤ ∑ _j : Fin m, γ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hmap := PMF.pi_map_eval (fun _ : Fin m => S) j
          have heq : P_m.toOuterMeasure {ω | (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ} =
              S.toOuterMeasure {pa | (PMF.conditionalSnd S pa.1 pa.2).toReal < γ} := by
            rw [← hmap, PMF.toOuterMeasure_map_apply]; rfl
          rw [heq]; exact single_rare_bit_prob_le S hγ0 hγ1
      _ = (m : ℝ) * γ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlog : 0 ≤ Real.logb 2 γ⁻¹ :=
    Real.logb_nonneg one_lt_two (by rw [one_le_inv₀ hγ0]; linarith)
  have hhoeff := PMF.pi_sum_abs_sub_mean_ge (fun _ : Fin m => S)
    (fun _ pa => clippedSurprisal S γ pa.1 pa.2) hlog
    (fun _ pa _ => clippedSurprisal_mem_Icc S hγ0 hγ1 pa.1 pa.2) (sub_nonneg.mpr hΔ)
  simp only [Fintype.card_fin] at hhoeff
  linarith

/-! ### Section 3: 2-Universal Linear Hash Weak One-Way Puzzle & Exact-Match Phase Transition -/

/-- A hashed puzzle instance `(p⃗, k, rows, z)` carrying `m` base puzzles, hash length `k ≤ kMax`,
a shared `kMax × m` Boolean matrix `rows`, and a `k`-bit digest `z`. -/
structure HashPuzzle (P : Type*) (m kMax : ℕ) where
  /-- The `m` base puzzles `p⃗`. -/
  puzzles : Fin m → P
  /-- Selected hash output length `k ∈ {0, …, kMax}`. -/
  hashLen : Fin (kMax + 1)
  /-- Public Boolean matrix whose first `hashLen` rows define the 2-universal linear hash. -/
  rows : Fin kMax → BitString m
  /-- The `hashLen`-bit digest `z`. -/
  digest : BitString hashLen.val
  deriving DecidableEq

instance instFintypeHashPuzzle {P : Type*} [Fintype P] {m kMax : ℕ} :
    Fintype (HashPuzzle P m kMax) :=
  Fintype.ofEquiv ((Fin m → P) × (Fin kMax → BitString m) × Σ k : Fin (kMax + 1), BitString k.val)
    { toFun := fun ⟨ps, rows, ⟨k, z⟩⟩ => ⟨ps, k, rows, z⟩
      invFun := fun q => (q.puzzles, q.rows, ⟨q.hashLen, q.digest⟩)
      left_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- 2-universal linear hash using the first `k` rows of a `kMax × m` Boolean matrix. -/
@[expose] def prefixLinearHash {m kMax : ℕ} (k : Fin (kMax + 1))
    (rows : Fin kMax → BitString m) (a : BitString m) : BitString k.val :=
  BitString.LinearHash.hash (rows ∘ Fin.castLE (Nat.lt_succ_iff.mp k.isLt)) a

/-- Joint puzzle-answer sampler for the hashed weak one-way puzzle: sample `m` i.i.d. pairs
`(p⃗, a⃗) ~ S^m`, uniform `k ~ Fin (kMax + 1)`, uniform `rows`, and output
`(⟨p⃗, k, rows, h_k(a⃗)⟩, a⃗)`. -/
@[expose] noncomputable def hashPuzzleSampler {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax : ℕ) : PMF (HashPuzzle P m kMax × BitString m) :=
  (PMF.pi fun _ : Fin m => S).bind fun ω =>
    (PMF.uniformOfFintype (Fin (kMax + 1))).bind fun k =>
      (PMF.uniformOfFintype (Fin kMax → BitString m)).map fun rows =>
        let ps := fun j => (ω j).1
        let as := fun j => (ω j).2
        (⟨ps, k, rows, prefixLinearHash k rows as⟩, as)

/-- Unbounded verifier for the hashed weak one-way puzzle: accepts `(q, a')` iff `a'` hashes to
`q.digest` under `q.rows` and belongs to the typical set `T_{q.puzzles}`. -/
@[expose] def hashPuzzleVer {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m kMax : ℕ) (γ Δ : ℝ) (q : HashPuzzle P m kMax) (a' : BitString m) : Prop :=
  prefixLinearHash q.hashLen q.rows a' = q.digest ∧ IsTypicalAnswer S m γ Δ q.puzzles a'

/-- The hashed weak one-way puzzle constructed from a 1-bit distributional puzzle `S`. -/
@[expose] noncomputable def hashWeakOWPuzz {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax : ℕ) (γ Δ : ℝ) :
    OneWayPuzzle (HashPuzzle P m kMax) (BitString m) where
  samp := hashPuzzleSampler S m kMax
  ver := hashPuzzleVer S m kMax γ Δ

/-- Level-`k` failure probability of breaker `B` on honest hashed puzzles of length `k`. -/
@[expose] noncomputable def hashPuzzleFailAt {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax : ℕ) (γ Δ : ℝ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) : ℝ :=
  (((PMF.pi fun _ : Fin m => S).bind fun ω =>
      (PMF.uniformOfFintype (Fin kMax → BitString m)).bind fun rows =>
        let ps := fun j => (ω j).1
        let as := fun j => (ω j).2
        let q : HashPuzzle P m kMax := ⟨ps, k, rows, prefixLinearHash k rows as⟩
        (B q).map fun a' => (q, a')).toOuterMeasure
    {pa | ¬ hashPuzzleVer S m kMax γ Δ pa.1 pa.2}).toReal

/-- Exact-match probability `Pr[B(p⃗, k, rows, h_k(a⃗)) = a⃗]` at hash length `k` on honest `S^m`
draws (computable by uniform self-estimation with zero calls to `Ver`). -/
@[expose] noncomputable def exactMatchProb {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax : ℕ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) : ℝ :=
  (((PMF.pi fun _ : Fin m => S).bind fun ω =>
      (PMF.uniformOfFintype (Fin kMax → BitString m)).bind fun rows =>
        let ps := fun j => (ω j).1
        let as := fun j => (ω j).2
        (B ⟨ps, k, rows, prefixLinearHash k rows as⟩).map fun a' => (as, a')).toOuterMeasure
    {p | p.1 = p.2}).toReal

open Classical in
private theorem hashWeakOWPuzz_completeness_eq_not_typical {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax : ℕ) (γ Δ : ℝ) :
    puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ) =
      ((PMF.pi fun _ : Fin m => S).toOuterMeasure
        {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal := by
  rw [puzzleCompletenessError, hashWeakOWPuzz, hashPuzzleSampler, PMF.toOuterMeasure_bind_toReal,
    PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hinner :
      (((PMF.uniformOfFintype (Fin (kMax + 1))).bind fun k =>
          (PMF.uniformOfFintype (Fin kMax → BitString m)).map fun rows =>
            (⟨fun j => (ω j).1, k, rows,
              prefixLinearHash k rows (fun j => (ω j).2)⟩, fun j => (ω j).2)).toOuterMeasure
        {pa | ¬ hashPuzzleVer S m kMax γ Δ pa.1 pa.2}).toReal =
      if ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2) then 1 else 0 := by
    rw [PMF.toOuterMeasure_bind_toReal]
    have hrow : ∀ k : Fin (kMax + 1),
        (((PMF.uniformOfFintype (Fin kMax → BitString m)).map fun rows =>
            (⟨fun j => (ω j).1, k, rows,
              prefixLinearHash k rows (fun j => (ω j).2)⟩, fun j => (ω j).2)).toOuterMeasure
          {pa | ¬ hashPuzzleVer S m kMax γ Δ pa.1 pa.2}).toReal =
        if ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2) then 1 else 0 := by
      intro k
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_toReal]
      by_cases h : IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)
      · simp only [Set.mem_preimage, Set.mem_ofPred_eq, hashPuzzleVer, true_and, h,
          not_true_eq_false, ↓reduceIte, Finset.sum_const_zero]
      · simp only [Set.mem_preimage, Set.mem_ofPred_eq, hashPuzzleVer, true_and, h,
          not_false_eq_true, ↓reduceIte, PMF.sum_toReal]
    simp_rw [hrow, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
  rw [hinner]
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> ring

/-- **Completeness of `hashWeakOWPuzz`:** honest `(p⃗, a⃗)` always satisfies the hash check, so
completeness error equals the typicality failure probability. -/
theorem hashWeakOWPuzz_completeness_le {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hΔ : (m : ℝ) * γ ≤ Δ) :
    puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ) ≤
      (m : ℝ) * γ +
        2 * Real.exp (-2 * (Δ - (m : ℝ) * γ) ^ 2 / ((m : ℝ) * (Real.logb 2 γ⁻¹) ^ 2)) := by
  rw [hashWeakOWPuzz_completeness_eq_not_typical]
  exact not_isTypicalAnswer_prob_le S m hγ0 hγ1 hΔ

/-- Exact average decomposition of `puzzleFailProb` across uniform `k : Fin (kMax + 1)`. -/
theorem puzzleFailProb_eq_avg_hashPuzzleFailAt {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax : ℕ) (γ Δ : ℝ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) :
    puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B =
      ((kMax + 1 : ℝ)⁻¹) * ∑ k : Fin (kMax + 1), hashPuzzleFailAt S m kMax γ Δ B k := by
  rw [puzzleFailProb, hashWeakOWPuzz, hashPuzzleSampler]
  simp only [pmf_norm, PMF.toOuterMeasure_bind_toReal]
  have hcard : ∀ k : Fin (kMax + 1),
      ((PMF.uniformOfFintype (Fin (kMax + 1))) k).toReal = ((kMax + 1 : ℝ)⁻¹) := fun k => by
    rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.cast_add, Nat.cast_one]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hashPuzzleFailAt, PMF.toOuterMeasure_bind_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.toOuterMeasure_bind_toReal]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun rows _ => by ring

/-- Level-wise failure bound: every single hash length `k` has failure probability at most
`(kMax + 1) · puzzleFailProb`. -/
theorem hashPuzzleFailAt_le_mul_puzzleFailProb {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax : ℕ) (γ Δ : ℝ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) :
    hashPuzzleFailAt S m kMax γ Δ B k ≤
      (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B := by
  rw [puzzleFailProb_eq_avg_hashPuzzleFailAt]
  have hkpos : (0 : ℝ) < (kMax + 1 : ℝ) := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ hkpos.ne', one_mul]
  exact Finset.single_le_sum (f := fun j => hashPuzzleFailAt S m kMax γ Δ B j)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ k)

private theorem sum_hash_preimage_le_two_pow {m kMax : ℕ} (k : Fin (kMax + 1))
    (rows : Fin kMax → BitString m) (f : BitString k.val → PMF (BitString m)) :
    (∑ a : BitString m, (f (prefixLinearHash k rows a) a).toReal) ≤ (2 : ℝ) ^ k.val := by
  have hgroup :
      (∑ a : BitString m, (f (prefixLinearHash k rows a) a).toReal) =
        ∑ z : BitString k.val,
          ∑ a ∈ Finset.univ.filter (fun a => prefixLinearHash k rows a = z),
            (f z a).toReal := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := prefixLinearHash k rows)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  rw [hgroup]
  calc ∑ z : BitString k.val,
          ∑ a ∈ Finset.univ.filter (fun a => prefixLinearHash k rows a = z), (f z a).toReal
      ≤ ∑ z : BitString k.val, ∑ a : BitString m, (f z a).toReal :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    _ = ∑ _z : BitString k.val, (1 : ℝ) := Finset.sum_congr rfl fun z _ => PMF.sum_toReal (f z)
    _ = (2 : ℝ) ^ k.val := by
        rw [Finset.sum_const, Finset.card_univ, Cslib.BitString.card, nsmul_eq_mul, mul_one,
          Nat.cast_pow, Nat.cast_ofNat]

open Classical in
private theorem low_k_per_ps_le {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) (ps : Fin m → P) :
    let U := PMF.uniformOfFintype (Fin kMax → BitString m)
    (∑ as : BitString m, (condProd S ps as).toReal *
      ∑ rows, (U rows).toReal * (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal) ≤
    (∑ as : BitString m, (condProd S ps as).toReal *
      if IsTypicalAnswer S m γ Δ ps as then (0 : ℝ) else 1) +
    (2 : ℝ) ^ ((k.val : ℝ) - ((m : ℝ) * PMF.conditionalEntropy S - Δ)) := by
  classical
  intro U
  have hsplit :
      (∑ as : BitString m, (condProd S ps as).toReal *
        ∑ rows, (U rows).toReal * (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal) ≤
      (∑ as : BitString m, (condProd S ps as).toReal *
        if IsTypicalAnswer S m γ Δ ps as then (0 : ℝ) else 1) +
      (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)) *
        ∑ as : BitString m,
          ∑ rows, (U rows).toReal * (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun as _ => ?_
    by_cases ht : IsTypicalAnswer S m γ Δ ps as
    · simp only [ht, ↓reduceIte, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (typical_condProd_bounds hγ0 ht).2
        (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    · simp only [ht, ↓reduceIte, mul_one]
      have hle1 : (∑ rows, (U rows).toReal *
          (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal) ≤ 1 := by
        calc _ ≤ ∑ rows, (U rows).toReal * 1 := Finset.sum_le_sum fun rows _ =>
              mul_le_mul_of_nonneg_left (PMF.toReal_apply_le_one _ _) ENNReal.toReal_nonneg
          _ = 1 := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
      have h1 := mul_le_of_le_one_right (ENNReal.toReal_nonneg (a := condProd S ps as)) hle1
      have h2 : 0 ≤ (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)) *
          ∑ rows, (U rows).toReal * (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      linarith
  refine hsplit.trans (add_le_add le_rfl ?_)
  have hcomm :
      (∑ as : BitString m, ∑ rows, (U rows).toReal *
        (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal) =
      ∑ rows, (U rows).toReal *
        ∑ as : BitString m, (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hcomm]
  calc (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)) *
          ∑ rows, (U rows).toReal *
            ∑ as : BitString m, (B ⟨ps, k, rows, prefixLinearHash k rows as⟩ as).toReal
      ≤ (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)) *
          ∑ rows, (U rows).toReal * (2 : ℝ) ^ k.val :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun rows _ =>
          mul_le_mul_of_nonneg_left
            (sum_hash_preimage_le_two_pow k rows (fun z => B ⟨ps, k, rows, z⟩))
            ENNReal.toReal_nonneg) (by positivity)
    _ = (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)) * (2 : ℝ) ^ k.val := by
        rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    _ = (2 : ℝ) ^ ((k.val : ℝ) - ((m : ℝ) * PMF.conditionalEntropy S - Δ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) k.val, ← Real.rpow_add two_pos]; congr 1; ring

/-- **Low-`k` anti-match bound:** when `k` is small compared to `m H̄ - Δ`, any breaker `B`
recovers the exact honest answer `a⃗` with probability at most `δ_typ + 2^{k - (m H̄ - Δ)}`. -/
theorem exactMatchProb_le_of_low_k {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) :
    exactMatchProb S m kMax B k ≤
      ((PMF.pi fun _ : Fin m => S).toOuterMeasure
        {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal +
      (2 : ℝ) ^ ((k.val : ℝ) - ((m : ℝ) * PMF.conditionalEntropy S - Δ)) := by
  classical
  let U := PMF.uniformOfFintype (Fin kMax → BitString m)
  let joint := (PMF.pi fun _ : Fin m => S).map fun ω => (fun j => (ω j).1, fun j => (ω j).2)
  have hrewrite : exactMatchProb S m kMax B k =
      ∑ p : (Fin m → P) × BitString m, (joint p).toReal *
        ∑ rows, (U rows).toReal * (B ⟨p.1, k, rows, prefixLinearHash k rows p.2⟩ p.2).toReal := by
    rw [exactMatchProb, PMF.toOuterMeasure_bind_toReal,
      show (∑ p : (Fin m → P) × BitString m, (joint p).toReal * _) =
          ∑ ω : Fin m → P × Bool, ((PMF.pi fun _ : Fin m => S) ω).toReal * _ from
        PMF.sum_map_mul _ _ _]
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1; rw [PMF.toOuterMeasure_bind_toReal]
    refine Finset.sum_congr rfl fun rows _ => ?_
    congr 1; rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_toReal,
      Finset.sum_eq_single (fun j => (ω j).2)]
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, ↓reduceIte]
    · intro a' _ ha'; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ha'.symm, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htyp_eq :
      ((PMF.pi fun _ : Fin m => S).toOuterMeasure
        {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal =
      ∑ ps : Fin m → P, ((PMF.pi fun _ : Fin m => S.map Prod.fst) ps).toReal *
        ∑ as : BitString m, (condProd S ps as).toReal *
          if IsTypicalAnswer S m γ Δ ps as then (0 : ℝ) else 1 := by
    have h1 : ((PMF.pi fun _ : Fin m => S).toOuterMeasure
          {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal =
        (joint.toOuterMeasure {p | ¬ IsTypicalAnswer S m γ Δ p.1 p.2}).toReal := by
      rw [PMF.toOuterMeasure_map_apply]; rfl
    rw [h1]
    dsimp only [joint]
    rw [PMF.pi_joint_eq_bind_conditionalSnd, PMF.toOuterMeasure_bind_toReal]
    refine Finset.sum_congr rfl fun ps _ => ?_
    congr 1; rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun as _ => by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, condProd]; split_ifs <;> ring
  rw [hrewrite, htyp_eq]
  dsimp only [joint]
  rw [PMF.pi_joint_eq_bind_conditionalSnd]
  simp only [PMF.sum_bind_mul, PMF.sum_map_mul]
  calc _ ≤ ∑ ps : Fin m → P, ((PMF.pi fun _ : Fin m => S.map Prod.fst) ps).toReal *
          ((∑ as : BitString m, (condProd S ps as).toReal *
            if IsTypicalAnswer S m γ Δ ps as then (0 : ℝ) else 1) +
            (2 : ℝ) ^ ((k.val : ℝ) - ((m : ℝ) * PMF.conditionalEntropy S - Δ))) :=
        Finset.sum_le_sum fun ps _ =>
          mul_le_mul_of_nonneg_left (low_k_per_ps_le S m kMax (γ := γ) (Δ := Δ) hγ0 B k ps)
            ENNReal.toReal_nonneg
    _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]

open Classical in
private theorem twoUniversal_collision_card_le {Seed Input Output : Type*}
    [Fintype Seed] [Fintype Output] {seed : PMF Seed}
    {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash)
    (T : Finset Input) (x : Input) :
    (∑ s, if ∃ y ∈ T, y ≠ x ∧ hash s y = hash s x then (seed s).toReal else 0) ≤
      (T.card : ℝ) / Fintype.card Output :=
  (hhash.collision_with_set_le T x).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) (Nat.cast_nonneg _))

open Classical in
private theorem high_k_typical_collision_le {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ) (k : Fin (kMax + 1)) (ps : Fin m → P) (as : BitString m) :
    let U := PMF.uniformOfFintype (Fin kMax → BitString m)
    let T : Finset (BitString m) := Finset.univ.filter (IsTypicalAnswer S m γ Δ ps)
    (∑ rows, if ∃ a' ∈ T, a' ≠ as ∧ prefixLinearHash k rows a' = prefixLinearHash k rows as
      then (U rows).toReal else 0) ≤
    (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) := by
  intro U T
  have h2u : IsTwoUniversal U (prefixLinearHash (kMax := kMax) k) :=
    BitString.LinearHash.isTwoUniversal_prefix (Nat.lt_succ_iff.mp k.isLt)
  have h2u_bd :
      (∑ rows, if ∃ a' ∈ T, a' ≠ as ∧ prefixLinearHash k rows a' = prefixLinearHash k rows as
        then (U rows).toReal else 0) ≤
      (T.card : ℝ) / Fintype.card (BitString k.val) := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun rows _ => ?_)
      (twoUniversal_collision_card_le h2u T as)
    by_cases hc : ∃ y ∈ T, y ≠ as ∧ prefixLinearHash k rows y = prefixLinearHash k rows as
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
  refine h2u_bd.trans ?_
  have hcardT : (T.card : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ) :=
    typical_card_le S m hγ0 ps
  have hcardOut : (Fintype.card (BitString k.val) : ℝ) = (2 : ℝ) ^ k.val := by
    rw [Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcardOut, Real.rpow_sub two_pos, Real.rpow_natCast]
  exact div_le_div_of_nonneg_right hcardT (by positivity)

open Classical in
private theorem high_k_per_ω_le {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) (ω : Fin m → P × Bool) :
    let U := PMF.uniformOfFintype (Fin kMax → BitString m)
    let ps := fun j => (ω j).1
    let as := fun j => (ω j).2
    (∑ rows, (U rows).toReal *
      ((B ⟨ps, k, rows, prefixLinearHash k rows as⟩).toOuterMeasure {a' | as ≠ a'}).toReal) ≤
    (if IsTypicalAnswer S m γ Δ ps as then (0 : ℝ) else 1) +
    (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) +
    (∑ rows, (U rows).toReal *
      ((B ⟨ps, k, rows, prefixLinearHash k rows as⟩).toOuterMeasure
        {a' | ¬ hashPuzzleVer S m kMax γ Δ
          ⟨ps, k, rows, prefixLinearHash k rows as⟩ a'}).toReal) := by
  intro U ps as
  let T : Finset (BitString m) := Finset.univ.filter (IsTypicalAnswer S m γ Δ ps)
  by_cases ht : IsTypicalAnswer S m γ Δ ps as
  · simp only [ht, ↓reduceIte, zero_add]
    have hrow : ∀ rows : Fin kMax → BitString m,
        (U rows).toReal *
          ((B ⟨ps, k, rows, prefixLinearHash k rows as⟩).toOuterMeasure {a' | as ≠ a'}).toReal ≤
        (if ∃ a' ∈ T, a' ≠ as ∧ prefixLinearHash k rows a' = prefixLinearHash k rows as
          then (U rows).toReal else 0) +
        (U rows).toReal *
          ((B ⟨ps, k, rows, prefixLinearHash k rows as⟩).toOuterMeasure
            {a' | ¬ hashPuzzleVer S m kMax γ Δ
              ⟨ps, k, rows, prefixLinearHash k rows as⟩ a'}).toReal := by
      intro rows
      by_cases hc : ∃ a' ∈ T, a' ≠ as ∧ prefixLinearHash k rows a' = prefixLinearHash k rows as
      · simp only [hc, ↓reduceIte]
        have h1 : (U rows).toReal *
            ((B ⟨ps, k, rows, prefixLinearHash k rows as⟩).toOuterMeasure {a' | as ≠ a'}).toReal ≤
            (U rows).toReal :=
          mul_le_of_le_one_right ENNReal.toReal_nonneg (PMF.toOuterMeasure_toReal_le_one _ _)
        exact le_add_of_le_of_nonneg h1 (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      · simp only [hc, ↓reduceIte, zero_add]
        refine mul_le_mul_of_nonneg_left (PMF.toOuterMeasure_toReal_mono _ fun a' ha' => ?_)
          ENNReal.toReal_nonneg
        intro hver
        exact hc ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hver.2⟩, Ne.symm ha', hver.1⟩
    calc _ ≤ (∑ rows, if ∃ a' ∈ T, a' ≠ as ∧ prefixLinearHash k rows a' = prefixLinearHash k rows as
              then (U rows).toReal else 0) +
            ∑ rows, (U rows).toReal *
              ((B ⟨ps, k, rows, prefixLinearHash k rows as⟩).toOuterMeasure
                {a' | ¬ hashPuzzleVer S m kMax γ Δ
                  ⟨ps, k, rows, prefixLinearHash k rows as⟩ a'}).toReal := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun rows _ => hrow rows
      _ ≤ _ := add_le_add (high_k_typical_collision_le S m kMax (Δ := Δ) hγ0 k ps as) le_rfl
  · simp only [ht, ↓reduceIte]
    have hle1 : (∑ rows, (U rows).toReal *
        ((B ⟨ps, k, rows, prefixLinearHash k rows as⟩).toOuterMeasure
          {a' | as ≠ a'}).toReal) ≤ 1 := by
      calc _ ≤ ∑ rows, (U rows).toReal * 1 := Finset.sum_le_sum fun rows _ =>
            mul_le_mul_of_nonneg_left (PMF.toOuterMeasure_toReal_le_one _ _) ENNReal.toReal_nonneg
        _ = 1 := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    have hnn1 : (0 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) := by
      positivity
    have hnn2 : 0 ≤ ∑ rows, (U rows).toReal *
        ((B ⟨ps, k, rows, prefixLinearHash k rows as⟩).toOuterMeasure
          {a' | ¬ hashPuzzleVer S m kMax γ Δ
            ⟨ps, k, rows, prefixLinearHash k rows as⟩ a'}).toReal :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    linarith

/-- **High-`k` isolation bound:** whenever `(p⃗, a⃗)` is typical, `h_k` isolates `a⃗` inside
`T_{p⃗}`, and `B` passes `hashPuzzleVer`, `B` must output `a⃗` exactly, yielding
`1 - δ_typ - 2^{m H̄ + Δ - k} - hashPuzzleFailAt B k ≤ exactMatchProb S m kMax B k`. -/
theorem exactMatchProb_ge_of_high_k {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) :
    1 - ((PMF.pi fun _ : Fin m => S).toOuterMeasure
        {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal -
      (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) -
      hashPuzzleFailAt S m kMax γ Δ B k ≤
        exactMatchProb S m kMax B k := by
  classical
  let U := PMF.uniformOfFintype (Fin kMax → BitString m)
  let P_m := PMF.pi fun _ : Fin m => S
  have hcomp :
      1 - exactMatchProb S m kMax B k =
        ∑ ω : Fin m → P × Bool, (P_m ω).toReal *
          ∑ rows, (U rows).toReal *
            ((B ⟨fun j => (ω j).1, k, rows,
                prefixLinearHash k rows (fun j => (ω j).2)⟩).toOuterMeasure
              {a' | (fun j => (ω j).2) ≠ a'}).toReal := by
    have hadd := PMF.toOuterMeasure_toReal_add_compl
      (P_m.bind fun ω => U.bind fun rows =>
        (B ⟨fun j => (ω j).1, k, rows, prefixLinearHash k rows (fun j => (ω j).2)⟩).map
          fun a' => (fun j => (ω j).2, a')) {p | p.1 = p.2}
    have hcmpl :
        ((P_m.bind fun ω => U.bind fun rows =>
          (B ⟨fun j => (ω j).1, k, rows, prefixLinearHash k rows (fun j => (ω j).2)⟩).map
            fun a' => (fun j => (ω j).2, a')).toOuterMeasure {p | p.1 = p.2}ᶜ).toReal =
        ∑ ω : Fin m → P × Bool, (P_m ω).toReal *
          ∑ rows, (U rows).toReal *
            ((B ⟨fun j => (ω j).1, k, rows,
                prefixLinearHash k rows (fun j => (ω j).2)⟩).toOuterMeasure
              {a' | (fun j => (ω j).2) ≠ a'}).toReal := by
      simp only [PMF.toOuterMeasure_bind_toReal, PMF.toOuterMeasure_map_apply]; rfl
    change 1 - ((P_m.bind fun ω => U.bind fun rows =>
      (B ⟨fun j => (ω j).1, k, rows, prefixLinearHash k rows (fun j => (ω j).2)⟩).map
        fun a' => (fun j => (ω j).2, a')).toOuterMeasure {p | p.1 = p.2}).toReal = _
    linarith
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → P × Bool))) fun ω _ =>
    mul_le_mul_of_nonneg_left (high_k_per_ω_le S m kMax (γ := γ) (Δ := Δ) hγ0 B k ω)
      (ENNReal.toReal_nonneg (a := P_m ω))
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul] at htot
  have htyp_sum :
      (∑ ω : Fin m → P × Bool, (P_m ω).toReal *
        if IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2) then (0 : ℝ) else 1) =
      (P_m.toOuterMeasure
        {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal := by
    rw [PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun ω _ => by simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
  have hfail_sum :
      (∑ ω : Fin m → P × Bool, (P_m ω).toReal *
        ∑ rows, (U rows).toReal *
          ((B ⟨fun j => (ω j).1, k, rows,
              prefixLinearHash k rows (fun j => (ω j).2)⟩).toOuterMeasure
            {a' | ¬ hashPuzzleVer S m kMax γ Δ
              ⟨fun j => (ω j).1, k, rows, prefixLinearHash k rows (fun j => (ω j).2)⟩ a'}).toReal) =
      hashPuzzleFailAt S m kMax γ Δ B k := by
    rw [hashPuzzleFailAt, PMF.toOuterMeasure_bind_toReal]
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1; rw [PMF.toOuterMeasure_bind_toReal]
    exact Finset.sum_congr rfl fun rows _ => by rw [PMF.toOuterMeasure_map_apply]; rfl
  rw [htyp_sum, hfail_sum, ← hcomp] at htot
  linarith

/-! ### Section 4: Conditioned KL, KL Superadditivity, Pinsker & Fixed-`k` Reduction -/

/-- **Product-reference KL superadditivity:** for any joint distribution `Q` on `BitString m`
supported inside a product distribution `PMF.pi P`, the sum of coordinate marginal KL divergences
is at most the joint KL divergence `D_KL(Q ‖ PMF.pi P)` (in nats). -/
theorem kl_sum_marginals_le_kl_pi {m : ℕ} {Q : PMF (BitString m)} {P : Fin m → PMF Bool}
    (hsupp : Q.support ⊆ (PMF.pi P).support) :
    (∑ j : Fin m, ∑ b : Bool,
        ((Q.map fun a => a j) b).toReal *
          Real.log (((Q.map fun a => a j) b).toReal / (P j b).toReal)) ≤
      ∑ a : BitString m, (Q a).toReal * Real.log ((Q a).toReal / (PMF.pi P a).toReal) := by
  let Qprod : PMF (BitString m) := PMF.pi fun j : Fin m => Q.map fun a => a j
  have hsuppQ : Q.support ⊆ Qprod.support := fun a ha =>
    (PMF.mem_support_pi_iff _ a).mpr fun j =>
      (PMF.mem_support_map_iff (fun x : BitString m => x j) Q (a j)).mpr ⟨a, ha, rfl⟩
  have hgibbs : 0 ≤ ∑ a : BitString m, (Q a).toReal * Real.log ((Q a).toReal / (Qprod a).toReal) :=
    PMF.sum_mul_log_div_nonneg hsuppQ
  have hsum_j :
      (∑ j : Fin m, ∑ b : Bool,
          ((Q.map fun a => a j) b).toReal *
            Real.log (((Q.map fun a => a j) b).toReal / (P j b).toReal)) =
        ∑ a : BitString m, (Q a).toReal *
          ∑ j : Fin m, Real.log (((Q.map fun x => x j) (a j)).toReal / (P j (a j)).toReal) := by
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      PMF.sum_map_mul Q (fun a => a j) fun b =>
        Real.log (((Q.map fun x => x j) b).toReal / (P j b).toReal)
  have hdecomp :
      (∑ a : BitString m, (Q a).toReal * Real.log ((Q a).toReal / (PMF.pi P a).toReal)) =
      (∑ a : BitString m, (Q a).toReal * Real.log ((Q a).toReal / (Qprod a).toReal)) +
      ∑ a : BitString m, (Q a).toReal *
        ∑ j : Fin m, Real.log (((Q.map fun x => x j) (a j)).toReal / (P j (a j)).toReal) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ Q.support
    · have hQa : (Q a).toReal ≠ 0 :=
        (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ha) (Q.apply_ne_top a)).ne'
      have hPa : ∀ j : Fin m, (P j (a j)).toReal ≠ 0 := fun j =>
        (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp
          ((PMF.mem_support_pi_iff P a).mp (hsupp ha) j)) ((P j).apply_ne_top _)).ne'
      have hQja : ∀ j : Fin m, ((Q.map fun x => x j) (a j)).toReal ≠ 0 := fun j =>
        (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp
          ((PMF.mem_support_pi_iff _ a).mp (hsuppQ ha) j)) (PMF.apply_ne_top _ _)).ne'
      have hPprod : (PMF.pi P a).toReal ≠ 0 := by
        rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hPa j
      have hQprod : (Qprod a).toReal ≠ 0 := by
        rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hQja j
      have hlog : Real.log ((Q a).toReal / (PMF.pi P a).toReal) =
          Real.log ((Q a).toReal / (Qprod a).toReal) +
          ∑ j : Fin m, Real.log (((Q.map fun x => x j) (a j)).toReal / (P j (a j)).toReal) := by
        rw [← Real.log_prod fun j _ => div_ne_zero (hQja j) (hPa j), Finset.prod_div_distrib,
          ← ENNReal.toReal_prod, ← ENNReal.toReal_prod, ← PMF.pi_apply, ← PMF.pi_apply,
          ← Real.log_mul (div_ne_zero hQa hQprod) (div_ne_zero hQprod hPprod)]
        congr 1; field_simp [hQprod, hPprod]
      rw [hlog, mul_add]
    · rw [(PMF.apply_eq_zero_iff Q a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul,
        add_zero]
  linarith

/-- Fixed-`k` black-box distributional inverter: plant challenge `pStar` at a uniform coordinate
`jStar ~ Fin m`, draw the remaining `m - 1` puzzles from `S.map Prod.fst`, draw uniform `rows`
and **uniform** `z ~ BitString k.val` (zero `Ver` calls), run `B`, and output coordinate `jStar`. -/
@[expose] noncomputable def fixedKInverter {P : Type*} [Fintype P] {m kMax : ℕ}
    (hm : 0 < m) (S : PMF (P × Bool)) (k : Fin (kMax + 1))
    (B : HashPuzzle P m kMax → PMF (BitString m)) (pStar : P) : PMF Bool :=
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
    (PMF.pi (Function.update (fun _ : Fin m => S.map Prod.fst) jStar (PMF.pure pStar))).bind
      fun ps =>
        (PMF.uniformOfFintype (Fin kMax → BitString m)).bind fun rows =>
          (PMF.uniformOfFintype (BitString k.val)).bind fun z =>
            (B ⟨ps, k, rows, z⟩).map fun a' => a' jStar

private theorem log_inv_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.log (1 - x)⁻¹ ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]; nlinarith
  linarith

private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private theorem filtered_marginal_mass_le {P : Type*} [Fintype P]
    {m kMax : ℕ} (S : PMF (P × Bool)) (γ Δ : ℝ)
    (k : Fin (kMax + 1)) (B : HashPuzzle P m kMax → PMF (BitString m))
    (ps : Fin m → P) (rows : Fin kMax → BitString m)
    (hacc_ex : ∃ za ∈ {za : BitString k.val × BitString m |
        prefixLinearHash k rows za.2 = za.1 ∧ IsTypicalAnswer S m γ Δ ps za.2},
      za ∈ ((PMF.uniformOfFintype (BitString k.val)).bind fun z =>
        (B ⟨ps, k, rows, z⟩).map (z, ·)).support) (a : BitString m) :
    let Uk := PMF.uniformOfFintype (BitString k.val)
    let J := Uk.bind fun z => (B ⟨ps, k, rows, z⟩).map (z, ·)
    let Eacc : Set (BitString k.val × BitString m) :=
      {za | prefixLinearHash k rows za.2 = za.1 ∧ IsTypicalAnswer S m γ Δ ps za.2}
    let epsU := (J.toOuterMeasure Eaccᶜ).toReal
    (((J.filter Eacc hacc_ex).map Prod.snd) a).toReal ≤
      (2 : ℝ) ^ (-(k.val : ℝ)) / (1 - epsU) := by
  intro Uk J Eacc epsU
  let Jtilde := J.filter Eacc hacc_ex
  have hacc_eq : (J.toOuterMeasure Eacc).toReal = 1 - epsU := by
    have := PMF.toOuterMeasure_toReal_add_compl J Eacc; linarith
  have h1sub : 0 ≤ 1 - epsU := by
    rw [← hacc_eq]; exact ENNReal.toReal_nonneg
  have hmap :
      ((Jtilde.map Prod.snd) a).toReal = (Jtilde (prefixLinearHash k rows a, a)).toReal := by
    have heq : (Jtilde.map Prod.snd) a = Jtilde (prefixLinearHash k rows a, a) := by
      rw [PMF.map_apply, tsum_eq_single (prefixLinearHash k rows a, a)]
      · simp only [↓reduceIte]
      · rintro ⟨z, a'⟩ hne
        by_cases ha' : a = a'
        · subst ha'
          have hnot : (z, a) ∉ Eacc := fun h => hne (Prod.ext h.1.symm rfl)
          have h0 : Jtilde (z, a) = 0 := by
            rw [PMF.filter_apply]; simp only [Set.indicator_of_notMem hnot, zero_mul]
          simp only [h0, ite_self]
        · simp only [ha', ↓reduceIte]
    exact congrArg ENNReal.toReal heq
  rw [hmap, PMF.filter_apply_toReal, hacc_eq]
  split_ifs with hmem
  · refine div_le_div_of_nonneg_right ?_ h1sub
    have hJ : (J (prefixLinearHash k rows a, a)).toReal =
        ((2 : ℝ) ^ k.val)⁻¹ * (B ⟨ps, k, rows, prefixLinearHash k rows a⟩ a).toReal := by
      rw [show J (prefixLinearHash k rows a, a) =
          Uk (prefixLinearHash k rows a) * B ⟨ps, k, rows, prefixLinearHash k rows a⟩ a from
        PMF.bind_map_prodMk_apply Uk _ _, ENNReal.toReal_mul]
      simp only [Uk, PMF.uniformOfFintype_apply, Cslib.BitString.card, ENNReal.toReal_inv,
        ENNReal.toReal_pow, ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    rw [hJ, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    exact mul_le_of_le_one_right (by positivity) (PMF.toReal_apply_le_one _ _)
  · exact div_nonneg (by positivity) h1sub

private theorem condKL_le_of_good_unifFail {P : Type*} [Fintype P]
    {m kMax : ℕ} (S : PMF (P × Bool)) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (k : Fin (kMax + 1)) (B : HashPuzzle P m kMax → PMF (BitString m))
    (ps : Fin m → P) (rows : Fin kMax → BitString m)
    (heps : ((PMF.uniformOfFintype (BitString k.val)).bind
      (fun z => (B ⟨ps, k, rows, z⟩).map (z, ·)) |>.toOuterMeasure
        {za | prefixLinearHash k rows za.2 = za.1 ∧ IsTypicalAnswer S m γ Δ ps za.2}ᶜ).toReal ≤
      1 / 2) :
    let Uk := PMF.uniformOfFintype (BitString k.val)
    let J := Uk.bind fun z => (B ⟨ps, k, rows, z⟩).map (z, ·)
    let Eacc : Set (BitString k.val × BitString m) :=
      {za | prefixLinearHash k rows za.2 = za.1 ∧ IsTypicalAnswer S m γ Δ ps za.2}
    let epsU := (J.toOuterMeasure Eaccᶜ).toReal
    ∃ Qtilde : PMF (BitString m),
      dist (Uk.bind fun z => B ⟨ps, k, rows, z⟩) Qtilde ≤ epsU ∧
      Qtilde.support ⊆ (condProd S ps).support ∧
      (∑ a : BitString m,
        (Qtilde a).toReal * Real.log ((Qtilde a).toReal / (condProd S ps a).toReal)) ≤
        max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 + 2 * epsU := by
  intro Uk J Eacc epsU
  have hacc_pos : 0 < (J.toOuterMeasure Eacc).toReal := by
    linarith [PMF.toOuterMeasure_toReal_add_compl J Eacc]
  have hacc_ex : ∃ za ∈ Eacc, za ∈ J.support :=
    (PMF.toOuterMeasure_toReal_pos_iff J Eacc).mp hacc_pos
  let Jtilde := J.filter Eacc hacc_ex
  let Qtilde := Jtilde.map Prod.snd
  have hQ_eq : J.map Prod.snd = Uk.bind fun z => B ⟨ps, k, rows, z⟩ := by
    simp only [J, PMF.map_bind, PMF.map_comp]
    exact congrArg (Uk.bind ·) (funext fun z => PMF.map_id _)
  have hsupp_T : ∀ a ∈ Qtilde.support, IsTypicalAnswer S m γ Δ ps a := by
    intro a ha
    obtain ⟨⟨z, a'⟩, hza, rfl⟩ := (PMF.mem_support_map_iff Prod.snd Jtilde a).mp ha
    by_contra hnot
    have hmem : (z, a') ∉ Eacc := fun h => hnot h.2
    apply (PMF.mem_support_iff Jtilde (z, a')).mp hza
    rw [PMF.filter_apply]
    simp only [Set.indicator_of_notMem hmem, zero_mul]
  have hdist_QQ : dist (Uk.bind fun z => B ⟨ps, k, rows, z⟩) Qtilde ≤ epsU := by
    rw [← hQ_eq]
    exact (PMF.dist_map_le J Jtilde Prod.snd).trans_eq (PMF.dist_filter J Eacc hacc_ex)
  refine ⟨Qtilde, hdist_QQ, fun a ha => typical_mem_support_condProd hγ0 (hsupp_T a ha), ?_⟩
  let Bkl := max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 + 2 * epsU
  have hpt : ∀ a : BitString m,
      (Qtilde a).toReal * Real.log ((Qtilde a).toReal / (condProd S ps a).toReal) ≤
        (Qtilde a).toReal * Bkl := by
    intro a
    by_cases ha : a ∈ Qtilde.support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hQa_pos : 0 < (Qtilde a).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ha) (Qtilde.apply_ne_top a)
      have hPa_lo := (typical_condProd_bounds hγ0 (hsupp_T a ha)).1
      have hPa_pos : 0 < (condProd S ps a).toReal := lt_of_lt_of_le (by positivity) hPa_lo
      have h1sub : 0 < 1 - epsU := by linarith
      have hratio : (Qtilde a).toReal / (condProd S ps a).toReal ≤
          (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * (1 - epsU)⁻¹ := by
        calc (Qtilde a).toReal / (condProd S ps a).toReal
            ≤ ((2 : ℝ) ^ (-(k.val : ℝ)) / (1 - epsU)) /
                (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ)) :=
              div_le_div₀ (by positivity) (filtered_marginal_mass_le S γ Δ k B ps rows hacc_ex a)
                (by positivity) hPa_lo
          _ = ((2 : ℝ) ^ (-(k.val : ℝ)) /
                (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ))) * (1 - epsU)⁻¹ := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              ring
          _ = (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * (1 - epsU)⁻¹ := by
              rw [← Real.rpow_sub two_pos]
              congr 2
              ring
      have hlog1 : Real.log ((Qtilde a).toReal / (condProd S ps a).toReal) ≤
          ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 +
            Real.log (1 - epsU)⁻¹ := by
        refine (Real.log_le_log (div_pos hQa_pos hPa_pos) hratio).trans_eq ?_
        rw [Real.log_mul (by positivity) (inv_ne_zero h1sub.ne'), Real.log_rpow two_pos]
      have hlog2 := log_inv_one_sub_le_two_mul ENNReal.toReal_nonneg heps
      dsimp only [Bkl]
      nlinarith [le_max_right (0 : ℝ) ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)),
        Real.log_nonneg one_le_two]
    · rw [(PMF.apply_eq_zero_iff Qtilde a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]
  calc _ ≤ ∑ a : BitString m, (Qtilde a).toReal * Bkl := Finset.sum_le_sum fun a _ => hpt a
    _ = _ := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

private theorem avg_coord_dist_le_sqrt_kl {m : ℕ} (hm : 0 < m)
    {Qtilde : PMF (BitString m)} {P : Fin m → PMF Bool}
    (hsupp : Qtilde.support ⊆ (PMF.pi P).support) {Bkl : ℝ}
    (hkl : (∑ a : BitString m,
      (Qtilde a).toReal * Real.log ((Qtilde a).toReal / (PMF.pi P a).toReal)) ≤ Bkl) :
    (m : ℝ)⁻¹ * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ≤
      Real.sqrt (Bkl / (2 * (m : ℝ))) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpinsk_sum :
      2 * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j) ^ 2) ≤ Bkl := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ =>
      PMF.two_mul_dist_sq_le_sum_mul_log_div fun b hb => ?_).trans
      ((kl_sum_marginals_le_kl_pi hsupp).trans hkl)
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    exact (PMF.mem_support_pi_iff _ a).mp (hsupp ha) j
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ^ 2 ≤
      (m : ℝ) * ∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j) ^ 2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin m))
      (r := fun j => dist (Qtilde.map fun a' => a' j) (P j))
      (f := fun _ => (1 : ℝ)) (g := fun j => dist (Qtilde.map fun a' => a' j) (P j) ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by ring_nf; exact le_rfl)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h
  rw [mul_pow, inv_pow, le_div_iff₀ (by positivity)]
  have hrew : ((m : ℝ) ^ 2)⁻¹ * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ^ 2 *
      (2 * (m : ℝ)) =
      2 * ((m : ℝ)⁻¹ * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ^ 2) := by
    field_simp [hmpos.ne']
  rw [hrew]
  have hdiv : (m : ℝ)⁻¹ * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ^ 2 ≤
      ∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j) ^ 2 := by
    rw [inv_mul_le_iff₀ hmpos]; exact hsq
  linarith

private theorem fixedK_pointwise_avg_tv_le {P : Type*} [Fintype P]
    {m kMax : ℕ} (hm : 0 < m) (S : PMF (P × Bool)) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (k : Fin (kMax + 1)) (B : HashPuzzle P m kMax → PMF (BitString m))
    (ps : Fin m → P) (rows : Fin kMax → BitString m) :
    let Uk := PMF.uniformOfFintype (BitString k.val)
    let Q := Uk.bind fun z => B ⟨ps, k, rows, z⟩
    let epsU := ((Uk.bind fun z => (B ⟨ps, k, rows, z⟩).map (z, ·)).toOuterMeasure
      {za | prefixLinearHash k rows za.2 = za.1 ∧ IsTypicalAnswer S m γ Δ ps za.2}ᶜ).toReal
    (m : ℝ)⁻¹ * (∑ j : Fin m, dist (PMF.conditionalSnd S (ps j)) (Q.map fun a' => a' j)) ≤
      2 * epsU + Real.sqrt (epsU / (m : ℝ)) +
        Real.sqrt (max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 /
          (2 * (m : ℝ))) := by
  intro Uk Q epsU
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases heps : epsU ≤ 1 / 2
  · obtain ⟨Qtilde, hdist_QQ, hsupp_P, hkl_bd⟩ := condKL_le_of_good_unifFail S hγ0 k B ps rows heps
    have hsqrt := avg_coord_dist_le_sqrt_kl hm hsupp_P hkl_bd
    have hsplit_sqrt :
        Real.sqrt ((max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 +
            2 * epsU) / (2 * (m : ℝ))) ≤
        Real.sqrt (max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 /
          (2 * (m : ℝ))) + Real.sqrt (epsU / (m : ℝ)) := by
      have heq : (max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 +
            2 * epsU) / (2 * (m : ℝ)) =
          max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 /
            (2 * (m : ℝ)) + epsU / (m : ℝ) := by field_simp [hmpos.ne']
      rw [heq]
      exact sqrt_add_le_sqrt_add_sqrt
        (div_nonneg (mul_nonneg (le_max_left _ _) (Real.log_nonneg one_le_two)) (by positivity))
        (div_nonneg ENNReal.toReal_nonneg hmpos.le)
    have htri :
        (m : ℝ)⁻¹ * ∑ j : Fin m, dist (PMF.conditionalSnd S (ps j)) (Q.map fun a' => a' j) ≤
          epsU + (m : ℝ)⁻¹ *
            ∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (PMF.conditionalSnd S (ps j)) := by
      have hcoord : ∀ j : Fin m,
          dist (PMF.conditionalSnd S (ps j)) (Q.map fun a' => a' j) ≤
            epsU + dist (Qtilde.map fun a' => a' j) (PMF.conditionalSnd S (ps j)) := fun j => by
        rw [dist_comm (Qtilde.map _)]
        have h1 := dist_triangle (PMF.conditionalSnd S (ps j)) (Qtilde.map fun a' => a' j)
          (Q.map fun a' => a' j)
        have h2 : dist (Qtilde.map fun a' => a' j) (Q.map fun a' => a' j) ≤ epsU := by
          rw [dist_comm]; exact (PMF.dist_map_le Q Qtilde _).trans hdist_QQ
        linarith
      calc (m : ℝ)⁻¹ * ∑ j : Fin m, dist (PMF.conditionalSnd S (ps j)) (Q.map fun a' => a' j)
          ≤ (m : ℝ)⁻¹ * ∑ j : Fin m,
              (epsU + dist (Qtilde.map fun a' => a' j) (PMF.conditionalSnd S (ps j))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcoord j)
              (inv_nonneg.mpr hmpos.le)
        _ = epsU + (m : ℝ)⁻¹ * ∑ j : Fin m,
              dist (Qtilde.map fun a' => a' j) (PMF.conditionalSnd S (ps j)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul]
    have heps_nn : 0 ≤ epsU := ENNReal.toReal_nonneg
    linarith
  · have hle1 :
        (m : ℝ)⁻¹ * ∑ j : Fin m, dist (PMF.conditionalSnd S (ps j)) (Q.map fun a' => a' j) ≤ 1 := by
      calc _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => PMF.dist_le_one _ _)
              (inv_nonneg.mpr hmpos.le)
        _ = 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, inv_mul_cancel₀ hmpos.ne']
    linarith [lt_of_not_ge heps, Real.sqrt_nonneg (epsU / (m : ℝ)),
      Real.sqrt_nonneg (max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 /
        (2 * (m : ℝ)))]

private theorem fixedKInverter_tvError_le_avg_coord {P : Type*} [Fintype P]
    {m kMax : ℕ} (hm : 0 < m) (S : PMF (P × Bool)) (k : Fin (kMax + 1))
    (B : HashPuzzle P m kMax → PMF (BitString m)) :
    distInverterTVError S (fixedKInverter hm S k B) ≤
      ∑ ps : Fin m → P, ((PMF.pi fun _ : Fin m => S.map Prod.fst) ps).toReal *
        ∑ rows : Fin kMax → BitString m,
          ((PMF.uniformOfFintype (Fin kMax → BitString m)) rows).toReal *
            ((m : ℝ)⁻¹ * ∑ j : Fin m,
              dist (PMF.conditionalSnd S (ps j))
                (((PMF.uniformOfFintype (BitString k.val)).bind fun z => B ⟨ps, k, rows, z⟩).map
                  fun a' => a' j)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [distInverterTVError_eq_sum_dist]
  let Pmarg := S.map Prod.fst
  let Urows := PMF.uniformOfFintype (Fin kMax → BitString m)
  let Uk := PMF.uniformOfFintype (BitString k.val)
  have hper_p : ∀ pStar : P,
      dist (PMF.conditionalSnd S pStar) (fixedKInverter hm S k B pStar) ≤
        (m : ℝ)⁻¹ * ∑ jStar : Fin m, ∑ ps : Fin m → P,
          (PMF.pi (Function.update (fun _ : Fin m => Pmarg) jStar (PMF.pure pStar)) ps).toReal *
            ∑ rows, (Urows rows).toReal *
              dist (PMF.conditionalSnd S pStar)
                ((Uk.bind fun z => B ⟨ps, k, rows, z⟩).map fun a' => a' jStar) := by
    intro pStar
    rw [dist_comm]
    refine (PMF.dist_bind_left_le (PMF.uniformOfFintype (Fin m)) _ _).trans ?_
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun jStar _ => ?_) (by positivity)
    refine (PMF.dist_bind_left_le _ _ _).trans
      (Finset.sum_le_sum fun ps _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    refine (PMF.dist_bind_left_le Urows _ _).trans
      (Finset.sum_le_sum fun rows _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    rw [dist_comm, PMF.map_bind]
  calc ∑ pStar : P, (Pmarg pStar).toReal *
          dist (PMF.conditionalSnd S pStar) (fixedKInverter hm S k B pStar)
      ≤ (m : ℝ)⁻¹ * ∑ jStar : Fin m, ∑ pStar : P, (Pmarg pStar).toReal * ∑ ps : Fin m → P,
          (PMF.pi (Function.update (fun _ : Fin m => Pmarg) jStar (PMF.pure pStar)) ps).toReal *
            ∑ rows, (Urows rows).toReal *
              dist (PMF.conditionalSnd S pStar)
                ((Uk.bind fun z => B ⟨ps, k, rows, z⟩).map fun a' => a' jStar) := by
        refine (Finset.sum_le_sum fun pStar _ =>
          mul_le_mul_of_nonneg_left (hper_p pStar) ENNReal.toReal_nonneg).trans_eq ?_
        simp_rw [← mul_assoc, mul_comm _ (m : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum]
        congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = (m : ℝ)⁻¹ * ∑ jStar : Fin m, ∑ ps : Fin m → P, (PMF.pi (fun _ : Fin m => Pmarg) ps).toReal *
          ∑ rows, (Urows rows).toReal *
            dist (PMF.conditionalSnd S (ps jStar))
              ((Uk.bind fun z => B ⟨ps, k, rows, z⟩).map fun a' => a' jStar) := by
        congr 1; refine Finset.sum_congr rfl fun jStar _ => ?_
        have hup := congrArg (fun law : PMF (P × (Fin m → P)) =>
          ∑ pair : P × (Fin m → P), (law pair).toReal * ∑ rows, (Urows rows).toReal *
            dist (PMF.conditionalSnd S pair.1)
              ((Uk.bind fun z => B ⟨pair.2, k, rows, z⟩).map fun a' => a' jStar))
          (PMF.pi_bind_update_pair (fun _ : Fin m => Pmarg) jStar)
        simpa only [PMF.sum_bind_mul, PMF.sum_map_mul] using hup
    _ = _ := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ps _ => ?_
        simp_rw [← mul_assoc, mul_comm (m : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum]
        congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun rows _ => ?_
        exact Finset.sum_congr rfl fun j _ => by ring

private theorem sum_mul_sqrt_le_sqrt_sum {ι : Type*} [Fintype ι] (p : PMF ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    (∑ i, (p i).toReal * Real.sqrt (f i)) ≤ Real.sqrt (∑ i, (p i).toReal * f i) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => (p i).toReal * Real.sqrt (f i))
    (f := fun i => (p i).toReal) (g := fun i => (p i).toReal * f i)
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun i _ => mul_nonneg ENNReal.toReal_nonneg (hf i))
    (fun i _ => le_of_eq (by rw [mul_pow, Real.sq_sqrt (hf i)]; ring))
  simpa only [PMF.sum_toReal, one_mul] using h

/-- Leftover Hash Lemma bound on the distance between real hashed puzzles `(p⃗, rows, h_k(a⃗))` and
uniform-digest puzzles `(p⃗, rows, z)` (yielding `0` unconditionally at `k = 0`). -/
theorem hashReal_dist_hashUnif_le {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ) (k : Fin (kMax + 1)) :
    let Urows := PMF.uniformOfFintype (Fin kMax → BitString m)
    let Dreal := (PMF.pi fun _ : Fin m => S).bind fun ω =>
      Urows.map fun rows => (fun j => (ω j).1, rows, prefixLinearHash k rows (fun j => (ω j).2))
    let Dunif := (PMF.pi fun _ : Fin m => S.map Prod.fst).bind fun ps =>
      (Urows.bind fun rows => (PMF.uniformOfFintype (BitString k.val)).map (rows, ·)).map (ps, ·)
    dist Dreal Dunif ≤
      if k.val = 0 then 0 else
        2 * ((PMF.pi fun _ : Fin m => S).toOuterMeasure
            {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal +
          Real.sqrt ((2 : ℝ) ^ k.val *
            (2 * (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)))) / 2 := by
  intro Urows Dreal Dunif
  let joint := (PMF.pi fun _ : Fin m => S).map fun ω => (fun j => (ω j).1, fun j => (ω j).2)
  have hDreal : Dreal =
      joint.bind fun p => Urows.map fun rows => (p.1, rows, prefixLinearHash k rows p.2) := by
    simp only [Dreal, joint, PMF.bind_map, Function.comp_def]
  have hmarg : joint.map Prod.fst = PMF.pi fun _ : Fin m => S.map Prod.fst := by
    dsimp only [joint]; rw [PMF.pi_joint_eq_bind_conditionalSnd, PMF.map_fst_bind_pair]
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceIte]
    have : Subsingleton (BitString k.val) :=
      ⟨fun x y => funext fun i => absurd (show i.val < 0 by omega) (Nat.not_lt_zero _)⟩
    have hEq : Dreal = Dunif := by
      rw [hDreal, ← PMF.bind_conditionalSnd joint, hmarg]
      simp only [Dunif, pmf_norm]
      congr 1; funext ps
      have hs := seededHash_eq_uniform_of_subsingleton Urows (PMF.conditionalSnd joint ps)
        (prefixLinearHash k)
      rw [seededHash_eq_bind] at hs
      simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using congrArg (PMF.map (ps, ·)) hs
    rw [hEq, dist_self]
  · simp only [hk0, ↓reduceIte]
    let mass : ℝ := (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ))
    have h2u : IsTwoUniversal Urows (prefixLinearHash (kMax := kMax) k) :=
      BitString.LinearHash.isTwoUniversal_prefix (Nat.lt_succ_iff.mp k.isLt)
    have hlhl := h2u.leftover_hash_joint_of_heavy_probability joint (show 0 ≤ mass by positivity)
    have hcard : (Fintype.card (BitString k.val) : ℝ) = (2 : ℝ) ^ k.val := by
      rw [Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    rw [hmarg, hcard] at hlhl
    rw [hDreal]
    refine hlhl.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
    dsimp only [joint]
    rw [PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      ((PMF.pi fun _ : Fin m => S).toOuterMeasure_mono fun ω ⟨hheavy, hω⟩ htyp => ?_)
    have hobs : (fun j => (ω j).1) ∈ (PMF.pi fun _ : Fin m => S.map Prod.fst).support := by
      rw [PMF.pi_map]
      exact (PMF.mem_support_map_iff (fun o : Fin m → P × Bool => fun j => (o j).1) _ _).mpr
        ⟨ω, hω, rfl⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      PMF.conditionalSnd_pi_joint (fun _ : Fin m => S) _ hobs] at hheavy
    exact not_lt_of_ge (typical_condProd_bounds hγ0 htyp).2 hheavy

private theorem avg_unifFail_le_realFail_add_lhl {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (k : Fin (kMax + 1)) (B : HashPuzzle P m kMax → PMF (BitString m)) :
    let Pmarg := PMF.pi fun _ : Fin m => S.map Prod.fst
    let Urows := PMF.uniformOfFintype (Fin kMax → BitString m)
    let Uk := PMF.uniformOfFintype (BitString k.val)
    let pairLaw := Pmarg.bind fun ps => Urows.map (ps, ·)
    let δtyp := ((PMF.pi fun _ : Fin m => S).toOuterMeasure
      {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal
    let δlhl := if k.val = 0 then (0 : ℝ) else
      2 * δtyp + Real.sqrt ((2 : ℝ) ^ k.val *
        (2 * (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)))) / 2
    (∑ pr, (pairLaw pr).toReal *
      ((Uk.bind fun z => (B ⟨pr.1, k, pr.2, z⟩).map (z, ·)).toOuterMeasure
        {za | prefixLinearHash k pr.2 za.2 = za.1 ∧ IsTypicalAnswer S m γ Δ pr.1 za.2}ᶜ).toReal) ≤
      hashPuzzleFailAt S m kMax γ Δ B k + δlhl := by
  intro Pmarg Urows Uk pairLaw δtyp δlhl
  let Dreal := (PMF.pi fun _ : Fin m => S).bind fun ω =>
    Urows.map fun rows => (fun j => (ω j).1, rows, prefixLinearHash k rows (fun j => (ω j).2))
  let Dunif := Pmarg.bind fun ps => (Urows.bind fun rows => Uk.map (rows, ·)).map (ps, ·)
  let score : (Fin m → P) × (Fin kMax → BitString m) × BitString k.val → ℝ := fun t =>
    ((B ⟨t.1, k, t.2.1, t.2.2⟩).toOuterMeasure
      {a' | ¬ hashPuzzleVer S m kMax γ Δ ⟨t.1, k, t.2.1, t.2.2⟩ a'}).toReal
  have hscore_bd : ∀ t, |score t - 1 / 2| ≤ 1 / 2 := fun t => by
    have h0 : 0 ≤ score t := ENNReal.toReal_nonneg
    have h1 : score t ≤ 1 := PMF.toOuterMeasure_toReal_le_one _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff := PMF.abs_sum_mul_sub_le Dunif Dreal (fun t => score t - 1 / 2) hscore_bd
  have hshift : ∀ r : PMF _,
      (∑ t, (r t).toReal * (score t - 1 / 2)) = (∑ t, (r t).toReal * score t) - 1 / 2 := fun r => by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
  rw [hshift Dunif, hshift Dreal, dist_comm] at hdiff
  have hunif_eq : (∑ t, (Dunif t).toReal * score t) =
      ∑ pr, (pairLaw pr).toReal *
        ((Uk.bind fun z => (B ⟨pr.1, k, pr.2, z⟩).map (z, ·)).toOuterMeasure
          {za | prefixLinearHash k pr.2 za.2 = za.1 ∧
            IsTypicalAnswer S m γ Δ pr.1 za.2}ᶜ).toReal := by
    simp only [Dunif, pairLaw, PMF.sum_bind_mul, PMF.sum_map_mul]
    refine Finset.sum_congr rfl fun ps _ => congrArg _ (Finset.sum_congr rfl fun rows _ => ?_)
    simp only [PMF.toOuterMeasure_bind_toReal, PMF.toOuterMeasure_map_apply]; rfl
  have hreal_eq : (∑ t, (Dreal t).toReal * score t) = hashPuzzleFailAt S m kMax γ Δ B k := by
    simp only [Dreal, hashPuzzleFailAt, PMF.sum_bind_mul, PMF.sum_map_mul,
      PMF.toOuterMeasure_bind_toReal, PMF.toOuterMeasure_map_apply]; rfl
  have hlhl := hashReal_dist_hashUnif_le S m kMax (γ := γ) (Δ := Δ) hγ0 k
  linarith [(abs_le.mp hdiff).2]

/-- **Fixed-`k` distributional-to-weak OWPuzz reduction (`distOWPuzz_to_weakOWPuzz_fixedK`):**
for any `m ≥ 1`, `0 < γ`, hash length `k ≤ kMax`, and breaker `B`, the fixed-`k` black-box inverter
`fixedKInverter hm S k B` (which feeds uniform `z ~ U_k` and makes `0` calls to `Ver`) achieves
expected conditional TV error at most
`2 * ε̄_tot + √(ε̄_tot / m) + √(max 0 (m H̄ + Δ - k) * log 2 / (2 m))`,
where `ε̄_tot = hashPuzzleFailAt B k + δ_lhl(k)`. -/
theorem distOWPuzz_to_weakOWPuzz_fixedK {P : Type*} [Fintype P] {m kMax : ℕ}
    (hm : 0 < m) (S : PMF (P × Bool)) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (k : Fin (kMax + 1)) (B : HashPuzzle P m kMax → PMF (BitString m)) :
    let δtyp := ((PMF.pi fun _ : Fin m => S).toOuterMeasure
      {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal
    let δlhl := if k.val = 0 then (0 : ℝ) else
      2 * δtyp + Real.sqrt ((2 : ℝ) ^ k.val *
        (2 * (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)))) / 2
    let εtot := hashPuzzleFailAt S m kMax γ Δ B k + δlhl
    distInverterTVError S (fixedKInverter hm S k B) ≤
      2 * εtot + Real.sqrt (εtot / (m : ℝ)) +
        Real.sqrt (max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 /
          (2 * (m : ℝ))) := by
  intro δtyp δlhl εtot
  let Pmarg := PMF.pi fun _ : Fin m => S.map Prod.fst
  let Urows := PMF.uniformOfFintype (Fin kMax → BitString m)
  let Uk := PMF.uniformOfFintype (BitString k.val)
  let pairLaw := Pmarg.bind fun ps => Urows.map (ps, ·)
  let epsU : (Fin m → P) × (Fin kMax → BitString m) → ℝ := fun pr =>
    ((Uk.bind fun z => (B ⟨pr.1, k, pr.2, z⟩).map (z, ·)).toOuterMeasure
      {za | prefixLinearHash k pr.2 za.2 = za.1 ∧ IsTypicalAnswer S m γ Δ pr.1 za.2}ᶜ).toReal
  have havg_epsU : (∑ pr, (pairLaw pr).toReal * epsU pr) ≤ εtot :=
    avg_unifFail_le_realFail_add_lhl S m kMax hγ0 k B
  have hpair_sum :
      distInverterTVError S (fixedKInverter hm S k B) ≤
      ∑ pr, (pairLaw pr).toReal *
        (2 * epsU pr + Real.sqrt (epsU pr / (m : ℝ)) +
          Real.sqrt (max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 /
            (2 * (m : ℝ)))) := by
    refine (fixedKInverter_tvError_le_avg_coord hm S k B).trans ?_
    simp only [pairLaw, PMF.sum_bind_mul, PMF.sum_map_mul]
    exact Finset.sum_le_sum fun ps _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun rows _ => mul_le_mul_of_nonneg_left
        (fixedK_pointwise_avg_tv_le hm S hγ0 k B ps rows) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  refine hpair_sum.trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
  have hterm1 : (∑ pr, (pairLaw pr).toReal * (2 * epsU pr)) ≤ 2 * εtot := by
    rw [show (∑ pr, (pairLaw pr).toReal * (2 * epsU pr)) =
        2 * ∑ pr, (pairLaw pr).toReal * epsU pr by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    linarith
  have hterm2 : (∑ pr, (pairLaw pr).toReal * Real.sqrt (epsU pr / (m : ℝ))) ≤
      Real.sqrt (εtot / (m : ℝ)) := by
    refine (sum_mul_sqrt_le_sqrt_sum pairLaw (fun pr => epsU pr / (m : ℝ))
      (fun _ => div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg m))).trans (Real.sqrt_le_sqrt ?_)
    rw [show (∑ pr, (pairLaw pr).toReal * (epsU pr / (m : ℝ))) =
        (∑ pr, (pairLaw pr).toReal * epsU pr) / (m : ℝ) by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact div_le_div_of_nonneg_right havg_epsU (Nat.cast_nonneg m)
  linarith

/-! ### Section 5: Uniform Self-Estimation of `k̂` (0 Advice, 0 `Ver` Calls) -/

/-- One honest exact-match estimation trial at hash length `k`: draw `m` i.i.d. `(p⃗, a⃗) ~ S^m`,
draw uniform `rows`, run `B`, and record `(a⃗, a⃗')` (0 calls to `Ver`). -/
@[expose] noncomputable def exactMatchTrialPMF {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax : ℕ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) :
    PMF (BitString m × BitString m) :=
  (PMF.pi fun _ : Fin m => S).bind fun ω =>
    (PMF.uniformOfFintype (Fin kMax → BitString m)).bind fun rows =>
      let ps := fun j => (ω j).1
      let as := fun j => (ω j).2
      (B ⟨ps, k, rows, prefixLinearHash k rows as⟩).map fun a' => (as, a')

/-- Full estimation transcript of `t` independent exact-match trials at every `k : Fin (kMax + 1)`
(making `(kMax + 1) * t` black-box calls to `B`, `m * (kMax + 1) * t` draws from `S`, and `0`
calls to `Ver`). -/
@[expose] noncomputable def exactMatchTranscriptPMF {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax t : ℕ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) :
    PMF (Fin (kMax + 1) → Fin t → BitString m × BitString m) :=
  PMF.pi fun k : Fin (kMax + 1) => PMF.pi fun _ : Fin t => exactMatchTrialPMF S m kMax B k

/-- Empirical threshold `k̂_thresh`: smallest `k : Fin (kMax + 1)` whose exact-match count reaches
at least `t / 2` (i.e. `t ≤ 2 * matchCount`), defaulting to `Fin.last kMax` if none qualifies. -/
@[expose] def estThreshold {m kMax t : ℕ}
    (tr : Fin (kMax + 1) → Fin t → BitString m × BitString m) : Fin (kMax + 1) :=
  let S := Finset.univ.filter fun k : Fin (kMax + 1) =>
    t ≤ 2 * #{r : Fin t | (tr k r).1 = (tr k r).2}
  if h : S.Nonempty then S.min' h else Fin.last kMax

/-- Backed-off hash length `k̂ := k̂_thresh - b` (truncated subtraction in `ℕ`). -/
@[expose] def estHashLen {m kMax t : ℕ} (b : ℕ)
    (tr : Fin (kMax + 1) → Fin t → BitString m × BitString m) : Fin (kMax + 1) :=
  ⟨(estThreshold tr).val - b, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (estThreshold tr).isLt⟩

/-- **100% Uniform, Zero-Advice, Zero-`Ver`-Call Distributional Inverter:**
run `(kMax + 1) * t` honest exact-match trials to locate the entropy transition `k̂_thresh`, back
off by `b` bits to `k̂`, and invoke `fixedKInverter hm S k̂ B pStar` (`(kMax + 1) * t + 1` total
calls to `B`). -/
@[expose] noncomputable def uniformSelfEstInverter {P : Type*} [Fintype P] {m kMax : ℕ}
    (hm : 0 < m) (S : PMF (P × Bool)) (t b : ℕ)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (pStar : P) : PMF Bool :=
  (exactMatchTranscriptPMF S m kMax t B).bind fun tr =>
    fixedKInverter hm S (estHashLen b tr) B pStar

private theorem transcript_hoeffding_coord {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax t : ℕ) (ht : 0 < t)
    (B : HashPuzzle P m kMax → PMF (BitString m)) (k : Fin (kMax + 1)) :
    ((exactMatchTranscriptPMF S m kMax t B).toOuterMeasure
      {tr | (1 / 8 : ℝ) ≤ |(#{r : Fin t | (tr k r).1 = (tr k r).2} : ℝ) / (t : ℝ) -
        exactMatchProb S m kMax B k|}).toReal ≤ 2 * Real.exp (-(t : ℝ) / 32) := by
  let trial := exactMatchTrialPMF S m kMax B k
  have hmap := PMF.pi_map_eval (fun k' : Fin (kMax + 1) => PMF.pi fun _ : Fin t =>
    exactMatchTrialPMF S m kMax B k') k
  have hmarg :
      (exactMatchTranscriptPMF S m kMax t B).toOuterMeasure
        {tr | (1 / 8 : ℝ) ≤ |(#{r : Fin t | (tr k r).1 = (tr k r).2} : ℝ) / (t : ℝ) -
          exactMatchProb S m kMax B k|} =
      (PMF.pi fun _ : Fin t => trial).toOuterMeasure
        {v | (Fintype.card (Fin t) : ℝ) * (1 / 8 : ℝ) ≤
          |(∑ r : Fin t, if (v r).1 = (v r).2 then (1 : ℝ) else 0) -
            ∑ _r : Fin t, ∑ p : BitString m × BitString m,
              (trial p).toReal * (if p.1 = p.2 then (1 : ℝ) else 0)|} := by
    rw [exactMatchTranscriptPMF, ← hmap, PMF.toOuterMeasure_map_apply]
    congr 1; ext tr
    have hmean :
        (∑ p : BitString m × BitString m, (trial p).toReal * (if p.1 = p.2 then (1 : ℝ) else 0)) =
          exactMatchProb S m kMax B k := by
      change _ = (trial.toOuterMeasure {p | p.1 = p.2}).toReal
      rw [PMF.toOuterMeasure_apply_toReal]
      exact Finset.sum_congr rfl fun p _ => by
        simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmean, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (#{r : Fin t | (tr k r).1 = (tr k r).2} : ℝ) -
          (t : ℝ) * exactMatchProb S m kMax B k =
        (t : ℝ) * ((#{r : Fin t | (tr k r).1 = (tr k r).2} : ℝ) / (t : ℝ) -
          exactMatchProb S m kMax B k) := by field_simp [htpos.ne']
    rw [hmul, abs_mul, abs_of_pos htpos, mul_le_mul_iff_right₀ htpos]
  rw [hmarg]
  have hhoeff := PMF.pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin t => trial)
    (fun _ p => if p.1 = p.2 then (1 : ℝ) else 0)
    (fun _ p _ => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 8)
  refine hhoeff.trans_eq ?_
  simp only [Fintype.card_fin]; congr 2; ring

private theorem transcript_hoeffding_union {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax t : ℕ) (ht : 0 < t)
    (B : HashPuzzle P m kMax → PMF (BitString m)) :
    ((exactMatchTranscriptPMF S m kMax t B).toOuterMeasure
      {tr | ∃ k : Fin (kMax + 1),
        (1 / 8 : ℝ) ≤ |(#{r : Fin t | (tr k r).1 = (tr k r).2} : ℝ) / (t : ℝ) -
          exactMatchProb S m kMax B k|}).toReal ≤
      2 * (kMax + 1 : ℝ) * Real.exp (-(t : ℝ) / 32) := by
  have hset :
      {tr : Fin (kMax + 1) → Fin t → BitString m × BitString m |
          ∃ k : Fin (kMax + 1),
            (1 / 8 : ℝ) ≤ |(#{r : Fin t | (tr k r).1 = (tr k r).2} : ℝ) / (t : ℝ) -
              exactMatchProb S m kMax B k|} =
        ⋃ k ∈ (Finset.univ : Finset (Fin (kMax + 1))),
          {tr | (1 / 8 : ℝ) ≤ |(#{r : Fin t | (tr k r).1 = (tr k r).2} : ℝ) / (t : ℝ) -
            exactMatchProb S m kMax B k|} := by
    ext tr; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  rw [hset]
  calc ((exactMatchTranscriptPMF S m kMax t B).toOuterMeasure _).toReal
      ≤ ∑ k : Fin (kMax + 1), _ :=
        PMF.toOuterMeasure_toReal_biUnion_finset_le _ Finset.univ _
    _ ≤ ∑ _k : Fin (kMax + 1), (2 * Real.exp (-(t : ℝ) / 32)) :=
        Finset.sum_le_sum fun k _ => transcript_hoeffding_coord S m kMax t ht B k
    _ = 2 * (kMax + 1 : ℝ) * Real.exp (-(t : ℝ) / 32) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]; ring

private theorem estThreshold_bracket_of_hoeffding {P : Type*} [Fintype P]
    {S : PMF (P × Bool)} {m kMax t : ℕ} {γ Δ : ℝ}
    (ht : 0 < t) (hγ0 : 0 < γ) (hΔ0 : 0 ≤ Δ)
    (B : HashPuzzle P m kMax → PMF (BitString m))
    (hδtyp : ((PMF.pi fun _ : Fin m => S).toOuterMeasure
      {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal ≤ 1 / 8)
    (hε : (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B ≤ 1 / 8)
    (hkMax : (m : ℝ) + Δ + 4 ≤ (kMax : ℝ))
    {tr : Fin (kMax + 1) → Fin t → BitString m × BitString m}
    (hgood : ∀ k : Fin (kMax + 1),
      |(#{r : Fin t | (tr k r).1 = (tr k r).2} : ℝ) / (t : ℝ) -
        exactMatchProb S m kMax B k| < 1 / 8) :
    (m : ℝ) * PMF.conditionalEntropy S - Δ - 3 < ((estThreshold tr).val : ℝ) ∧
      ((estThreshold tr).val : ℝ) < (m : ℝ) * PMF.conditionalEntropy S + Δ + 4 := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hH0 : 0 ≤ PMF.conditionalEntropy S := PMF.conditionalEntropy_nonneg S
  have hTarget_nn : 0 ≤ (m : ℝ) * PMF.conditionalEntropy S + Δ + 3 := by positivity
  let kHiNat : ℕ := ⌈(m : ℝ) * PMF.conditionalEntropy S + Δ + 3⌉₊
  have hceil_lt : (kHiNat : ℝ) < (m : ℝ) * PMF.conditionalEntropy S + Δ + 4 := by
    linarith [Nat.ceil_lt_add_one hTarget_nn]
  have hkHi_lt : kHiNat < kMax + 1 := by
    have hmH : (m : ℝ) * PMF.conditionalEntropy S ≤ (m : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg m) (PMF.conditionalEntropy_bool_le_one S)
    exact_mod_cast (by linarith : (kHiNat : ℝ) < (kMax + 1 : ℝ))
  let kHi : Fin (kMax + 1) := ⟨kHiNat, hkHi_lt⟩
  have hkHi_pass : t ≤ 2 * #{r : Fin t | (tr kHi r).1 = (tr kHi r).2} := by
    have h2pow : (2 : ℝ) ^ ((m : ℝ) * PMF.conditionalEntropy S + Δ - (kHi.val : ℝ)) ≤ 1 / 8 := by
      have hexp : (m : ℝ) * PMF.conditionalEntropy S + Δ - (kHi.val : ℝ) ≤ -((3 : ℕ) : ℝ) := by
        cast_linarith [Nat.le_ceil ((m : ℝ) * PMF.conditionalEntropy S + Δ + 3)]
      refine (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq ?_
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
      norm_num
    have hfail := (hashPuzzleFailAt_le_mul_puzzleFailProb S m kMax γ Δ B kHi).trans hε
    have hmatch := exactMatchProb_ge_of_high_k S m kMax (γ := γ) (Δ := Δ) hγ0 B kHi
    have hobs := (abs_lt.mp (hgood kHi)).1
    have hfrac : (1 / 2 : ℝ) ≤ (#{r : Fin t | (tr kHi r).1 = (tr kHi r).2} : ℝ) / (t : ℝ) := by
      linarith
    have hmul : (t : ℝ) ≤ 2 * (#{r : Fin t | (tr kHi r).1 = (tr kHi r).2} : ℝ) := by
      linarith [(le_div_iff₀ htpos).mp hfrac]
    exact_mod_cast hmul
  let passSet := Finset.univ.filter fun k : Fin (kMax + 1) =>
    t ≤ 2 * #{r : Fin t | (tr k r).1 = (tr k r).2}
  have hne : passSet.Nonempty := ⟨kHi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkHi_pass⟩⟩
  have hth_eq : estThreshold tr = passSet.min' hne := by
    rw [estThreshold]
    exact dite_eq_left hne
  have hth_le : (estThreshold tr).val ≤ kHi.val := by
    rw [hth_eq]
    exact Finset.min'_le passSet kHi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkHi_pass⟩)
  have hth_pass :
      t ≤ 2 * #{r : Fin t | (tr (estThreshold tr) r).1 = (tr (estThreshold tr) r).2} := by
    rw [hth_eq]
    exact (Finset.mem_filter.mp (Finset.min'_mem passSet hne)).2
  refine ⟨?_, lt_of_le_of_lt (by exact_mod_cast hth_le) hceil_lt⟩
  by_contra hle
  have hle' : ((estThreshold tr).val : ℝ) ≤ (m : ℝ) * PMF.conditionalEntropy S - Δ - 3 :=
    le_of_not_gt hle
  have h2pow : (2 : ℝ) ^ (((estThreshold tr).val : ℝ) - ((m : ℝ) * PMF.conditionalEntropy S - Δ)) ≤
      1 / 8 := by
    have hexp : ((estThreshold tr).val : ℝ) - ((m : ℝ) * PMF.conditionalEntropy S - Δ) ≤
        -((3 : ℕ) : ℝ) := by
      cast_linarith
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq ?_
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    norm_num
  have hmatch := exactMatchProb_le_of_low_k S m kMax (γ := γ) (Δ := Δ) hγ0 B (estThreshold tr)
  have hobs := (abs_lt.mp (hgood (estThreshold tr))).2
  have hpassR : (1 / 2 : ℝ) ≤
      (#{r : Fin t | (tr (estThreshold tr) r).1 = (tr (estThreshold tr) r).2} : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ htpos]
    cast_linarith [hth_pass]
  linarith

private theorem estHashLen_good_of_bracket {P : Type*} [Finite P]
    {S : PMF (P × Bool)} {m kMax t b : ℕ} {Δ η : ℝ} (hη0 : 0 < η)
    (hb : 2 * Δ + 2 * Real.logb 2 η⁻¹ + 4 ≤ (b : ℝ))
    {tr : Fin (kMax + 1) → Fin t → BitString m × BitString m}
    (hlo : (m : ℝ) * PMF.conditionalEntropy S - Δ - 3 < ((estThreshold tr).val : ℝ))
    (hhi : ((estThreshold tr).val : ℝ) < (m : ℝ) * PMF.conditionalEntropy S + Δ + 4) :
    let kHat := estHashLen b tr
    ((m : ℝ) * PMF.conditionalEntropy S + Δ - (kHat.val : ℝ) ≤ 2 * Δ + (b : ℝ) + 3) ∧
      ((kHat.val = 0) ∨
        Real.sqrt ((2 : ℝ) ^ kHat.val *
          (2 * (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)))) / 2 ≤ η) := by
  intro kHat
  have hkHat_ge : ((estThreshold tr).val : ℝ) - (b : ℝ) ≤ (kHat.val : ℝ) := by
    change ((estThreshold tr).val : ℝ) - (b : ℝ) ≤ (((estThreshold tr).val - b : ℕ) : ℝ)
    by_cases hsub : b ≤ (estThreshold tr).val
    · rw [Nat.cast_sub hsub]
    · have hz : (estThreshold tr).val - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hsub)
      rw [hz, Nat.cast_zero]
      cast_linarith [le_of_not_ge hsub]
  refine ⟨by linarith, ?_⟩
  by_cases hz : kHat.val = 0
  · exact Or.inl hz
  · right
    have hb_lt : b < (estThreshold tr).val := by
      change (estThreshold tr).val - b ≠ 0 at hz; omega
    have hkHat_eq : (kHat.val : ℝ) = ((estThreshold tr).val : ℝ) - (b : ℝ) := by
      change (((estThreshold tr).val - b : ℕ) : ℝ) = _; exact Nat.cast_sub hb_lt.le
    have hexp : (kHat.val : ℝ) + 1 - ((m : ℝ) * PMF.conditionalEntropy S - Δ) ≤
        1 - 2 * Real.logb 2 η⁻¹ := by linarith
    have hprod : (2 : ℝ) ^ kHat.val * (2 * (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ))) ≤
        2 * η ^ 2 := by
      have hrew : (2 : ℝ) ^ kHat.val * (2 * (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ))) =
          (2 : ℝ) ^ ((kHat.val : ℝ) + 1 - ((m : ℝ) * PMF.conditionalEntropy S - Δ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) kHat.val, show (2 : ℝ) * (2 : ℝ) ^
            (-((m : ℝ) * PMF.conditionalEntropy S - Δ)) =
            (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)) by
              rw [Real.rpow_one],
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; ring
      rw [hrew]
      refine (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq ?_
      rw [Real.rpow_sub two_pos, Real.rpow_one, mul_comm (2 : ℝ), Real.rpow_mul zero_le_two,
        Real.rpow_logb two_pos (by norm_num) (inv_pos.mpr hη0), Real.rpow_two, inv_pow,
        div_inv_eq_mul]
    have hsqrt_le : Real.sqrt (2 * η ^ 2) ≤ 2 * η :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg η]⟩
    linarith [(Real.sqrt_le_sqrt hprod).trans hsqrt_le]

private theorem uniformSelfEstInverter_convex_tv {P : Type*} [Fintype P] {m kMax t b : ℕ}
    (hm : 0 < m) (S : PMF (P × Bool)) (B : HashPuzzle P m kMax → PMF (BitString m)) :
    distInverterTVError S (uniformSelfEstInverter hm S t b B) ≤
      ∑ tr, (exactMatchTranscriptPMF S m kMax t B tr).toReal *
        distInverterTVError S (fixedKInverter hm S (estHashLen b tr) B) := by
  let Tlaw := exactMatchTranscriptPMF S m kMax t B
  rw [distInverterTVError_eq_sum_dist]
  have hper : ∀ p : P,
      dist (PMF.conditionalSnd S p) (uniformSelfEstInverter hm S t b B p) ≤
        ∑ tr, (Tlaw tr).toReal *
          dist (PMF.conditionalSnd S p) (fixedKInverter hm S (estHashLen b tr) B p) := by
    intro p; rw [dist_comm]
    refine (PMF.dist_bind_left_le Tlaw _ _).trans
      (Finset.sum_le_sum fun tr _ => by rw [dist_comm])
  calc ∑ p : P, ((S.map Prod.fst) p).toReal *
          dist (PMF.conditionalSnd S p) (uniformSelfEstInverter hm S t b B p)
      ≤ ∑ p : P, ((S.map Prod.fst) p).toReal *
          ∑ tr, (Tlaw tr).toReal *
            dist (PMF.conditionalSnd S p) (fixedKInverter hm S (estHashLen b tr) B p) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hper p) ENNReal.toReal_nonneg
    _ = ∑ tr, (Tlaw tr).toReal *
          distInverterTVError S (fixedKInverter hm S (estHashLen b tr) B) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun tr _ => ?_
        rw [distInverterTVError_eq_sum_dist, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring

private theorem fixedK_tvError_le_of_good_transcript {P : Type*} [Fintype P] {m kMax t b : ℕ}
    (hm : 0 < m) (ht : 0 < t) (S : PMF (P × Bool)) {γ Δ η : ℝ}
    (hγ0 : 0 < γ) (hη0 : 0 < η) (hΔ0 : 0 ≤ Δ)
    (B : HashPuzzle P m kMax → PMF (BitString m))
    (hδtyp : ((PMF.pi fun _ : Fin m => S).toOuterMeasure
      {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal ≤ 1 / 8)
    (hε : (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B ≤ 1 / 8)
    (hkMax : (m : ℝ) + Δ + 4 ≤ (kMax : ℝ))
    (hb : 2 * Δ + 2 * Real.logb 2 η⁻¹ + 4 ≤ (b : ℝ))
    {tr : Fin (kMax + 1) → Fin t → BitString m × BitString m}
    (hgood : ∀ k : Fin (kMax + 1),
      |(#{r : Fin t | (tr k r).1 = (tr k r).2} : ℝ) / (t : ℝ) -
        exactMatchProb S m kMax B k| < 1 / 8) :
    let δtyp := ((PMF.pi fun _ : Fin m => S).toOuterMeasure
      {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal
    let εtot := (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B + 2 * δtyp + η
    distInverterTVError S (fixedKInverter hm S (estHashLen b tr) B) ≤
      2 * εtot + Real.sqrt (εtot / (m : ℝ)) +
        Real.sqrt ((2 * Δ + (b : ℝ) + 3) * Real.log 2 / (2 * (m : ℝ))) := by
  intro δtyp εtot
  obtain ⟨hlo, hhi⟩ := estThreshold_bracket_of_hoeffding ht hγ0 hΔ0 B hδtyp hε hkMax hgood
  obtain ⟨hkl_gap, hlhl_case⟩ := estHashLen_good_of_bracket hη0 hb hlo hhi
  have hfix := distOWPuzz_to_weakOWPuzz_fixedK hm S (γ := γ) (Δ := Δ) hγ0 (estHashLen b tr) B
  have hfail_le := hashPuzzleFailAt_le_mul_puzzleFailProb S m kMax γ Δ B (estHashLen b tr)
  have hε_le :
      hashPuzzleFailAt S m kMax γ Δ B (estHashLen b tr) +
        (if (estHashLen b tr).val = 0 then (0 : ℝ) else
          2 * δtyp + Real.sqrt ((2 : ℝ) ^ (estHashLen b tr).val *
            (2 * (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)))) / 2) ≤ εtot := by
    have : 0 ≤ δtyp := ENNReal.toReal_nonneg
    rcases hlhl_case with hz | hlhl_le
    · simp only [hz, ↓reduceIte, add_zero]; linarith
    · split_ifs <;> linarith
  have hsqrt1 : Real.sqrt (_ / (m : ℝ)) ≤ Real.sqrt (εtot / (m : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hε_le (Nat.cast_nonneg m))
  have hsqrt2 :
      Real.sqrt (max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - ((estHashLen b tr).val : ℝ)) *
          Real.log 2 / (2 * (m : ℝ))) ≤
        Real.sqrt ((2 * Δ + (b : ℝ) + 3) * Real.log 2 / (2 * (m : ℝ))) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (max_le (by positivity) hkl_gap) (Real.log_nonneg one_le_two))
      (by positivity))
  linarith

/-- Intermediate probability-level step (after [ChungGoldinGray2024] and [ImpagliazzoLuby1989];
no uniform machine-class efficiency certificate yet, tracked in #12301): running `t` honest
exact-match trials per level `k ≤ kMax` yields the uniform self-estimating distributional inverter
`uniformSelfEstInverter hm S t b B` with an explicit TV error bound. -/
theorem distOWPuzz_to_weakOWPuzz_core {P : Type*} [Fintype P] {m kMax t b : ℕ}
    (hm : 0 < m) (ht : 0 < t) (S : PMF (P × Bool)) {γ Δ η : ℝ}
    (hγ0 : 0 < γ) (hη0 : 0 < η) (hΔ0 : 0 ≤ Δ)
    (B : HashPuzzle P m kMax → PMF (BitString m))
    (hδtyp : ((PMF.pi fun _ : Fin m => S).toOuterMeasure
      {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal ≤ 1 / 8)
    (hε : (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B ≤ 1 / 8)
    (hkMax : (m : ℝ) + Δ + 4 ≤ (kMax : ℝ))
    (hb : 2 * Δ + 2 * Real.logb 2 η⁻¹ + 4 ≤ (b : ℝ)) :
    let δtyp := ((PMF.pi fun _ : Fin m => S).toOuterMeasure
      {ω | ¬ IsTypicalAnswer S m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal
    let εtot := (kMax + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B + 2 * δtyp + η
    distInverterTVError S (uniformSelfEstInverter hm S t b B) ≤
      2 * (kMax + 1 : ℝ) * Real.exp (-(t : ℝ) / 32) +
      2 * εtot + Real.sqrt (εtot / (m : ℝ)) +
        Real.sqrt ((2 * Δ + (b : ℝ) + 3) * Real.log 2 / (2 * (m : ℝ))) := by
  intro δtyp εtot
  let Tlaw := exactMatchTranscriptPMF S m kMax t B
  let badTr : Set (Fin (kMax + 1) → Fin t → BitString m × BitString m) :=
    {tr | ∃ k : Fin (kMax + 1),
      (1 / 8 : ℝ) ≤ |(#{r : Fin t | (tr k r).1 = (tr k r).2} : ℝ) / (t : ℝ) -
        exactMatchProb S m kMax B k|}
  let goodBound : ℝ :=
    2 * εtot + Real.sqrt (εtot / (m : ℝ)) +
      Real.sqrt ((2 * Δ + (b : ℝ) + 3) * Real.log 2 / (2 * (m : ℝ)))
  have hper_tr : ∀ tr,
      distInverterTVError S (fixedKInverter hm S (estHashLen b tr) B) ≤
        (if tr ∈ badTr then (1 : ℝ) else 0) + goodBound := by
    intro tr
    by_cases hbad : tr ∈ badTr
    · simp only [hbad, ↓reduceIte]
      have hεnn : 0 ≤ εtot := by
        have : 0 ≤ puzzleFailProb (hashWeakOWPuzz S m kMax γ Δ) B := ENNReal.toReal_nonneg
        have : 0 ≤ δtyp := ENNReal.toReal_nonneg
        positivity
      have hdist1 : distInverterTVError S (fixedKInverter hm S (estHashLen b tr) B) ≤ 1 :=
        PMF.dist_le_one _ _
      have hgb : 0 ≤ goodBound := by positivity
      linarith
    · simp only [hbad, ↓reduceIte, zero_add]
      have hgood : ∀ k : Fin (kMax + 1),
          |(#{r : Fin t | (tr k r).1 = (tr k r).2} : ℝ) / (t : ℝ) -
            exactMatchProb S m kMax B k| < 1 / 8 := fun k => by
        by_contra hge; exact hbad ⟨k, le_of_not_gt hge⟩
      exact fixedK_tvError_le_of_good_transcript hm ht S hγ0 hη0 hΔ0 B hδtyp hε hkMax hb hgood
  refine (uniformSelfEstInverter_convex_tv hm S B).trans ?_
  calc ∑ tr, (Tlaw tr).toReal * distInverterTVError S (fixedKInverter hm S (estHashLen b tr) B)
      ≤ ∑ tr, (Tlaw tr).toReal * ((if tr ∈ badTr then (1 : ℝ) else 0) + goodBound) :=
        Finset.sum_le_sum fun tr _ => mul_le_mul_of_nonneg_left (hper_tr tr) ENNReal.toReal_nonneg
    _ = (Tlaw.toOuterMeasure badTr).toReal + goodBound := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
        congr 1; rw [PMF.toOuterMeasure_apply_toReal]
        exact Finset.sum_congr rfl fun tr _ => by split_ifs <;> ring
    _ ≤ 2 * (kMax + 1 : ℝ) * Real.exp (-(t : ℝ) / 32) + goodBound :=
        add_le_add (transcript_hoeffding_union S m kMax t ht B) le_rfl
    _ = _ := by dsimp only [goodBound]; ring

/-! ### Section 6: Asymptotic `DistOWPuzz ⇒ Weak OWPuzz` and `SamplingOWPuzzCore` Chaining -/

/-- Asymptotic hashed weak one-way puzzle ensemble built from a 1-bit puzzle ensemble `E` and
target hardness exponent `d`: uses even repetition count `m(lam) = 64 * (lam + 1)^(4 d + 6)`,
`kMax(lam) = 2 * m(lam)`, clipping `γ(lam) = 2^{-(lam + 1)}`, and typical half-width
`Δ(lam) = m(lam) * γ(lam) + (lam + 1)^2 * √(m(lam))`. -/
@[expose] noncomputable def hashWeakOWPuzzEnsemble (E : OneBitPuzzleEnsemble) (d : ℕ) :
    WeakOWPuzzEnsemble where
  Puzz lam := HashPuzzle (E.Puzz lam) (64 * (lam + 1) ^ (4 * d + 6))
    (2 * (64 * (lam + 1) ^ (4 * d + 6)))
  Ans lam := BitString (64 * (lam + 1) ^ (4 * d + 6))
  fintypePuzz _ := inferInstance
  fintypeAns _ := inferInstance
  puzzle lam :=
    let m := 64 * (lam + 1) ^ (4 * d + 6)
    let γ : ℝ := ((2 : ℝ) ^ (lam + 1))⁻¹
    let Δ : ℝ := (m : ℝ) * γ + ((lam + 1 : ℝ) ^ 2) * Real.sqrt (m : ℝ)
    hashWeakOWPuzz (E.samp lam) m (2 * m) γ Δ

private theorem pow_le_two_pow_of_large (k : ℕ) :
    ∃ N : ℕ, ∀ lam : ℕ, N ≤ lam → ((lam + 1 : ℝ) ^ k) ≤ (2 : ℝ) ^ (lam + 1) := by
  refine ⟨2 ^ (k + 1) * (k + 1).factorial, fun lam hlam => ?_⟩
  have hexp : Real.exp ((lam + 1 : ℝ) / 2) ≤ (2 : ℝ) ^ (lam + 1) := by
    calc Real.exp ((lam + 1 : ℝ) / 2)
        ≤ Real.exp (Real.log 2 * (lam + 1 : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith [log_two_ge_half, Nat.cast_nonneg (α := ℝ) lam])
      _ = (2 : ℝ) ^ (lam + 1) := by
          rw [← Real.rpow_def_of_pos two_pos, ← Nat.cast_add_one, Real.rpow_natCast]
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (lam + 1 : ℝ) / 2 by positivity) (k + 2)
  have hterm : (((lam + 1 : ℝ) / 2) ^ (k + 1)) / ((k + 1).factorial : ℝ) ≤
      Real.exp ((lam + 1 : ℝ) / 2) :=
    (Finset.single_le_sum (f := fun i => ((lam + 1 : ℝ) / 2) ^ i / (i.factorial : ℝ))
      (fun _ _ => div_nonneg (by positivity) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))).trans hsum
  refine (le_trans ?_ hterm).trans hexp
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))), div_pow, pow_succ (lam + 1 : ℝ),
    le_div_iff₀ (by positivity)]
  have hleR : (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) ≤ (lam + 1 : ℝ) := by
    cast_linarith [(by omega : 2 ^ (k + 1) * (k + 1).factorial ≤ lam + 1)]
  calc (lam + 1 : ℝ) ^ k * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1)
      = (lam + 1 : ℝ) ^ k * ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ)) := by ring
    _ ≤ (lam + 1 : ℝ) ^ k * (lam + 1 : ℝ) := mul_le_mul_of_nonneg_left hleR (by positivity)

private theorem hashWeakOWPuzzEnsemble_completeness_exp_le (E : OneBitPuzzleEnsemble) (d lam : ℕ) :
    puzzleCompletenessError ((hashWeakOWPuzzEnsemble E d).puzzle lam) ≤
      (64 * (lam + 1 : ℝ) ^ (4 * d + 6) + 2) * ((2 : ℝ) ^ (lam + 1))⁻¹ := by
  let m : ℕ := 64 * (lam + 1) ^ (4 * d + 6)
  let γ : ℝ := ((2 : ℝ) ^ (lam + 1))⁻¹
  let Δ : ℝ := (m : ℝ) * γ + ((lam + 1 : ℝ) ^ 2) * Real.sqrt (m : ℝ)
  have hγ1 : γ ≤ 1 / 2 := by
    rw [one_div, inv_le_inv₀ (by positivity) two_pos]
    exact_mod_cast (by simpa only [pow_one] using
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos lam) : (2 : ℕ) ≤ 2 ^ (lam + 1))
  have hΔle : (m : ℝ) * γ ≤ Δ := by
    dsimp only [Δ]; linarith [mul_nonneg (sq_nonneg (lam + 1 : ℝ)) (Real.sqrt_nonneg (m : ℝ))]
  have hcomp := hashWeakOWPuzz_completeness_le (E.samp lam) m (2 * m) (by positivity) hγ1 hΔle
  have hlogγ : Real.logb 2 γ⁻¹ = (lam + 1 : ℝ) := by
    simp only [γ, inv_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Nat.cast_add, Nat.cast_one]
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hexp_arg :
      -2 * (Δ - (m : ℝ) * γ) ^ 2 / ((m : ℝ) * (Real.logb 2 γ⁻¹) ^ 2) = -2 * (lam + 1 : ℝ) ^ 2 := by
    have hsub : Δ - (m : ℝ) * γ = ((lam + 1 : ℝ) ^ 2) * Real.sqrt (m : ℝ) := by dsimp only [Δ]; ring
    rw [hsub, hlogγ, mul_pow, Real.sq_sqrt hmpos.le]
    have hlne : (lam + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hmpos.ne', hlne]
  have hexp_le : Real.exp (-2 * (lam + 1 : ℝ) ^ 2) ≤ ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    calc Real.exp (-2 * (lam + 1 : ℝ) ^ 2)
        ≤ Real.exp (-(Real.log 2 * (lam + 1 : ℝ))) :=
          Real.exp_le_exp.mpr (by cast_nlinarith [Nat.succ_pos lam, log_two_le_one])
      _ = (Real.exp (Real.log 2 * (lam + 1 : ℝ)))⁻¹ := Real.exp_neg _
      _ = ((2 : ℝ) ^ (lam + 1))⁻¹ := by
          rw [← Real.rpow_def_of_pos two_pos, ← Nat.cast_add_one, Real.rpow_natCast]
  have hmcast : (m : ℝ) = 64 * (lam + 1 : ℝ) ^ (4 * d + 6) := by simp only [m]; push_cast; ring
  change puzzleCompletenessError (hashWeakOWPuzz (E.samp lam) m (2 * m) γ Δ) ≤ _
  rw [hexp_arg, hmcast] at hcomp
  dsimp only [γ] at hcomp; linarith

/-- **Negligible completeness error of `hashWeakOWPuzzEnsemble`:** completeness error decays
exponentially and hence is bounded by `(lam + 1)^{-c}` for every `c : ℕ` and large `lam`. -/
theorem hashWeakOWPuzzEnsemble_negligible_completeness (E : OneBitPuzzleEnsemble) (d : ℕ) :
    HasNegligibleCompletenessError (hashWeakOWPuzzEnsemble E d) := by
  intro c
  obtain ⟨N, hN⟩ := pow_le_two_pow_of_large (4 * d + 7 + c)
  refine ⟨max 66 N, fun lam hlam => ?_⟩
  have h1 := hashWeakOWPuzzEnsemble_completeness_exp_le E d lam
  have h2 := hN lam ((le_max_right _ _).trans hlam)
  have h66 : (66 : ℝ) ≤ (lam + 1 : ℝ) := by
    have : 66 ≤ lam := (le_max_left _ _).trans hlam; exact_mod_cast (by omega : 66 ≤ lam + 1)
  have hnum : 64 * (lam + 1 : ℝ) ^ (4 * d + 6) + 2 ≤ (lam + 1 : ℝ) ^ (4 * d + 7) := by
    have hge1 : (1 : ℝ) ≤ (lam + 1 : ℝ) ^ (4 * d + 6) := one_le_pow₀ (by linarith)
    have hp : (lam + 1 : ℝ) ^ (4 * d + 7) = (lam + 1 : ℝ) ^ (4 * d + 6) * (lam + 1 : ℝ) :=
      pow_succ _ _
    nlinarith
  refine h1.trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (64 * (lam + 1 : ℝ) ^ (4 * d + 6) + 2) * (lam + 1 : ℝ) ^ c
      ≤ (lam + 1 : ℝ) ^ (4 * d + 7) * (lam + 1 : ℝ) ^ c :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = (lam + 1 : ℝ) ^ (4 * d + 7 + c) := (pow_add _ _ _).symm
    _ ≤ (2 : ℝ) ^ (lam + 1) := h2

private theorem asymp_exp_term_le {d lam : ℕ} (hL : (1025 : ℝ) ≤ (lam + 1 : ℝ)) :
    let m : ℕ := 64 * (lam + 1) ^ (4 * d + 6)
    let t : ℕ := 32 * (lam + 1) * (5 * d + 7) + 256
    2 * ((2 * m : ℕ) + 1 : ℝ) * Real.exp (-(t : ℝ) / 32) ≤ 1 / (4 * (lam + 1 : ℝ) ^ d) := by
  intro m t
  have htR : (t : ℝ) / 32 = (lam + 1 : ℝ) * (5 * d + 7 : ℝ) + 8 := by
    simp only [t]
    push_cast
    ring
  have hexp1 : Real.exp (-(t : ℝ) / 32) ≤ ((lam + 1 : ℝ) ^ (5 * d + 7) * 256)⁻¹ := by
    rw [neg_div, htR, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    have hpow_le : (lam + 1 : ℝ) ^ (5 * d + 7) ≤ Real.exp ((lam + 1 : ℝ) * (5 * d + 7 : ℝ)) := by
      have h1 : (lam + 1 : ℝ) ≤ Real.exp (lam + 1 : ℝ) := by
        linarith [Real.add_one_le_exp (lam + 1 : ℝ)]
      calc (lam + 1 : ℝ) ^ (5 * d + 7)
          ≤ (Real.exp (lam + 1 : ℝ)) ^ (5 * d + 7) := pow_le_pow_left₀ (by positivity) h1 _
        _ = Real.exp (((5 * d + 7 : ℕ) : ℝ) * (lam + 1 : ℝ)) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp ((lam + 1 : ℝ) * (5 * d + 7 : ℝ)) := by
            congr 1
            push_cast
            ring
    have he8 : (256 : ℝ) ≤ Real.exp 8 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
        _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ zero_le_two h2 8
        _ = Real.exp 8 := by
            rw [← Real.exp_natCast_mul]
            norm_num
    rw [Real.exp_add]
    exact mul_le_mul hpow_le he8 (by positivity) (by positivity)
  have hm_cast : (m : ℝ) = 64 * (lam + 1 : ℝ) ^ (4 * d + 6) := by
    simp only [m]
    push_cast
    ring
  have h2m1 : 2 * ((2 * m : ℕ) + 1 : ℝ) ≤ 258 * (lam + 1 : ℝ) ^ (4 * d + 6) := by
    have hge1 : (1 : ℝ) ≤ (lam + 1 : ℝ) ^ (4 * d + 6) := one_le_pow₀ (by linarith)
    have hcast : ((2 * m : ℕ) + 1 : ℝ) = 2 * (m : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast, hm_cast]
    linarith
  calc 2 * ((2 * m : ℕ) + 1 : ℝ) * Real.exp (-(t : ℝ) / 32)
      ≤ (258 * (lam + 1 : ℝ) ^ (4 * d + 6)) * ((lam + 1 : ℝ) ^ (5 * d + 7) * 256)⁻¹ :=
        mul_le_mul h2m1 hexp1 (Real.exp_pos _).le (by positivity)
    _ ≤ 1 / (4 * (lam + 1 : ℝ) ^ d) := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hpow : (lam + 1 : ℝ) ^ (4 * d + 6) * (lam + 1 : ℝ) ^ d * (lam + 1 : ℝ) =
            (lam + 1 : ℝ) ^ (5 * d + 7) := by
          rw [← pow_add, ← pow_succ]
          congr 1
          omega
        have h4 : 258 * 4 ≤ 256 * (lam + 1 : ℝ) := by linarith
        calc 258 * (lam + 1 : ℝ) ^ (4 * d + 6) * (4 * (lam + 1 : ℝ) ^ d)
            = (258 * 4) * ((lam + 1 : ℝ) ^ (4 * d + 6) * (lam + 1 : ℝ) ^ d) := by ring
          _ ≤ (256 * (lam + 1 : ℝ)) * ((lam + 1 : ℝ) ^ (4 * d + 6) * (lam + 1 : ℝ) ^ d) :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = ((lam + 1 : ℝ) ^ (4 * d + 6) * (lam + 1 : ℝ) ^ d * (lam + 1 : ℝ)) * 256 := by ring
          _ = (lam + 1 : ℝ) ^ (5 * d + 7) * 256 := by rw [hpow]

private theorem asymp_kl_and_err_terms_le {d lam : ℕ} (hL : (1025 : ℝ) ≤ (lam + 1 : ℝ))
    {εtot Δ : ℝ} (hε : εtot ≤ 1 / (2 * (lam + 1 : ℝ) ^ (2 * d + 3)))
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 + 8 * (lam + 1 : ℝ) ^ (2 * d + 5)) :
    let m : ℕ := 64 * (lam + 1) ^ (4 * d + 6)
    let b : ℕ := 16 * (lam + 1) ^ (2 * d + 5) + 2 * (lam + 1) + 6
    2 * εtot + Real.sqrt (εtot / (m : ℝ)) +
        Real.sqrt ((2 * Δ + (b : ℝ) + 3) * Real.log 2 / (2 * (m : ℝ))) ≤
      3 / (4 * (lam + 1 : ℝ) ^ d) := by
  intro m b
  have hm_cast : (m : ℝ) = 64 * (lam + 1 : ℝ) ^ (4 * d + 6) := by
    simp only [m]
    push_cast
    ring
  have h1 : 2 * εtot ≤ 1 / (4 * (lam + 1 : ℝ) ^ d) := by
    have hpow : 4 * (lam + 1 : ℝ) ^ d ≤ (lam + 1 : ℝ) ^ (2 * d + 3) := by
      have hge1 : (1 : ℝ) ≤ (lam + 1 : ℝ) ^ (d + 2) := one_le_pow₀ (by linarith)
      have hsplit : (lam + 1 : ℝ) ^ (2 * d + 3) =
          (lam + 1 : ℝ) ^ d * ((lam + 1 : ℝ) ^ (d + 2) * (lam + 1 : ℝ)) := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      have h4 : 4 ≤ (lam + 1 : ℝ) ^ (d + 2) * (lam + 1 : ℝ) := by nlinarith
      rw [hsplit]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ lam + 1 by linarith) d]
    have h2 : 2 * εtot ≤ 1 / ((lam + 1 : ℝ) ^ (2 * d + 3)) := by
      have hmul := mul_le_mul_of_nonneg_left hε zero_le_two
      refine hmul.trans_eq ?_
      field_simp [show (lam + 1 : ℝ) ^ (2 * d + 3) ≠ 0 by positivity]
    exact h2.trans (one_div_le_one_div_of_le (by positivity) hpow)
  have h2 : Real.sqrt (εtot / (m : ℝ)) ≤ 1 / (4 * (lam + 1 : ℝ) ^ d) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h16 :
        (4 : ℝ) ^ 2 * ((lam + 1 : ℝ) ^ d) ^ 2 ≤ (m : ℝ) * (2 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
      rw [hm_cast, ← pow_mul]
      have hp : (lam + 1 : ℝ) ^ (d * 2) ≤ (lam + 1 : ℝ) ^ (4 * d + 6) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hge1 : (1 : ℝ) ≤ (lam + 1 : ℝ) ^ (2 * d + 3) := one_le_pow₀ (by linarith)
      nlinarith
    have hεm : εtot * ((4 : ℝ) ^ 2 * ((lam + 1 : ℝ) ^ d) ^ 2) ≤
        (1 / (2 * (lam + 1 : ℝ) ^ (2 * d + 3))) * ((4 : ℝ) ^ 2 * ((lam + 1 : ℝ) ^ d) ^ 2) :=
      mul_le_mul_of_nonneg_right hε (by positivity)
    refine hεm.trans ?_
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have h3 : Real.sqrt ((2 * Δ + (b : ℝ) + 3) * Real.log 2 / (2 * (m : ℝ))) ≤
      1 / (4 * (lam + 1 : ℝ) ^ d) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hbR : (b : ℝ) = 16 * (lam + 1 : ℝ) ^ (2 * d + 5) + 2 * (lam + 1 : ℝ) + 6 := by
      simp only [b]
      push_cast
      ring
    have hL1 : (lam + 1 : ℝ) ≤ (lam + 1 : ℝ) ^ (2 * d + 5) := by
      simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ lam + 1 by linarith)
        (by omega : 1 ≤ 2 * d + 5)
    have hge1 : (1 : ℝ) ≤ (lam + 1 : ℝ) ^ (2 * d + 5) := one_le_pow₀ (by linarith)
    have hnum : (2 * Δ + (b : ℝ) + 3) * Real.log 2 ≤ 35 * (lam + 1 : ℝ) ^ (2 * d + 5) := by
      have hsum : 2 * Δ + (b : ℝ) + 3 ≤ 35 * (lam + 1 : ℝ) ^ (2 * d + 5) := by
        rw [hbR]
        linarith
      exact (mul_le_of_le_one_right (by positivity) log_two_le_one).trans hsum
    have hpow : (lam + 1 : ℝ) ^ (2 * d + 5) * ((lam + 1 : ℝ) ^ d) ^ 2 * (lam + 1 : ℝ) =
        (lam + 1 : ℝ) ^ (4 * d + 6) := by
      rw [← pow_mul, ← pow_add, ← pow_succ]
      congr 1
      omega
    calc (2 * Δ + (b : ℝ) + 3) * Real.log 2 * ((4 : ℝ) ^ 2 * ((lam + 1 : ℝ) ^ d) ^ 2)
        ≤ 35 * (lam + 1 : ℝ) ^ (2 * d + 5) * ((4 : ℝ) ^ 2 * ((lam + 1 : ℝ) ^ d) ^ 2) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (35 * 16) * ((lam + 1 : ℝ) ^ (2 * d + 5) * ((lam + 1 : ℝ) ^ d) ^ 2) := by ring
      _ ≤ (128 * (lam + 1 : ℝ)) * ((lam + 1 : ℝ) ^ (2 * d + 5) * ((lam + 1 : ℝ) ^ d) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 128 * ((lam + 1 : ℝ) ^ (2 * d + 5) * ((lam + 1 : ℝ) ^ d) ^ 2 * (lam + 1 : ℝ)) := by ring
      _ = 2 * (m : ℝ) := by
          rw [hpow, hm_cast]
          ring
  have hsum : 1 / (4 * (lam + 1 : ℝ) ^ d) + 1 / (4 * (lam + 1 : ℝ) ^ d) +
      1 / (4 * (lam + 1 : ℝ) ^ d) = 3 / (4 * (lam + 1 : ℝ) ^ d) := by ring
  linarith

private theorem asymp_param_bounds {d lam : ℕ} (hL : (1025 : ℝ) ≤ (lam + 1 : ℝ))
    (hLpow : (lam + 1 : ℝ) ^ (6 * d + 11) ≤ (2 : ℝ) ^ (lam + 1)) :
    let m : ℕ := 64 * (lam + 1) ^ (4 * d + 6)
    let γ : ℝ := ((2 : ℝ) ^ (lam + 1))⁻¹
    let Δ : ℝ := (m : ℝ) * γ + ((lam + 1 : ℝ) ^ 2) * Real.sqrt (m : ℝ)
    let b : ℕ := 16 * (lam + 1) ^ (2 * d + 5) + 2 * (lam + 1) + 6
    (64 * (lam + 1 : ℝ) ^ (4 * d + 6) + 2) * 8 * (lam + 1 : ℝ) ^ (2 * d + 3) ≤
        (2 : ℝ) ^ (lam + 1) ∧
      Δ ≤ 1 + 8 * (lam + 1 : ℝ) ^ (2 * d + 5) ∧
      (m : ℝ) + Δ + 4 ≤ ((2 * m : ℕ) : ℝ) ∧
      2 * Δ + 2 * Real.logb 2 γ⁻¹ + 4 ≤ (b : ℝ) ∧
      γ ≤ 1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
  intro m γ Δ b
  have hm_cast : (m : ℝ) = 64 * (lam + 1 : ℝ) ^ (4 * d + 6) := by
    simp only [m]
    push_cast
    ring
  have hsqrtm : Real.sqrt (m : ℝ) = 8 * (lam + 1 : ℝ) ^ (2 * d + 3) := by
    rw [hm_cast, show (64 : ℝ) * (lam + 1 : ℝ) ^ (4 * d + 6) =
        (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) ^ 2 by
      rw [mul_pow, ← pow_mul, show (2 * d + 3) * 2 = 4 * d + 6 by omega]
      norm_num]
    exact Real.sqrt_sq (by positivity)
  have hge1 : (1 : ℝ) ≤ (lam + 1 : ℝ) ^ (4 * d + 6) := one_le_pow₀ (by linarith)
  have h2pow_gt : (64 * (lam + 1 : ℝ) ^ (4 * d + 6) + 2) * 8 * (lam + 1 : ℝ) ^ (2 * d + 3) ≤
      (2 : ℝ) ^ (lam + 1) := by
    have h1 : (64 * (lam + 1 : ℝ) ^ (4 * d + 6) + 2) * 8 ≤ (lam + 1 : ℝ) ^ (4 * d + 7) := by
      have hp : (lam + 1 : ℝ) ^ (4 * d + 7) = (lam + 1 : ℝ) ^ (4 * d + 6) * (lam + 1 : ℝ) :=
        pow_succ _ _
      nlinarith
    have h2 : (lam + 1 : ℝ) ^ (4 * d + 7) * (lam + 1 : ℝ) ^ (2 * d + 3) ≤
        (lam + 1 : ℝ) ^ (6 * d + 11) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (h2.trans hLpow)
  have hΔ_le : Δ ≤ 1 + 8 * (lam + 1 : ℝ) ^ (2 * d + 5) := by
    have hmγ : (m : ℝ) * γ ≤ 1 := by
      rw [hm_cast]
      dsimp only [γ]
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      have hge1' : (1 : ℝ) ≤ (lam + 1 : ℝ) ^ (2 * d + 3) := one_le_pow₀ (by linarith)
      nlinarith
    have hterm : (lam + 1 : ℝ) ^ 2 * Real.sqrt (m : ℝ) = 8 * (lam + 1 : ℝ) ^ (2 * d + 5) := by
      rw [hsqrtm, show (lam + 1 : ℝ) ^ 2 * (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) =
          8 * ((lam + 1 : ℝ) ^ 2 * (lam + 1 : ℝ) ^ (2 * d + 3)) by ring, ← pow_add]
      congr 2
      omega
    dsimp only [Δ]
    linarith
  have hkMax_cond : (m : ℝ) + Δ + 4 ≤ ((2 * m : ℕ) : ℝ) := by
    have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by
      push_cast
      ring
    have hge : (lam + 1 : ℝ) ^ (2 * d + 5) ≤ (lam + 1 : ℝ) ^ (4 * d + 6) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    rw [h2m, hm_cast]
    linarith
  have hb_cond : 2 * Δ + 2 * Real.logb 2 γ⁻¹ + 4 ≤ (b : ℝ) := by
    have hlogγ : Real.logb 2 γ⁻¹ = (lam + 1 : ℝ) := by
      simp only [γ, inv_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
        Nat.cast_add, Nat.cast_one]
    have hbR : (b : ℝ) = 16 * (lam + 1 : ℝ) ^ (2 * d + 5) + 2 * (lam + 1 : ℝ) + 6 := by
      simp only [b]
      push_cast
      ring
    rw [hlogγ, hbR]
    linarith
  have hγ_small : γ ≤ 1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
    dsimp only [γ]
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    have hpos : (0 : ℝ) ≤ (lam + 1 : ℝ) ^ (2 * d + 3) := by positivity
    nlinarith
  exact ⟨h2pow_gt, hΔ_le, hkMax_cond, hb_cond, hγ_small⟩

private theorem asymp_fail_mul_le {d lam : ℕ} {f : ℝ} (hL : (1025 : ℝ) ≤ (lam + 1 : ℝ))
    (hf0 : 0 ≤ f) (hf : f ≤ 1 / ((lam + 1 : ℝ) ^ (6 * d + 11))) :
    let m : ℕ := 64 * (lam + 1) ^ (4 * d + 6)
    ((2 * m : ℕ) + 1 : ℝ) * f ≤ 1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
  intro m
  have hm_cast : (m : ℝ) = 64 * (lam + 1 : ℝ) ^ (4 * d + 6) := by simp only [m]; push_cast; ring
  have hkMax_le : ((2 * m : ℕ) + 1 : ℝ) ≤ 129 * (lam + 1 : ℝ) ^ (4 * d + 6) := by
    have hge1 : (1 : ℝ) ≤ (lam + 1 : ℝ) ^ (4 * d + 6) := one_le_pow₀ (by linarith)
    have : ((2 * m : ℕ) + 1 : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    rw [this, hm_cast]; linarith
  calc _ ≤ (129 * (lam + 1 : ℝ) ^ (4 * d + 6)) * (1 / ((lam + 1 : ℝ) ^ (6 * d + 11))) :=
        mul_le_mul hkMax_le hf hf0 (by positivity)
    _ ≤ 1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hpow :
            (lam + 1 : ℝ) ^ (4 * d + 6) * (lam + 1 : ℝ) ^ (2 * d + 3) * (lam + 1 : ℝ) ^ 2 =
              (lam + 1 : ℝ) ^ (6 * d + 11) := by rw [← pow_add, ← pow_add]; congr 1; omega
        calc 129 * (lam + 1 : ℝ) ^ (4 * d + 6) * (8 * (lam + 1 : ℝ) ^ (2 * d + 3))
            = (129 * 8) * ((lam + 1 : ℝ) ^ (4 * d + 6) * (lam + 1 : ℝ) ^ (2 * d + 3)) := by ring
          _ ≤ (lam + 1 : ℝ) ^ 2 * ((lam + 1 : ℝ) ^ (4 * d + 6) * (lam + 1 : ℝ) ^ (2 * d + 3)) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          _ = (lam + 1 : ℝ) ^ (6 * d + 11) := by rw [← hpow]; ring

private theorem uniform_reduction_tv_le_inv_pow (E : OneBitPuzzleEnsemble) (d : ℕ) :
    let mFn : ℕ → ℕ := fun lam => 64 * (lam + 1) ^ (4 * d + 6)
    let tFn : ℕ → ℕ := fun lam => 32 * (lam + 1) * (5 * d + 7) + 256
    let bFn : ℕ → ℕ := fun lam => 16 * (lam + 1) ^ (2 * d + 5) + 2 * (lam + 1) + 6
    ∃ N₀ : ℕ, ∀ (lam : ℕ)
      (B : HashPuzzle (E.Puzz lam) (mFn lam) (2 * mFn lam) → PMF (BitString (mFn lam))),
      N₀ ≤ lam →
      puzzleFailProb ((hashWeakOWPuzzEnsemble E d).puzzle lam) B ≤
        1 / ((lam + 1 : ℝ) ^ (6 * d + 11)) →
      distInverterTVError (E.samp lam)
        (uniformSelfEstInverter (by positivity : 0 < mFn lam) (E.samp lam) (tFn lam) (bFn lam) B) ≤
        1 / ((lam + 1 : ℝ) ^ d) := by
  intro mFn tFn bFn
  obtain ⟨N2, hN2⟩ := pow_le_two_pow_of_large (6 * d + 11)
  refine ⟨max 1024 N2, fun lam B hlam hfail => ?_⟩
  let m := mFn lam
  let γ : ℝ := ((2 : ℝ) ^ (lam + 1))⁻¹
  let Δ : ℝ := (m : ℝ) * γ + ((lam + 1 : ℝ) ^ 2) * Real.sqrt (m : ℝ)
  have hmpos : 0 < m := by positivity
  have htpos : 0 < tFn lam := by positivity
  have hL : (1025 : ℝ) ≤ (lam + 1 : ℝ) := by
    have : 1024 ≤ lam := (le_max_left _ _).trans hlam; exact_mod_cast (by omega : 1025 ≤ lam + 1)
  obtain ⟨h2pow_gt, hΔ_le, hkMax_cond, hb_cond, hγ_small⟩ :=
    asymp_param_bounds (d := d) hL (hN2 lam ((le_max_right _ _).trans hlam))
  have hδtyp_small : ((PMF.pi fun _ : Fin m => E.samp lam).toOuterMeasure
      {ω | ¬ IsTypicalAnswer (E.samp lam) m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal ≤
      1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
    rw [← hashWeakOWPuzz_completeness_eq_not_typical (E.samp lam) m (2 * m) γ Δ]
    refine (hashWeakOWPuzzEnsemble_completeness_exp_le E d lam).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; linarith
  have hε_small :
      ((2 * m : ℕ) + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz (E.samp lam) m (2 * m) γ Δ) B ≤
        1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) :=
    asymp_fail_mul_le (d := d) hL ENNReal.toReal_nonneg hfail
  have h18_fac : 1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) ≤ (1 / 8 : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ lam + 1 by linarith) (n := 2 * d + 3)])
  have hΔ0 : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have hcore := distOWPuzz_to_weakOWPuzz_core hmpos htpos (E.samp lam) (γ := γ) (Δ := Δ) (η := γ)
    (b := bFn lam) (by positivity) (by positivity) hΔ0 B
    (hδtyp_small.trans h18_fac) (hε_small.trans h18_fac) hkMax_cond hb_cond
  have hεtot_le :
      ((2 * m : ℕ) + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz (E.samp lam) m (2 * m) γ Δ) B +
        2 * ((PMF.pi fun _ : Fin m => E.samp lam).toOuterMeasure
          {ω | ¬ IsTypicalAnswer (E.samp lam) m γ Δ (fun j => (ω j).1) (fun j => (ω j).2)}).toReal +
        γ ≤ 1 / (2 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
    have hsum :
        1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) + 2 * (1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3))) +
          1 / (8 * (lam + 1 : ℝ) ^ (2 * d + 3)) = 1 / (2 * (lam + 1 : ℝ) ^ (2 * d + 3)) := by
      field_simp [show (lam + 1 : ℝ) ^ (2 * d + 3) ≠ 0 by positivity]; ring
    linarith
  have hsum4 : 1 / (4 * (lam + 1 : ℝ) ^ d) + 3 / (4 * (lam + 1 : ℝ) ^ d) =
      1 / ((lam + 1 : ℝ) ^ d) := by
    field_simp [show (lam + 1 : ℝ) ^ d ≠ 0 by positivity]; ring
  have hexp_bd := asymp_exp_term_le (d := d) hL
  have hkl_bd := asymp_kl_and_err_terms_le (d := d) hL hεtot_le hΔ0 hΔ_le
  exact hcore.trans (by linarith)

/-- Intermediate probability-level step (after [ChungGoldinGray2024] and [ImpagliazzoLuby1989];
no `BQP`/`QPT` machine-class wrapper yet, tracked in #12301): given any 1-bit puzzle ensemble `E`
and hardness exponent `d`, `hashWeakOWPuzzEnsemble E d` has negligible completeness error, explicit
security exponent `6 * d + 11`, and explicit polynomial schedules `t_est` and `b_off` (independent
of the unbounded `PMF` breaker `B`) such that if `uniformSelfEstInverter` fails to invert `E` below
`(lam + 1)^{-d}` eventually, then `B` fails `hashWeakOWPuzzEnsemble E d` with probability
`> (lam + 1)^{-(6 * d + 11)}` eventually (and hence
`IsWeakOWPuzzAgainst (hashWeakOWPuzzEnsemble E d) B`). -/
theorem weakOWPuzz_of_distOWPuzz (E : OneBitPuzzleEnsemble) (d : ℕ) :
    let W := hashWeakOWPuzzEnsemble E d
    let t_est : ℕ → ℕ := fun lam => 32 * (lam + 1) * (5 * d + 7) + 256
    let b_off : ℕ → ℕ := fun lam => 16 * (lam + 1) ^ (2 * d + 5) + 2 * (lam + 1) + 6
    HasNegligibleCompletenessError W ∧
    ∀ (B : ∀ lam, W.Puzz lam → PMF (W.Ans lam)),
      (∃ N : ℕ, ∀ lam, N ≤ lam →
        1 / ((lam + 1 : ℝ) ^ d) <
          distInverterTVError (E.samp lam)
            (uniformSelfEstInverter (by positivity : 0 < 64 * (lam + 1) ^ (4 * d + 6))
              (E.samp lam) (t_est lam) (b_off lam) (B lam))) →
      (∃ N' : ℕ, ∀ lam, N' ≤ lam →
        1 / ((lam + 1 : ℝ) ^ (6 * d + 11)) < puzzleFailProb (W.puzzle lam) (B lam)) ∧
      IsWeakOWPuzzAgainst W B := by
  refine ⟨hashWeakOWPuzzEnsemble_negligible_completeness E d, ?_⟩
  obtain ⟨N₀, hN₀⟩ := uniform_reduction_tv_le_inv_pow E d
  refine fun B ⟨N, hhard⟩ => ?_
  have hbd : ∀ lam, max N N₀ ≤ lam →
      1 / ((lam + 1 : ℝ) ^ (6 * d + 11)) <
        puzzleFailProb ((hashWeakOWPuzzEnsemble E d).puzzle lam) (B lam) := fun lam hlam =>
    lt_of_not_ge fun hle =>
      not_le_of_gt (hhard lam ((le_max_left _ _).trans hlam))
        (hN₀ lam (B lam) ((le_max_right _ _).trans hlam) hle)
  exact ⟨⟨max N N₀, hbd⟩, ⟨6 * d + 11, max N N₀, hbd⟩⟩

/-- Intermediate probability-level chaining step (no `BQP`/`QPT` machine-class wrapper yet,
tracked in #12301): composes `SamplingOWPuzzCore.isPrefixDistOWPuzz_of_zeroProbApproximator_fail`
with `weakOWPuzz_of_distOWPuzz` to obtain `W = hashWeakOWPuzzEnsemble (prefixPuzzleEnsemble E)
d_dist` with negligible completeness error, explicit schedules `m_tel`, `t_est`, `b_off`
(independent of the unbounded `PMF` breaker `B`), and security exponent `6 * d_dist + 11` such that
any breaker `B` whose composed `D_θ(0^n)` approximator fails eventually must have
`puzzleFailProb > (lam + 1)^{-(6 * d_dist + 11)}` eventually (and `IsWeakOWPuzzAgainst W B`). -/
theorem weakOWPuzz_of_hardZeroProbApprox
    (E : SamplingEnsemble)
    (Hide : ∀ lam, E.Key lam → BitString (E.outLen lam) → E.Key lam)
    (δ_hide : ℕ → ℝ) {d_n N_hide : ℕ} {α c ε : ℝ}
    (hout : ∀ lam, E.outLen lam ≤ (lam + 1) ^ d_n)
    (hα : 0 < α) (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hac : ∀ lam, AntiConcentrates (E.family lam) α c)
    (hhide : ∀ lam, HasHiding (E.family lam) (Hide lam) (δ_hide lam))
    (hδ_hide : ∀ lam, N_hide ≤ lam → δ_hide lam ≤ c / 18) :
    ∃ (d_dist : ℕ) (m_tel : ℕ → ℕ),
      let W := hashWeakOWPuzzEnsemble (prefixPuzzleEnsemble E) d_dist
      let t_est : ℕ → ℕ := fun lam => 32 * (lam + 1) * (5 * d_dist + 7) + 256
      let b_off : ℕ → ℕ := fun lam => 16 * (lam + 1) ^ (2 * d_dist + 5) + 2 * (lam + 1) + 6
      HasNegligibleCompletenessError W ∧
      (∀ lam, (m_tel lam : ℝ) ≤
        1 + 64 * (((lam + 1 : ℕ) ^ d_n : ℕ) : ℝ) ^ 5 /
          (ε ^ 2 * (min (1 / 2) (α * c / 54)) ^ 3)) ∧
      ∀ (B : ∀ lam, W.Puzz lam → PMF (W.Ans lam)),
        (∃ N : ℕ, ∀ lam, N ≤ lam →
          ¬ ApproximatesZeroProbAt (E.family lam)
              (zeroProbApproximator (Hide lam)
                (uniformSelfEstInverter (by positivity : 0 < 64 * (lam + 1) ^ (4 * d_dist + 6))
                  (prefixPuzzleSampler (E.family lam) (E.outLen_pos lam))
                  (t_est lam) (b_off lam) (B lam))
                (m_tel lam))
              ε (1 / 3) (2 * c / 3)) →
        (∃ N' : ℕ, ∀ lam, N' ≤ lam →
          1 / ((lam + 1 : ℝ) ^ (6 * d_dist + 11)) < puzzleFailProb (W.puzzle lam) (B lam)) ∧
        IsWeakOWPuzzAgainst W B := by
  obtain ⟨d_dist, m_tel, hm_tel_bd, hdist⟩ :=
    isPrefixDistOWPuzz_of_zeroProbApproximator_fail E Hide δ_hide
      hout hα hc hε0 hε1 hac hhide hδ_hide
  obtain ⟨hcomp, hweak⟩ := weakOWPuzz_of_distOWPuzz (prefixPuzzleEnsemble E) d_dist
  exact ⟨d_dist, m_tel, hcomp, hm_tel_bd, fun B hhard => hweak B (hdist _ hhard).1⟩

/-! ### Section 7: Pairwise-Independent Approximate Counting & Classical Contrast -/

/-- Output distribution of a deterministic classical sampler `f : (Fin r → ZMod 2) → BitString n`
driven by `r` uniform random bits. -/
@[expose] noncomputable def classicalSamplerDist {r n : ℕ}
    (f : (Fin r → ZMod 2) → BitString n) : PMF (BitString n) :=
  (PMF.uniformOfFintype (Fin r → ZMod 2)).map f

/-- Prefix-bit randomness fiber `{u : Fin r → ZMod 2 | (f u)_{<i} = pref ∧ (f u)_i = b}` for a
classical finite-randomness sampler `f`. -/
@[expose] def prefixBitFiber {r n : ℕ} (f : (Fin r → ZMod 2) → BitString n)
    (i : Fin n) (pref : BitString i.val) (b : Bool) : Finset (Fin r → ZMod 2) :=
  Finset.univ.filter fun u => bitPrefix i.isLt.le (f u) = pref ∧ f u i = b

/-- Keyed family of finite-randomness classical samplers over key space `Θ`. -/
structure KeyedClassicalSampler (Θ : Type*) (r n : ℕ) where
  /-- Prior distribution over instance keys `θ`. -/
  prior : PMF Θ
  /-- Classical sampling circuit/function mapping `(θ, randomCoins)` to an `n`-bit output. -/
  eval : Θ → (Fin r → ZMod 2) → BitString n

/-- Convert a `KeyedClassicalSampler` into a `SamplingFamily` from `SamplingOWPuzzCore`. -/
@[expose] noncomputable def KeyedClassicalSampler.toSamplingFamily {Θ : Type*} {r n : ℕ}
    (C : KeyedClassicalSampler Θ r n) : SamplingFamily Θ n where
  prior := C.prior
  sample θ := classicalSamplerDist (C.eval θ)

/-- Asymptotic family of finite-randomness classical samplers. -/
structure ClassicalSamplerEnsemble where
  /-- Instance key type at security parameter `lam`. -/
  Key : ℕ → Type
  /-- Finiteness of the key space at each `lam`. -/
  fintypeKey : ∀ lam, Fintype (Key lam)
  /-- Randomness length `r(lam)` at security parameter `lam`. -/
  randLen : ℕ → ℕ
  /-- Output bit-length `n(lam)` at security parameter `lam`. -/
  outLen : ℕ → ℕ
  /-- Output length is strictly positive at every `lam`. -/
  outLen_pos : ∀ lam, 0 < outLen lam
  /-- Keyed classical sampler at security parameter `lam`. -/
  family : ∀ lam, KeyedClassicalSampler (Key lam) (randLen lam) (outLen lam)

attribute [instance] ClassicalSamplerEnsemble.fintypeKey

/-- Convert a `ClassicalSamplerEnsemble` into a `SamplingEnsemble`. -/
@[expose] noncomputable def ClassicalSamplerEnsemble.toSamplingEnsemble
    (C : ClassicalSamplerEnsemble) : SamplingEnsemble where
  Key := C.Key
  fintypeKey := C.fintypeKey
  outLen := C.outLen
  outLen_pos := C.outLen_pos
  family lam := (C.family lam).toSamplingFamily

/-- Ratio `c1 / (c0 + c1)` clamped to `unitInterval` (defaulting to `1 / 2` when `c0 + c1 = 0`). -/
@[expose] noncomputable def ratioToUnitInterval (c0 c1 : ℕ) : Set.Icc (0 : ℝ) 1 :=
  if h : 0 < c0 + c1 then
    ⟨(c1 : ℝ) / ((c0 : ℝ) + (c1 : ℝ)),
      div_nonneg (Nat.cast_nonneg c1) (by positivity),
      (div_le_one (by exact_mod_cast h)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) c0])⟩
  else
    ⟨1 / 2, by norm_num, by norm_num⟩

/-- Probability-level pairwise-independent approximate-counting conditional bit sampler for a
finite-randomness classical sampler `f`: draws independent affine-hash seeds, evaluates
`ApproximateCounting.relativeHashEstimate` on the finite fibers `prefixBitFiber f i pref false`
and `prefixBitFiber f i pref true`, and outputs `PMF.coin (ratioToUnitInterval c0 c1)`. This is a
`PMF`-level step (after [Stockmeyer1983]) without an oracle-machine or `FBPP^{NP}` query model
(#12301). -/
@[expose] noncomputable def approxCountCondBitSampler {r n : ℕ}
    (f : (Fin r → ZMod 2) → BitString n) (i : Fin n) (pref : BitString i.val)
    (p t : ℕ) : PMF Bool :=
  let Seed := ∀ j : Fin (7 * p * r + 1), Fin (2 * (6 * (7 * p * r + 1 + t))) →
    Matrix (Fin j) (Fin (7 * p) × Fin r) (ZMod 2) × (Fin j → ZMod 2)
  (PMF.uniformOfFintype Seed).bind fun ω0 =>
    (PMF.uniformOfFintype Seed).bind fun ω1 =>
      let c0 := ApproximateCounting.relativeHashEstimate
        (fun _ A x => affineHash A (Function.uncurry x)) (fun _ => 0)
        (prefixBitFiber f i pref false) ω0
      let c1 := ApproximateCounting.relativeHashEstimate
        (fun _ A x => affineHash A (Function.uncurry x)) (fun _ => 0)
        (prefixBitFiber f i pref true) ω1
      PMF.coin (ratioToUnitInterval c0 c1)

/-- Probability-level approximate-counting prefix inverter for a `KeyedClassicalSampler Θ r n`. -/
@[expose] noncomputable def approxCountPrefixInverter {Θ : Type*} {r n : ℕ}
    (C : KeyedClassicalSampler Θ r n) (p t : ℕ) : KeyedPrefixPuzzle Θ n → PMF Bool :=
  fun q => approxCountCondBitSampler (C.eval q.key) q.idx q.pref p t

private theorem condBitDist_classicalSamplerDist_true {r n : ℕ}
    (f : (Fin r → ZMod 2) → BitString n) (i : Fin n) (pref : BitString i.val)
    (hsupp : pref ∈ (prefixDist (classicalSamplerDist f) i.isLt.le).support) :
    (condBitDist (classicalSamplerDist f) i pref true).toReal =
      (#(prefixBitFiber f i pref true) : ℝ) /
        ((#(prefixBitFiber f i pref false) : ℝ) + (#(prefixBitFiber f i pref true) : ℝ)) := by
  have hfst : (prefixBitJoint (classicalSamplerDist f) i).map Prod.fst =
      prefixDist (classicalSamplerDist f) i.isLt.le := by
    rw [prefixBitJoint, prefixDist, PMF.map_comp]; rfl
  have hsupp' : pref ∈ ((prefixBitJoint (classicalSamplerDist f) i).map Prod.fst).support := by
    rwa [hfst]
  rw [condBitDist, PMF.conditionalSnd_apply _ _ hsupp', hfst, ENNReal.toReal_div]
  have hjoint_b : ∀ b : Bool,
      ((prefixBitJoint (classicalSamplerDist f) i) (pref, b)).toReal =
        (#(prefixBitFiber f i pref b) : ℝ) / ((2 : ℝ) ^ r) := by
    intro b
    rw [prefixBitJoint, classicalSamplerDist, PMF.map_comp, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp]
    have hcard : (Fintype.card (Fin r → ZMod 2) : ℝ) = (2 : ℝ) ^ r := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    trans ∑ _u ∈ prefixBitFiber f i pref b, ((2 : ℝ) ^ r)⁻¹
    · rw [prefixBitFiber, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : ((pref, b) = ((fun y => (bitPrefix i.isLt.le y, y i)) ∘ f) u) ↔
          (bitPrefix i.isLt.le (f u) = pref ∧ f u i = b) := by
        simp only [Function.comp_apply, Prod.mk.injEq, eq_comm]
      by_cases h : bitPrefix i.isLt.le (f u) = pref ∧ f u i = b
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, hcard]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, ENNReal.toReal_zero]
    · rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hpref :
      ((prefixDist (classicalSamplerDist f) i.isLt.le) pref).toReal =
        ((#(prefixBitFiber f i pref false) : ℝ) + (#(prefixBitFiber f i pref true) : ℝ)) /
          ((2 : ℝ) ^ r) := by
    rw [← hfst, PMF.map_fst_apply, tsum_bool, ENNReal.toReal_add (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _), hjoint_b false, hjoint_b true, ← add_div]
  rw [hjoint_b true, hpref]
  have h2ne : ((2 : ℝ) ^ r) ≠ 0 := by positivity
  field_simp [h2ne]

private theorem ratio_approx_err_le {c0 c1 e0 e1 p : ℕ} (hp : 0 < p) (hc : 0 < c0 + c1)
    (h0lo : c0 ≤ e0) (h0hi : p * e0 ≤ (p + 1) * c0)
    (h1lo : c1 ≤ e1) (h1hi : p * e1 ≤ (p + 1) * c1) :
    |(e1 : ℝ) / ((e0 : ℝ) + (e1 : ℝ)) - (c1 : ℝ) / ((c0 : ℝ) + (c1 : ℝ))| ≤
      1 / (4 * (p : ℝ)) := by
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hcpos : (0 : ℝ) < (c0 : ℝ) + (c1 : ℝ) := by exact_mod_cast hc
  have hepos : (0 : ℝ) < (e0 : ℝ) + (e1 : ℝ) := by
    have : c0 + c1 ≤ e0 + e1 := Nat.add_le_add h0lo h1lo; exact_mod_cast (lt_of_lt_of_le hc this)
  have h0loR : (c0 : ℝ) ≤ (e0 : ℝ) := Nat.cast_le.mpr h0lo
  have h1loR : (c1 : ℝ) ≤ (e1 : ℝ) := Nat.cast_le.mpr h1lo
  have h0hiR : (p : ℝ) * (e0 : ℝ) ≤ ((p : ℝ) + 1) * (c0 : ℝ) := by exact_mod_cast h0hi
  have h1hiR : (p : ℝ) * (e1 : ℝ) ≤ ((p : ℝ) + 1) * (c1 : ℝ) := by exact_mod_cast h1hi
  have hdiff : (e1 : ℝ) / ((e0 : ℝ) + (e1 : ℝ)) - (c1 : ℝ) / ((c0 : ℝ) + (c1 : ℝ)) =
      ((e1 : ℝ) * (c0 : ℝ) - (c1 : ℝ) * (e0 : ℝ)) /
        (((e0 : ℝ) + (e1 : ℝ)) * ((c0 : ℝ) + (c1 : ℝ))) := by
    field_simp [hepos.ne', hcpos.ne']; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hepos hcpos),
    div_le_div_iff₀ (mul_pos hepos hcpos) (by positivity), one_mul]
  have hnum : (p : ℝ) * |(e1 : ℝ) * (c0 : ℝ) - (c1 : ℝ) * (e0 : ℝ)| ≤ (c0 : ℝ) * (c1 : ℝ) := by
    rw [← abs_of_pos hppos, ← abs_mul, abs_le]
    have hmul0 : (p : ℝ) * ((e1 : ℝ) * (c0 : ℝ)) ≤ ((p : ℝ) + 1) * ((c1 : ℝ) * (c0 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right h1hiR (Nat.cast_nonneg c0); linarith
    have hmul1 : (p : ℝ) * ((c1 : ℝ) * (e0 : ℝ)) ≤ ((p : ℝ) + 1) * ((c1 : ℝ) * (c0 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h0hiR (Nat.cast_nonneg c1); linarith
    have hlo0 : (p : ℝ) * ((c1 : ℝ) * (c0 : ℝ)) ≤ (p : ℝ) * ((e1 : ℝ) * (c0 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1loR (Nat.cast_nonneg c0)) hppos.le
    have hlo1 : (p : ℝ) * ((c1 : ℝ) * (c0 : ℝ)) ≤ (p : ℝ) * ((c1 : ℝ) * (e0 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0loR (Nat.cast_nonneg c1)) hppos.le
    constructor <;> linarith
  have hamgm : 4 * ((c0 : ℝ) * (c1 : ℝ)) ≤ ((e0 : ℝ) + (e1 : ℝ)) * ((c0 : ℝ) + (c1 : ℝ)) := by
    nlinarith [sq_nonneg ((c0 : ℝ) - (c1 : ℝ))]
  nlinarith

private theorem dens_complement_toReal_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] {q : ℚ≥0} (hq : 1 - q ≤ dens {ω : Ω | P ω}) :
    ((PMF.uniformOfFintype Ω).toOuterMeasure {ω | ¬ P ω}).toReal ≤ (q : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdens_compl : dens {ω : Ω | ¬ P ω} ≤ q := by
    have hsum := dens_filter_add_dens_filter_not_eq_dens (s := (Finset.univ : Finset Ω)) P
    rw [dens_univ] at hsum
    have hq' : 1 ≤ dens {ω : Ω | P ω} + q := tsub_le_iff_right.mp hq
    exact le_of_add_le_add_left (hsum.trans_le hq')
  have hreal : ((#{ω : Ω | ¬ P ω} : ℝ) / (Fintype.card Ω : ℝ)) ≤ (q : ℝ) := by
    have hcast : ((dens {ω : Ω | ¬ P ω} : ℚ≥0) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hdens_compl
    rw [dens_eq_card_div_card] at hcast
    simpa only [NNRat.cast_div, NNRat.cast_natCast] using hcast
  rw [show ((PMF.uniformOfFintype Ω).toOuterMeasure {ω | ¬ P ω}).toReal =
      (#{ω : Ω | ¬ P ω} : ℝ) / (Fintype.card Ω : ℝ) by
    rw [PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype (fun ω => ¬ P ω),
      mul_div_cancel_left₀ _ hcard.ne']]
  exact hreal

private theorem prefixBitFiber_sum_pos {r n : ℕ}
    (f : (Fin r → ZMod 2) → BitString n) (i : Fin n) (pref : BitString i.val)
    (hsupp : pref ∈ (prefixDist (classicalSamplerDist f) i.isLt.le).support) :
    0 < #(prefixBitFiber f i pref false) + #(prefixBitFiber f i pref true) := by
  rw [PMF.mem_support_iff, prefixDist, classicalSamplerDist, PMF.map_comp, PMF.map_apply] at hsupp
  by_contra h0
  apply hsupp
  rw [tsum_eq_zero_iff]
  intro u
  by_cases heq : pref = bitPrefix i.isLt.le (f u)
  · cases hb : f u i
    · have : u ∈ prefixBitFiber f i pref false :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm, hb⟩
      exact absurd (Finset.card_pos.mpr ⟨u, this⟩) (by omega)
    · have : u ∈ prefixBitFiber f i pref true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm, hb⟩
      exact absurd (Finset.card_pos.mpr ⟨u, this⟩) (by omega)
  · simp only [Function.comp_apply, heq, ↓reduceIte]

private theorem approxCount_pointwise_coin_tv_le {r n p : ℕ} (hp : 0 < p)
    (f : (Fin r → ZMod 2) → BitString n) (i : Fin n) (pref : BitString i.val)
    (hsupp : pref ∈ (prefixDist (classicalSamplerDist f) i.isLt.le).support) (e0 e1 : ℕ) :
    let S0 := prefixBitFiber f i pref false
    let S1 := prefixBitFiber f i pref true
    let g0 := #S0 ≤ e0 ∧ p * e0 ≤ (p + 1) * #S0
    let g1 := #S1 ≤ e1 ∧ p * e1 ≤ (p + 1) * #S1
    dist (condBitDist (classicalSamplerDist f) i pref) (PMF.coin (ratioToUnitInterval e0 e1)) ≤
      1 / (4 * (p : ℝ)) + (if ¬ g0 then (1 : ℝ) else 0) + (if ¬ g1 then (1 : ℝ) else 0) := by
  intro S0 S1 g0 g1
  have hc_pos : 0 < #S0 + #S1 := prefixBitFiber_sum_pos f i pref hsupp
  by_cases h0 : g0
  · by_cases h1 : g1
    · simp only [h0, h1, not_true_eq_false, ↓reduceIte, add_zero]
      rw [PMF.dist_bool, condBitDist_classicalSamplerDist_true f i pref hsupp,
        PMF.coin_apply_toReal]
      have he_pos : 0 < e0 + e1 := lt_of_lt_of_le hc_pos (Nat.add_le_add h0.1 h1.1)
      simp only [↓reduceIte, ratioToUnitInterval, dite_eq_left he_pos]
      rw [abs_sub_comm]
      exact ratio_approx_err_le hp hc_pos h0.1 h0.2 h1.1 h1.2
    · simp only [h0, h1, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]
      linarith [PMF.dist_le_one (condBitDist (classicalSamplerDist f) i pref)
        (PMF.coin (ratioToUnitInterval e0 e1)), show (0 : ℝ) ≤ 1 / (4 * (p : ℝ)) by positivity]
  · simp only [h0, not_false_eq_true, ↓reduceIte]
    have hnn : (0 : ℝ) ≤ if ¬ g1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    linarith [PMF.dist_le_one (condBitDist (classicalSamplerDist f) i pref)
      (PMF.coin (ratioToUnitInterval e0 e1)), show (0 : ℝ) ≤ 1 / (4 * (p : ℝ)) by positivity]

/-- Intermediate probability-level step (after [Stockmeyer1983], without an oracle-machine model;
tracked in #12301): for any finite-randomness classical sampler `f : (Fin r → ZMod 2) → BitString
n`, supported prefix `(i, pref)`, precision `p ≥ 1`, and amplification `t : ℕ`,
`approxCountCondBitSampler f i pref p t` approximates `condBitDist (classicalSamplerDist f) i pref`
within TV distance `1 / (4 * p) + 2 / 2^t`. -/
theorem pairwiseHash_approxCount_condBit_tv_le {r n p t : ℕ} (hp : 0 < p)
    (f : (Fin r → ZMod 2) → BitString n) (i : Fin n) (pref : BitString i.val)
    (hsupp : pref ∈ (prefixDist (classicalSamplerDist f) i.isLt.le).support) :
    dist (condBitDist (classicalSamplerDist f) i pref) (approxCountCondBitSampler f i pref p t) ≤
      1 / (4 * (p : ℝ)) + 2 / ((2 : ℝ) ^ t) := by
  let Seed := ∀ j : Fin (7 * p * r + 1), Fin (2 * (6 * (7 * p * r + 1 + t))) →
    Matrix (Fin j) (Fin (7 * p) × Fin r) (ZMod 2) × (Fin j → ZMod 2)
  let S0 := prefixBitFiber f i pref false
  let S1 := prefixBitFiber f i pref true
  let est : Finset (Fin r → ZMod 2) → Seed → ℕ := fun S ω =>
    ApproximateCounting.relativeHashEstimate (fun _ A x => affineHash A (Function.uncurry x))
      (fun _ => 0) S ω
  let good0 : Seed → Prop := fun ω => #S0 ≤ est S0 ω ∧ p * est S0 ω ≤ (p + 1) * #S0
  let good1 : Seed → Prop := fun ω => #S1 ≤ est S1 ω ∧ p * est S1 ω ≤ (p + 1) * #S1
  have hbad0 : ((PMF.uniformOfFintype Seed).toOuterMeasure {ω | ¬ good0 ω}).toReal ≤
      ((2 : ℝ) ^ t)⁻¹ := by
    have h := ApproximateCounting.one_sub_inv_two_pow_le_dens_filter_affineRelativeHashEstimate
      hp.ne' t S0
    simpa only [NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_ofNat] using
      dens_complement_toReal_le good0 h
  have hbad1 : ((PMF.uniformOfFintype Seed).toOuterMeasure {ω | ¬ good1 ω}).toReal ≤
      ((2 : ℝ) ^ t)⁻¹ := by
    have h := ApproximateCounting.one_sub_inv_two_pow_le_dens_filter_affineRelativeHashEstimate
      hp.ne' t S1
    simpa only [NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_ofNat] using
      dens_complement_toReal_le good1 h
  rw [dist_comm, approxCountCondBitSampler]
  refine (PMF.dist_bind_left_le (PMF.uniformOfFintype Seed) _ _).trans ?_
  calc ∑ ω0 : Seed, ((PMF.uniformOfFintype Seed) ω0).toReal * _
      ≤ ∑ ω0 : Seed, ((PMF.uniformOfFintype Seed) ω0).toReal *
          ∑ ω1 : Seed, ((PMF.uniformOfFintype Seed) ω1).toReal *
            (1 / (4 * (p : ℝ)) + (if ¬ good0 ω0 then (1 : ℝ) else 0) +
              (if ¬ good1 ω1 then (1 : ℝ) else 0)) := by
        refine Finset.sum_le_sum fun ω0 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        refine (PMF.dist_bind_left_le (PMF.uniformOfFintype Seed) _ _).trans
          (Finset.sum_le_sum fun ω1 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
        rw [dist_comm]
        exact approxCount_pointwise_coin_tv_le hp f i pref hsupp (est S0 ω0) (est S1 ω1)
    _ = 1 / (4 * (p : ℝ)) +
          ((PMF.uniformOfFintype Seed).toOuterMeasure {ω | ¬ good0 ω}).toReal +
          ((PMF.uniformOfFintype Seed).toOuterMeasure {ω | ¬ good1 ω}).toReal := by
        have hinner : ∀ ω0 : Seed,
            (∑ ω1 : Seed, ((PMF.uniformOfFintype Seed) ω1).toReal *
              (1 / (4 * (p : ℝ)) + (if ¬ good0 ω0 then (1 : ℝ) else 0) +
                (if ¬ good1 ω1 then (1 : ℝ) else 0))) =
            1 / (4 * (p : ℝ)) + (if ¬ good0 ω0 then (1 : ℝ) else 0) +
              ((PMF.uniformOfFintype Seed).toOuterMeasure {ω | ¬ good1 ω}).toReal := fun ω0 => by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
          congr 1; rw [PMF.toOuterMeasure_apply_toReal]
          exact Finset.sum_congr rfl fun ω1 _ => by
            simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
        simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
        congr 1; congr 1; rw [PMF.toOuterMeasure_apply_toReal]
        exact Finset.sum_congr rfl fun ω0 _ => by
          simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
    _ ≤ 1 / (4 * (p : ℝ)) + 2 / ((2 : ℝ) ^ t) := by
        have h2 : 2 / ((2 : ℝ) ^ t) = 2 * ((2 : ℝ) ^ t)⁻¹ := div_eq_mul_inv _ _
        linarith

/-- Intermediate probability-level step (after [Stockmeyer1983], without an oracle-machine or
`FBPP^{NP}` query-count wrapper; tracked in #12301): for any keyed finite-randomness classical
sampler `C : KeyedClassicalSampler Θ r n` (`n ≥ 1`), precision `p ≥ 1`, and amplification `t : ℕ`,
the `relativeHashEstimate`-based conditional bit sampler `approxCountPrefixInverter C p t` achieves
expected conditional TV error at most `1 / (4 * p) + 2 / 2^t`. -/
theorem pairwiseHash_approxCount_conditionalSampler {Θ : Type*} [Fintype Θ] {r n p t : ℕ}
    (hn : 0 < n) (hp : 0 < p) (C : KeyedClassicalSampler Θ r n) :
    prefixInverterTVError C.toSamplingFamily hn (approxCountPrefixInverter C p t) ≤
      1 / (4 * (p : ℝ)) + 2 / ((2 : ℝ) ^ t) := by
  have hsum := sum_coord_dist_eq_mul_prefixInverterTVError C.toSamplingFamily hn
    (approxCountPrefixInverter C p t)
  have hle :
      (∑ θ : Θ, (C.toSamplingFamily.prior θ).toReal *
        ∑ x : BitString n, (C.toSamplingFamily.sample θ x).toReal *
          ∑ i : Fin n, dist (condBitDist (C.toSamplingFamily.sample θ) i (bitPrefix i.isLt.le x))
            (approxCountPrefixInverter C p t ⟨θ, i, bitPrefix i.isLt.le x⟩)) ≤
      (n : ℝ) * (1 / (4 * (p : ℝ)) + 2 / ((2 : ℝ) ^ t)) := by
    calc _ ≤ ∑ θ : Θ, (C.toSamplingFamily.prior θ).toReal *
            ∑ x : BitString n, (C.toSamplingFamily.sample θ x).toReal *
              ((n : ℝ) * (1 / (4 * (p : ℝ)) + 2 / ((2 : ℝ) ^ t))) := by
          refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ => ?_) ENNReal.toReal_nonneg
          by_cases hx : x ∈ (classicalSamplerDist (C.eval θ)).support
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            calc ∑ i : Fin n, _ ≤ ∑ _i : Fin n, (1 / (4 * (p : ℝ)) + 2 / ((2 : ℝ) ^ t)) :=
                  Finset.sum_le_sum fun i _ =>
                    pairwiseHash_approxCount_condBit_tv_le hp (C.eval θ) i
                      (bitPrefix i.isLt.le x)
                      ((PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩)
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          · change (classicalSamplerDist (C.eval θ) x).toReal * _ ≤
              (classicalSamplerDist (C.eval θ) x).toReal * _
            rw [(PMF.apply_eq_zero_iff (classicalSamplerDist (C.eval θ)) x).mpr hx,
              ENNReal.toReal_zero, zero_mul, zero_mul]
      _ = (n : ℝ) * (1 / (4 * (p : ℝ)) + 2 / ((2 : ℝ) ^ t)) := by
          simp_rw [← Finset.sum_mul, PMF.sum_toReal, one_mul, ← Finset.sum_mul, PMF.sum_toReal,
            one_mul]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [hsum] at hle
  exact le_of_mul_le_mul_left hle hnpos

/-- Intermediate probability-level step (after [Stockmeyer1983], without an oracle-machine or
`FBPP^{NP}` query-count wrapper; tracked in #12301): for every `ClassicalSamplerEnsemble` `C`,
target inverse-polynomial exponent `d : ℕ`, and security parameter `lam : ℕ`, instantiating
`approxCountPrefixInverter` at precision `(lam + 1) ^ d` and amplification `d * (lam + 1) + 3`
yields expected conditional TV error at most `1 / (2 * (lam + 1) ^ d)`. -/
theorem approxCountPrefixInverter_tv_le_inv_pow (C : ClassicalSamplerEnsemble) (d lam : ℕ) :
    prefixInverterTVError (C.toSamplingEnsemble.family lam) (C.outLen_pos lam)
      (approxCountPrefixInverter (C.family lam) ((lam + 1) ^ d) (d * (lam + 1) + 3)) ≤
      1 / (2 * ((lam + 1 : ℝ) ^ d)) := by
  have hp : 0 < (lam + 1) ^ d := by positivity
  have htv := pairwiseHash_approxCount_conditionalSampler (t := d * (lam + 1) + 3)
    (C.outLen_pos lam) hp (C.family lam)
  have hpow2 : 8 * (lam + 1 : ℝ) ^ d ≤ (2 : ℝ) ^ (d * (lam + 1) + 3) := by
    have hbase : (lam + 1 : ℕ) ≤ 2 ^ (lam + 1) := Nat.lt_two_pow_self.le
    have hd : (lam + 1) ^ d ≤ (2 ^ (lam + 1)) ^ d := Nat.pow_le_pow_left hbase d
    have hmul : 8 * (lam + 1) ^ d ≤ 2 ^ (d * (lam + 1) + 3) := by
      rw [pow_add, mul_comm d (lam + 1), pow_mul]; norm_num; linarith
    exact_mod_cast hmul
  have h2term : 2 / ((2 : ℝ) ^ (d * (lam + 1) + 3)) ≤ 1 / (4 * ((lam + 1 : ℝ) ^ d)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hcast : (((lam + 1) ^ d : ℕ) : ℝ) = (lam + 1 : ℝ) ^ d := by push_cast; ring
  have hadd : 1 / (4 * ((lam + 1 : ℝ) ^ d)) + 1 / (4 * ((lam + 1 : ℝ) ^ d)) =
      1 / (2 * ((lam + 1 : ℝ) ^ d)) := by
    field_simp [show ((lam + 1 : ℝ) ^ d) ≠ 0 by positivity]; ring
  change prefixInverterTVError (C.family lam).toSamplingFamily (C.outLen_pos lam)
    (approxCountPrefixInverter (C.family lam) ((lam + 1) ^ d) (d * (lam + 1) + 3)) ≤ _
  rw [hcast] at htv
  linarith

end

end Cslib.Crypto.Quantum.Microcrypt
