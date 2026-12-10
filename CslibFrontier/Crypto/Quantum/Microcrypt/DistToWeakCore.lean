/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.BitString.LinearHash
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Product

import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.EntropyExtraction
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ConditionalBool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.ProductConditioning
import CslibFrontier.Probability.ProductConditioning.SideInformation
import CslibFrontier.Probability.SmallBias.AlmostIndependent
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Algebra.Order.Chebyshev

/-!
# Probability-Level `DistOWPuzz ⇒ Weak OWPuzz` Fixed-`k` Reduction Step

This module formalizes an intermediate probability-level, black-box reduction step over finite `PMF`
distributions and unbounded `PMF` maps, turning any 1-bit distributional puzzle sampler
`S : PMF (P × Bool)` into a hashed weak one-way puzzle. It does **not** instantiate uniform
`BQP`/`QPT` machine classes or runtime/efficiency certificates (and is therefore not the cited
complexity-theoretic theorem of [ChungGoldinGray2024] §10.2 Theorem 33, which builds strong
one-way puzzles from QPT distributional one-way puzzles via KL hardness and security amplification;
lifting these probability-level steps to uniform machine classes is tracked in #12301).

Given `S : PMF (P × Bool)`, taking `m` i.i.d. copies `(p⃗, a⃗)` and revealing a 2-universal linear
hash `h_k(a⃗)` at uniform length `k ∈ {0, …, kMax}` produces a weak one-way puzzle
(`Cslib.Crypto.Quantum.Microcrypt.hashWeakOWPuzz`, inspired by [ImpagliazzoLuby1989]) whose
unbounded verifier checks hash consistency and conditional-surprisal typicality
(`Cslib.Crypto.Quantum.Microcrypt.IsTypicalAnswer`). The fixed-`k` black-box step
(`Cslib.Crypto.Quantum.Microcrypt.distOWPuzz_to_weakOWPuzz_fixedK`) converts any weak-puzzle
breaker `B` into a distributional inverter via conditioned KL divergence
(`Cslib.Probability.PMF.sum_mul_log_div_le_log_of_le`), product-reference KL superadditivity and
coordinatewise Pinsker (`Cslib.Probability.PMF.sum_sq_dist_map_le`), and the leftover hash lemma.

## Main definitions

* `Cslib.Crypto.Quantum.Microcrypt.distInverterTVError`,
  `Cslib.Crypto.Quantum.Microcrypt.OneWayPuzzle`,
  `Cslib.Crypto.Quantum.Microcrypt.puzzleCompletenessError`,
  `Cslib.Crypto.Quantum.Microcrypt.puzzleFailProb`: distributional and weak one-way puzzle
  interfaces and error metrics.
* `Cslib.Crypto.Quantum.Microcrypt.IsTypicalAnswer`,
  `Cslib.Crypto.Quantum.Microcrypt.HashPuzzle`,
  `Cslib.Crypto.Quantum.Microcrypt.prefixLinearHash`,
  `Cslib.Crypto.Quantum.Microcrypt.hashPuzzleSampler`,
  `Cslib.Crypto.Quantum.Microcrypt.hashPuzzleVer`,
  `Cslib.Crypto.Quantum.Microcrypt.hashWeakOWPuzz`,
  `Cslib.Crypto.Quantum.Microcrypt.hashPuzzleFailAt`: 2-universal linear hash weak one-way
  puzzle construction and level-`k` failure probability.
* `Cslib.Crypto.Quantum.Microcrypt.fixedKInverter`: explicit fixed-`k` black-box distributional
  inverter making zero calls to `Ver`.

## Main results

* `Cslib.Crypto.Quantum.Microcrypt.hashWeakOWPuzz_completeness_le`,
  `Cslib.Crypto.Quantum.Microcrypt.hashPuzzleFailAt_le_mul_puzzleFailProb`: non-asymptotic
  completeness concentration bound and level-`k` failure-probability averaging bound.
* `Cslib.Crypto.Quantum.Microcrypt.distOWPuzz_to_weakOWPuzz_fixedK`: non-asymptotic fixed-`k`
  probability-level reduction step.

## References

* [K.-M. Chung, E. Goldin, M. Gray, *On Central Primitives for Quantum Cryptography with
  Classical Communication*][ChungGoldinGray2024], Section 4.1 (Definition 1) and Section 10.2
  (Definition 17, Theorem 33, `arXiv:2402.17715v2`).
* [R. Impagliazzo, M. Luby, *One-Way Functions are Essential for Complexity Based
  Cryptography*][ImpagliazzoLuby1989].
* [D. Khurana, K. Tomer, *Founding Quantum Cryptography on Quantum Advantage, or, Towards
  Cryptography from #P-Hardness*][KhuranaTomer2025].
-/

set_option autoImplicit false

open Finset
open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Quantum.Microcrypt

open Cslib Cslib.Probability

public section

/-! ### Section 1: Distributional and Weak One-Way Puzzle Interfaces -/

/-- Expected conditional total variation (statistical) error of a distributional inverter
`A : P → PMF Ans` against a puzzle sampler `S : PMF (P × Ans)`. -/
@[expose] noncomputable def distInverterTVError {P Ans : Type*} [Fintype P] [Fintype Ans]
    (S : PMF (P × Ans)) (A : P → PMF Ans) : ℝ :=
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

/-- Exact expectation formula for `distInverterTVError` over the puzzle marginal. -/
theorem distInverterTVError_eq_sum_dist {P Ans : Type*} [Fintype P] [Fintype Ans]
    (S : PMF (P × Ans)) (A : P → PMF Ans) :
    distInverterTVError S A =
      ∑ p : P, ((S.map Prod.fst) p).toReal * dist (PMF.conditionalSnd S p) (A p) := by
  simpa only [distInverterTVError, id_eq, show (fun z : P × Ans => (z.1, z.2)) = id from rfl,
    PMF.map_id] using PMF.dist_map_pair_bind_eq S id A

/-! ### Section 2: Rare-Bit Clipping, Surprisal Concentration, and Typical Sets -/

/-- Clipped conditional surprisal `min (-log₂ P(b | p)) (log₂ (1 / γ))`. -/
private noncomputable def clippedSurprisal {P : Type*} (S : PMF (P × Bool))
    (γ : ℝ) (p : P) (b : Bool) : ℝ :=
  min (PMF.surprisal (PMF.conditionalSnd S p) b) (Real.logb 2 γ⁻¹)

/-- Expected clipped conditional surprisal under `(p, b) ~ S`. -/
private noncomputable def clippedCondEntropy {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (γ : ℝ) : ℝ :=
  ∑ pa : P × Bool, (S pa).toReal * clippedSurprisal S γ pa.1 pa.2

/-- Product conditional answer distribution `P(a⃗ | p⃗) = ∏ j, P(a_j | p_j)`. -/
private noncomputable def condProd {P : Type*} {m : ℕ}
    (S : PMF (P × Bool)) (ps : Fin m → P) : PMF (BitString m) :=
  PMF.pi fun j : Fin m => PMF.conditionalSnd S (ps j)

/-- Clipped typical answer set `T_{p⃗}`: every coordinate bit has conditional probability `≥ γ`, and
total conditional surprisal stays within `Δ` of `m · H(a | p)`. -/
@[expose] def IsTypicalAnswer {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m : ℕ) (γ Δ : ℝ) (ps : Fin m → P) (as : BitString m) : Prop :=
  (∀ j : Fin m, γ ≤ (PMF.conditionalSnd S (ps j) (as j)).toReal) ∧
    |∑ j : Fin m, PMF.surprisal (PMF.conditionalSnd S (ps j)) (as j) -
      (m : ℝ) * PMF.conditionalEntropy S| ≤ Δ

private theorem mul_logb_inv_le_one {u : ℝ} (hu0 : 0 < u) :
    u * Real.logb 2 u⁻¹ ≤ 1 := by
  have hlog : Real.log (2 * u)⁻¹ ≤ (2 * u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hsplit : Real.log (2 * u)⁻¹ = Real.log u⁻¹ - Real.log 2 := by
    rw [mul_inv, Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have hmul : u * Real.log u⁻¹ ≤ 1 / 2 + u * (Real.log 2 - 1) := by
    have h1 : Real.log u⁻¹ ≤ (2 * u)⁻¹ - 1 + Real.log 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
    have hcancel : u * (2 * u)⁻¹ = 1 / 2 := by field_simp [hu0.ne']
    linarith [show u * ((2 * u)⁻¹ - 1 + Real.log 2) = u * (2 * u)⁻¹ + u * (Real.log 2 - 1) by ring]
  have hle_half : u * Real.log u⁻¹ ≤ 1 / 2 := by nlinarith [Real.log_two_lt_one]
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  rw [Real.logb, ← mul_div_assoc]
  exact (div_le_one (by linarith)).mpr (hle_half.trans hlog2_ge)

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
  split_ifs <;> linarith

/-- Clipped conditional entropy never exceeds true conditional entropy. -/
private theorem clippedCondEntropy_le_conditionalEntropy {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (γ : ℝ) :
    clippedCondEntropy S γ ≤ PMF.conditionalEntropy S := by
  rw [clippedCondEntropy, PMF.conditionalEntropy_eq_sum_surprisal]
  exact Finset.sum_le_sum fun pa _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) ENNReal.toReal_nonneg

/-- **Rare-bit clipping entropy loss:** clipping conditional surprisal at `log₂ (1 / γ)` reduces
conditional entropy by at most `γ` bits for every `0 < γ ≤ 1 / 2`. -/
private theorem conditionalEntropy_sub_clippedCondEntropy_le {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    PMF.conditionalEntropy S - clippedCondEntropy S γ ≤ γ := by
  rw [PMF.conditionalEntropy_eq_sum_surprisal, clippedCondEntropy, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hbind :
      (∑ pa : P × Bool, (S pa).toReal *
          (PMF.surprisal (PMF.conditionalSnd S pa.1) pa.2 - clippedSurprisal S γ pa.1 pa.2)) =
        ∑ p : P, ((S.map Prod.fst) p).toReal *
          ∑ b : Bool, (PMF.conditionalSnd S p b).toReal *
            (PMF.surprisal (PMF.conditionalSnd S p) b - clippedSurprisal S γ p b) := by
    nth_rewrite 1 [← PMF.bind_conditionalSnd S]
    simp only [PMF.sum_bind_mul, PMF.sum_map_mul]
  rw [hbind]
  calc ∑ p : P, ((S.map Prod.fst) p).toReal *
          ∑ b : Bool, (PMF.conditionalSnd S p b).toReal *
            (PMF.surprisal (PMF.conditionalSnd S p) b - clippedSurprisal S γ p b)
      ≤ ∑ p : P, ((S.map Prod.fst) p).toReal * γ :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (bool_clipped_surprisal_gap_le (PMF.conditionalSnd S p) hγ0 hγ1) ENNReal.toReal_nonneg
    _ = γ := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

/-- Every typical answer lies strictly in the support of `condProd S ps` whenever `γ > 0`. -/
private theorem typical_mem_support_condProd {P : Type*} [Fintype P] {S : PMF (P × Bool)}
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
private theorem typical_condProd_bounds {P : Type*} [Fintype P] {S : PMF (P × Bool)}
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
private theorem not_isTypicalAnswer_prob_le {P : Type*} [Fintype P] (S : PMF (P × Bool))
    {m : ℕ} {γ Δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hΔ : (m : ℝ) * γ ≤ Δ) :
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
    refine (PMF.toOuterMeasure_toReal_le_card_mul P_m Finset.univ
      (fun j : Fin m => {ω : Fin m → P × Bool | (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ})
      (E := badRare) (c := γ)
      (fun _ h => let ⟨j, hj⟩ := Set.mem_iUnion.mp h; ⟨j, Finset.mem_univ j, hj⟩)
      fun j _ => by
        have heq : P_m.toOuterMeasure
            {ω : Fin m → P × Bool | (PMF.conditionalSnd S (ω j).1 (ω j).2).toReal < γ} =
            S.toOuterMeasure {pa | (PMF.conditionalSnd S pa.1 pa.2).toReal < γ} := by
          rw [← PMF.pi_map_eval (fun _ : Fin m => S) j, PMF.toOuterMeasure_map_apply]
          rfl
        rw [heq]
        exact PMF.small_conditionalSnd_bool_le S hγ0.le hγ1).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin]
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

/-- **Completeness of `hashWeakOWPuzz`:** for `0 < m`, honest `(p⃗, a⃗)` always satisfies the hash
check, so completeness error equals the typicality failure probability. -/
theorem hashWeakOWPuzz_completeness_le {P : Type*} [Fintype P] (S : PMF (P × Bool))
    {m : ℕ} (hm : 0 < m) (kMax : ℕ) {γ Δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hΔ : (m : ℝ) * γ ≤ Δ) :
    puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ) ≤
      (m : ℝ) * γ +
        2 * Real.exp (-2 * (Δ - (m : ℝ) * γ) ^ 2 / ((m : ℝ) * (Real.logb 2 γ⁻¹) ^ 2)) := by
  let _ := hm
  rw [hashWeakOWPuzz_completeness_eq_not_typical]
  exact not_isTypicalAnswer_prob_le S hγ0 hγ1 hΔ

/-- Exact average decomposition of `puzzleFailProb` across uniform `k : Fin (kMax + 1)`. -/
private theorem puzzleFailProb_eq_avg_hashPuzzleFailAt {P : Type*} [Fintype P]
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


/-! ### Section 4: Conditioned KL, KL Superadditivity, Pinsker & Fixed-`k` Reduction -/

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
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  linarith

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
        PMF.bind_map_prodMk_apply Uk _ _]
      simp only [Uk, PMF.uniformOfFintype_apply, Cslib.BitString.card]
      ennreal_to_real
      push_cast
      rfl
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
    exact (PMF.mem_support_iff Jtilde (z, a')).mp hza <| by
      rw [PMF.filter_apply, Set.indicator_of_notMem (fun h : (z, a') ∈ Eacc => hnot h.2), zero_mul]
  have hdist_QQ : dist (Uk.bind fun z => B ⟨ps, k, rows, z⟩) Qtilde ≤ epsU := by
    rw [← hQ_eq]
    exact (PMF.dist_map_le J Jtilde Prod.snd).trans_eq (PMF.dist_filter J Eacc hacc_ex)
  refine ⟨Qtilde, hdist_QQ, fun a ha => typical_mem_support_condProd hγ0 (hsupp_T a ha), ?_⟩
  have h1sub : 0 < 1 - epsU := by linarith
  let c : ℝ := (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ))) * (1 - epsU)
  have hc : 0 < c := by positivity
  have hdom : ∀ a : BitString m, (Qtilde a).toReal ≤ (condProd S ps a).toReal / c := by
    intro a
    by_cases ha : a ∈ Qtilde.support
    · have hPa_lo := (typical_condProd_bounds hγ0 (hsupp_T a ha)).1
      refine (filtered_marginal_mass_le S γ Δ k B ps rows hacc_ex a).trans ?_
      rw [le_div_iff₀ hc]
      have hcancel : (2 : ℝ) ^ (-(k.val : ℝ)) / (1 - epsU) * c =
          (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ)) := by
        dsimp only [c]
        rw [show (2 : ℝ) ^ (-(k.val : ℝ)) / (1 - epsU) *
            ((2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ))) * (1 - epsU)) =
            (2 : ℝ) ^ (-(k.val : ℝ)) *
              (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ))) by
          field_simp [h1sub.ne']]
        rw [← Real.rpow_add two_pos]
        congr 1
        ring
      rw [hcancel]
      exact hPa_lo
    · rw [(PMF.apply_eq_zero_iff Qtilde a).mpr ha, ENNReal.toReal_zero]
      exact div_nonneg ENNReal.toReal_nonneg hc.le
  refine (PMF.sum_mul_log_div_le_log_of_le hc hdom).trans ?_
  have hlogc : Real.log (1 / c) =
      ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 +
        Real.log (1 - epsU)⁻¹ := by
    dsimp only [c]
    rw [one_div, mul_inv, Real.log_mul (by positivity) (inv_ne_zero h1sub.ne'),
      ← Real.rpow_neg two_pos.le, neg_neg, Real.log_rpow two_pos]
  rw [hlogc]
  have hlog2 := log_inv_one_sub_le_two_mul ENNReal.toReal_nonneg heps
  nlinarith [le_max_right (0 : ℝ) ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)),
    Real.log_nonneg one_le_two]

private theorem avg_coord_dist_le_sqrt_kl {m : ℕ} (hm : 0 < m)
    {Qtilde : PMF (BitString m)} {P : Fin m → PMF Bool}
    (hsupp : Qtilde.support ⊆ (PMF.pi P).support) {Bkl : ℝ}
    (hkl : (∑ a : BitString m,
      (Qtilde a).toReal * Real.log ((Qtilde a).toReal / (PMF.pi P a).toReal)) ≤ Bkl) :
    (m : ℝ)⁻¹ * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ≤
      Real.sqrt (Bkl / (2 * (m : ℝ))) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpinsk := (PMF.sum_sq_dist_map_le Qtilde P hsupp).trans
    (div_le_div_of_nonneg_right hkl zero_le_two)
  have hsq : (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ^ 2 ≤
      (m : ℝ) * ∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j) ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
        (f := fun j => dist (Qtilde.map fun a' => a' j) (P j))
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, inv_pow, le_div_iff₀ (by positivity)]
  have hrew : ((m : ℝ) ^ 2)⁻¹ * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ^ 2 *
      (2 * (m : ℝ)) =
      2 * ((m : ℝ)⁻¹ * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ^ 2) := by
    field_simp [hmpos.ne']
  rw [hrew]
  have hdiv : (m : ℝ)⁻¹ * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ^ 2 ≤
      ∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j) ^ 2 :=
    (inv_mul_le_iff₀ hmpos).mpr hsq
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
    let klTerm : ℝ := max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 /
      (2 * (m : ℝ))
    have hsplit_sqrt :
        Real.sqrt ((max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 +
            2 * epsU) / (2 * (m : ℝ))) ≤ Real.sqrt klTerm + Real.sqrt (epsU / (m : ℝ)) := by
      have heq : (max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 +
            2 * epsU) / (2 * (m : ℝ)) = klTerm + epsU / (m : ℝ) := by
        dsimp only [klTerm]
        field_simp [hmpos.ne']
      rw [heq]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ klTerm),
        Real.sq_sqrt (by positivity : 0 ≤ epsU / (m : ℝ)),
        Real.sqrt_nonneg klTerm, Real.sqrt_nonneg (epsU / (m : ℝ))]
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

/-- Leftover Hash Lemma bound on the distance between real hashed puzzles `(p⃗, rows, h_k(a⃗))` and
uniform-digest puzzles `(p⃗, rows, z)` (yielding `0` unconditionally at `k = 0`). -/
private theorem hashReal_dist_hashUnif_le {P : Type*} [Fintype P] (S : PMF (P × Bool))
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
  have hdiff := PMF.abs_sum_mul_sub_le_dist Dunif Dreal score
    (fun _ => ENNReal.toReal_nonneg) (fun _ => PMF.toOuterMeasure_toReal_le_one _ _)
  rw [dist_comm] at hdiff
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

/-- Intermediate probability-level step (after [ChungGoldinGray2024] and [ImpagliazzoLuby1989];
unbounded `PMF` maps with no uniform machine-class efficiency certificate yet, tracked in #12301):
for any `m ≥ 1`, `0 < γ`, hash length `k ≤ kMax`, and breaker `B`, the fixed-`k` black-box inverter
`fixedKInverter hm S k B` (which feeds uniform `z ~ U_k` and makes `0` calls to `Ver`) achieves
expected conditional TV error at most
`2 * ε̄_tot + √(ε̄_tot / m) + √(max 0 (m H̄ + Δ - k) * log 2 / (2 m))`,
where `ε̄_tot = hashPuzzleFailAt B k + δ_lhl(k)`. -/
theorem distOWPuzz_to_weakOWPuzz_fixedK {P : Type*} [Fintype P] {m kMax : ℕ}
    (hm : 0 < m) (S : PMF (P × Bool)) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (k : Fin (kMax + 1)) (B : HashPuzzle P m kMax → PMF (BitString m)) :
    let δtyp := puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ)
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
  have havg_epsU : (∑ pr, (pairLaw pr).toReal * epsU pr) ≤ εtot := by
    have h := avg_unifFail_le_realFail_add_lhl S m kMax (Δ := Δ) hγ0 k B
    rwa [← hashWeakOWPuzz_completeness_eq_not_typical S m kMax γ Δ] at h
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
    refine Real.le_sqrt_of_sq_le ?_
    have hjensen := PMF.sq_tsum_le_tsum_sq pairLaw
      (g := fun pr => Real.sqrt (epsU pr / (m : ℝ))) (fun _ => Real.sqrt_nonneg _)
      fun pr => Real.sqrt_le_one.mpr ((div_le_one (Nat.cast_pos.mpr hm)).mpr
        ((PMF.toOuterMeasure_toReal_le_one _ _).trans (by exact_mod_cast hm)))
    simp only [tsum_fintype] at hjensen
    have hsq : ∀ pr, Real.sqrt (epsU pr / (m : ℝ)) ^ 2 = epsU pr / (m : ℝ) := fun pr =>
      Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg m))
    simp_rw [hsq] at hjensen
    refine hjensen.trans ?_
    rw [show (∑ pr, (pairLaw pr).toReal * (epsU pr / (m : ℝ))) =
        (∑ pr, (pairLaw pr).toReal * epsU pr) / (m : ℝ) by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    exact div_le_div_of_nonneg_right havg_epsU (Nat.cast_nonneg m)
  linarith


end

end Cslib.Crypto.Quantum.Microcrypt
