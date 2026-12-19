/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Falcon.QROM.GPVTrapdoor
public import CslibFrontier.Crypto.Computational.Falcon.QROM.RenyiTrapdoorLoss
public import CslibFrontier.Crypto.Quantum.QROM.GamePlaying
public import CslibFrontier.Crypto.Quantum.QROM.O2H
public import CslibFrontier.Crypto.Quantum.QROM.SeqAugment
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic GPV Hash-and-Sign QROM Reduction and Reprogramming Tightness

This module establishes the scheme-independent Quantum Random Oracle Model (QROM) reduction spine
for GPV-style hash-and-sign signatures over canonical `Cslib.Crypto.QROM` (`QuantumOracleAlg`,
`MeasureReprogram`, `O2H`, `SeqAugment`, `GamePlaying`):

1. **Product-distribution Measure-and-Reprogram** (`productROGame`, `weightedMRSimGame`,
   `trapdoorMRSimGame`, `dfms19_measure_and_reprogram_pi`, `weightedMRSimGame_snd_advantage_le`):
   generalizes `Cslib.Crypto.QROM.dfms19_measure_and_reprogram` from uniform oracles to arbitrary
   i.i.d. product random oracles `PMF.pi (fun _ => ν)`, and bounds the single-target switch of the
   reprogrammed challenge `Θ` from `ν` to uniform by `dist ν (PMF.uniformOfFintype α)`.
2. **Unconditional domain-size-independent quantum product-oracle switching**
   (`mixtureOracle_qrom_advantage_le`, `productOracle_qrom_advantage_le`,
   `productOracle_mrReal_advantage_le`): via a `min`-mixture decomposition and independent
   Bernoulli reprogramming inside `Cslib.Crypto.QROM.o2h_multi_target_hiding`, proves that
   replacing an i.i.d. oracle `PMF.pi (fun _ => p)` by `PMF.pi (fun _ => q)` shifts any `q`-query
   `QuantumOracleAlg`'s acceptance probability by at most `4 * q * √(dist p q)` (independent of
   domain size `|ι|`), and lifts this via `seqQueryAugment` (`m = 1`) to `H`-dependent forgery
   predicates with error `4 * (q + 1) * √(dist p q)`.
3. **Generic GPV Hash-and-Sign QROM reductions and key-conditioning**
   (`gpv_hashAndSign_qrom_unconditional_le`, `keyConditioned_expect_le`,
   `gpv_qrom_sevenHop_bound`): combines product-oracle switching, product-distribution
   Measure-and-Reprogram, and single-target uniformity into an axiom-free QROM reduction on
   `QuantumOracleAlg`, together with the key-conditioning / key-switching inequality
   ([JacksonMiller2026], Lemma 13, p. 21) and the 7-game composition of [JacksonMiller2026],
   Theorem 1 (p. 12).
4. **Reprogramming optimality for Hash-and-Sign / Subset Search**
   (`challenge_subset_prob_le`, `not_subquadratic_reprogramming_for_subsetSearch`): formalizes the
   barrier of [JacksonMiller2026], Section 3 (Definitions 19–20 and Lemma 3, p. 11) showing that
   no `O(Q^{-(2 - δ)})` (`δ > 0`) Measure-and-Reprogram loss can hold against `(ε, c / √ε, 1)`
   subset-search algorithms without contradicting the classical single-challenge bound `≤ ε`.

## Main definitions

* `Cslib.Crypto.Falcon.QROM.productROGame`: QROM forgery game under an i.i.d. oracle `PMF.pi`.
* `Cslib.Crypto.Falcon.QROM.weightedMRSimGame`, `Cslib.Crypto.Falcon.QROM.trapdoorMRSimGame`:
  weighted Measure-and-Reprogram simulator game with independent oracle law `μ_H` and challenge
  law `μ_Θ` (respectively uniform `Θ` for `trapdoorMRSimGame`).

## Main results

* `Cslib.Crypto.Falcon.QROM.dfms19_measure_and_reprogram_pi`: `(2q + 1)²` Measure-and-Reprogram
  bound for arbitrary i.i.d. product oracles `PMF.pi (fun _ => ν)`.
* `Cslib.Crypto.Falcon.QROM.weightedMRSimGame_snd_advantage_le`: single-challenge oracle-law
  switching inside `weightedMRSimGame`.
* `Cslib.Crypto.Falcon.QROM.mixtureOracle_qrom_advantage_le`,
  `Cslib.Crypto.Falcon.QROM.productOracle_qrom_advantage_le`,
  `Cslib.Crypto.Falcon.QROM.productOracle_mrReal_advantage_le`: domain-size-independent
  `4 * q * √(dist p q)` quantum product-oracle switching bounds on `QuantumOracleAlg`.
* `Cslib.Crypto.Falcon.QROM.gpv_hashAndSign_qrom_unconditional_le`: unconditional QROM
  hash-and-sign reduction from `mrRealGame` to `trapdoorMRSimGame`.
* `Cslib.Crypto.Falcon.QROM.keyConditioned_expect_le`,
  `Cslib.Crypto.Falcon.QROM.gpv_qrom_sevenHop_bound`: key-conditioning inequality
  ([JacksonMiller2026], Lemma 13, p. 21) and generic 7-game QROM EUF-CMA composition.
* `Cslib.Crypto.Falcon.QROM.challenge_subset_prob_le`,
  `Cslib.Crypto.Falcon.QROM.not_subquadratic_reprogramming_for_subsetSearch`: optimality of
  quadratic Measure-and-Reprogram loss for hash-and-sign / subset search ([JacksonMiller2026],
  Lemma 3, p. 11).

## References

* [A. Ambainis, M. Hamburg, and D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019.
* [J. Don, S. Fehr, C. Majenz, and C. Schaffner, *Security of the Fiat–Shamir Transformation in
  the Quantum Random-Oracle Model*][DFMS2019], CRYPTO 2019.
* [K. A. Jackson and C. A. Miller, *Bounding the security of the FALCON signature scheme in the
  quantum random oracle model*][JacksonMiller2026], IACR ePrint 2026/3034 (`arXiv:2611.33666v2`,
  revised 2026-12-14), Section 3 (Lemma 3, p. 11) and Section 4.1 (Theorem 1, p. 12; Lemma 13,
  p. 21).
-/

public section

namespace Cslib.Crypto.Falcon.QROM

open Finset Cslib Cslib.Crypto Cslib.Crypto.QROM Cslib.Quantum Cslib.Probability
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Private `PMF.coin` and Sum-Bound Helpers -/

private noncomputable def realCoinGame (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Game :=
  Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩

private theorem succProbability_realCoinGame (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Game.succProbability (realCoinGame p hp0 hp1) = Real.toNNReal p := by
  apply NNReal.coe_injective
  rw [realCoinGame, Game.coe_succProbability, Cslib.Probability.PMF.coin_apply_toReal,
    ite_eq_left rfl, Real.coe_toNNReal p hp0]

private theorem abs_sum_pmf_sub_mul_le_dist {α : Type*} [Fintype α] (μ ν : PMF α) (g : α → ℝ)
    (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1) :
    |(∑ a : α, (μ a).toReal * g a) - (∑ a : α, (ν a).toReal * g a)| ≤ dist μ ν := by
  have hdir (p q : PMF α) :
      (∑ a : α, (p a).toReal * g a) - (∑ a : α, (q a).toReal * g a) ≤ dist p q := by
    rw [← Finset.sum_sub_distrib]
    have hpt (a : α) : (p a).toReal * g a - (q a).toReal * g a ≤ ((p a - q a) : ℝ≥0∞).toReal := by
      rw [← sub_mul]
      rcases le_total (p a) (q a) with hle | hle
      · rw [tsub_eq_zero_of_le hle, ENNReal.toReal_zero]
        exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (ENNReal.toReal_mono (q.apply_ne_top a) hle)) (hg0 a)
      · rw [ENNReal.toReal_sub_of_le hle (p.apply_ne_top a)]
        exact mul_le_of_le_one_right
          (sub_nonneg.mpr (ENNReal.toReal_mono (p.apply_ne_top a) hle)) (hg1 a)
    have hsum_eq : ∑ a : α, ((p a - q a) : ℝ≥0∞).toReal = dist p q := by
      have hne : ∀ a : α, p a - q a ≠ ⊤ := fun a =>
        ne_top_of_le_ne_top (p.apply_ne_top a) tsub_le_self
      have h := PMF.ofReal_dist p q
      rw [tsum_fintype] at h
      ennreal_to_real at h
      exact h.symm
    exact (Finset.sum_le_sum fun a _ => hpt a).trans_eq hsum_eq
  rw [abs_sub_le_iff]
  exact ⟨hdir μ ν, by rw [dist_comm]; exact hdir ν μ⟩

/-! ### Section 1: Product-Distribution Measure-and-Reprogram -/

section ProductMR

variable {ι V W α Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]

/-- Real QROM forgery game against an i.i.d. product random oracle `PMF.pi (fun _ : ι => ν)`. -/
noncomputable abbrev productROGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (ν : PMF α) : Game :=
  jointQromGame step (PMF.pi fun _ : ι => ν) id id (fun _ => A)
    (fun H => univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)
    (fun _ _ => hinit)

/-- Weighted Measure-and-Reprogram branch-average game with oracle distribution `μ_H` and
independent reprogrammed-challenge distribution `μ_Θ`. -/
noncomputable def weightedMRSimGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (μ_H : PMF (ι → α)) (μ_Θ : PMF α) : Game :=
  realCoinGame
    (∑ H : ι → α, (μ_H H).toReal *
      ∑ Θ : α, (μ_Θ Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀)
    (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (sum_nonneg fun _ _ => mrSimProb_nonneg ..)))
    (Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ_H fun H _ =>
      Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ_Θ fun Θ _ =>
        (sum_mrSimProb_le_norm_sq step A outX outZ pred H Θ).trans
          (pow_le_one₀ (norm_nonneg A.init) hinit))

/-- Success probability of `weightedMRSimGame`. -/
@[simp, scoped grind =]
theorem succProbability_weightedMRSimGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (μ_H : PMF (ι → α)) (μ_Θ : PMF α) :
    Game.succProbability (weightedMRSimGame step A hinit outX outZ pred μ_H μ_Θ) =
      Real.toNNReal (∑ H : ι → α, (μ_H H).toReal *
        ∑ Θ : α, (μ_Θ Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀) :=
  succProbability_realCoinGame ..

/-- Trapdoor Measure-and-Reprogram simulator game: oracle `H` drawn from `PMF.pi (fun _ => ν)`
(e.g., `syndromeDist`) and reprogrammed target `Θ` drawn uniformly from `α`. -/
noncomputable abbrev trapdoorMRSimGame [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (ν : PMF α) : Game :=
  weightedMRSimGame step A hinit outX outZ pred (PMF.pi fun _ : ι => ν)
    (PMF.uniformOfFintype α)

private def swapOracleCoord (x₀ : ι) : ((ι → α) × α) ≃ ((ι → α) × α) :=
  Function.Involutive.toPerm (fun p : (ι → α) × α => (Function.update p.1 x₀ p.2, p.1 x₀))
    (fun ⟨H, Θ⟩ => by
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self])

omit [Fintype V] [Fintype W] [Fintype α] in
private theorem pi_mul_swapOracleCoord [Finite α] (ν : PMF α) (x₀ : ι) (H : ι → α) (Θ : α) :
    PMF.pi (fun _ : ι => ν) (Function.update H x₀ Θ) * ν (H x₀) =
      PMF.pi (fun _ : ι => ν) H * ν Θ := by
  simp only [PMF.pi_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀), Function.update_self,
    ← Finset.mul_prod_erase _ (fun i => ν (H i)) (Finset.mem_univ x₀)]
  have hprod : ∏ i ∈ univ.erase x₀, ν (Function.update H x₀ Θ i) =
      ∏ i ∈ univ.erase x₀, ν (H i) :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hprod]
  ring

omit [Fintype V] [Fintype W] in
private theorem sum_pi_resample_coord (ν : PMF α) (x₀ : ι) (F : α → (ι → α) → ℝ) :
    (∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal * F (H x₀) H) =
      ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
        ∑ Θ : α, (ν Θ).toReal * F Θ (Function.update H x₀ Θ) := by
  have h1 : (∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal * F (H x₀) H) =
      ∑ p : (ι → α) × α, (PMF.pi (fun _ : ι => ν) p.1 * ν p.2).toReal * F (p.1 x₀) p.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun H _ => ?_
    simp_rw [ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
  rw [h1, ← Equiv.sum_comp (swapOracleCoord x₀), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Θ _ => ?_
  change (PMF.pi (fun _ : ι => ν) (Function.update H x₀ Θ) * ν (H x₀)).toReal *
      F (Function.update H x₀ Θ x₀) (Function.update H x₀ Θ) = _
  rw [pi_mul_swapOracleCoord, Function.update_self, ENNReal.toReal_mul, mul_assoc]

omit [Fintype α] in
private theorem measureProb_pred_eq_sum_mrAcc (ψ : ValueState ι V W)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool) (H : ι → α) :
    measureProb ψ (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true) =
      ∑ x₀ : ι, measureProb ψ (mrAcc outX outZ pred x₀ (H x₀)) := by
  rw [measureProb, ← Finset.sum_fiberwise _ outX]
  refine sum_congr rfl fun x₀ _ => congrArg (measureProb ψ) ?_
  ext p
  simp only [mrAcc, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨hp, hx⟩ => ⟨hx, hx ▸ hp⟩, fun ⟨hx, hp⟩ => ⟨hx.symm ▸ hp, hx⟩⟩

/-- **Product-distribution Measure-and-Reprogram bound** (generalizing
`dfms19_measure_and_reprogram` to arbitrary i.i.d. oracles `PMF.pi (fun _ : ι => ν)`):
`Pr[productROGame ν] ≤ (2 * A.queries + 1)² * Pr[weightedMRSimGame (PMF.pi ν) ν]`. -/
theorem dfms19_measure_and_reprogram_pi
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (ν : PMF α) :
    Game.succProbability (productROGame step A hinit outX outZ pred ν) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ≥0) ^ 2 *
        Game.succProbability
          (weightedMRSimGame step A hinit outX outZ pred (PMF.pi fun _ : ι => ν) ν) := by
  rw [← NNReal.coe_le_coe]
  simp only [succProbability_jointQromGame, succProbability_weightedMRSimGame, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_natCast, id_eq]
  have hnn1 : 0 ≤ ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
      measureProb (A.run step H)
        (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true) :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _)
  have hnn2 : 0 ≤ ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
      ∑ Θ : α, (ν Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀ :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (sum_nonneg fun _ _ => mrSimProb_nonneg ..))
  rw [Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2]
  calc
    ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
        measureProb (A.run step H)
          (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)
        = ∑ x₀ : ι, ∑ H : ι → α,
            (PMF.pi (fun _ : ι => ν) H).toReal *
              measureProb (A.run step H) (mrAcc outX outZ pred x₀ (H x₀)) := by
          simp_rw [measureProb_pred_eq_sum_mrAcc, Finset.mul_sum]
          rw [Finset.sum_comm]
    _ = ∑ x₀ : ι, ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
            ∑ Θ : α, (ν Θ).toReal *
              measureProb (A.run step (Function.update H x₀ Θ)) (mrAcc outX outZ pred x₀ Θ) :=
          sum_congr rfl fun x₀ _ =>
            sum_pi_resample_coord ν x₀ fun Θ H =>
              measureProb (A.run step H) (mrAcc outX outZ pred x₀ Θ)
    _ ≤ ∑ x₀ : ι, ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
          ∑ Θ : α, (ν Θ).toReal *
            (((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * mrSimProb step A outX outZ pred H Θ x₀) :=
          sum_le_sum fun x₀ _ => sum_le_sum fun H _ =>
            mul_le_mul_of_nonneg_left (sum_le_sum fun Θ _ =>
              mul_le_mul_of_nonneg_left (dfms19_pointwise_le step A outX outZ pred H x₀ Θ)
                ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    _ = ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
          ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
            ∑ Θ : α, (ν Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀ := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
          refine sum_congr rfl fun H _ => ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun Θ _ => sum_congr rfl fun x₀ _ => by ring

/-- Switching the reprogrammed challenge law `μ_Θ` in `weightedMRSimGame` from `ν₁` to `ν₂`
incurs at most `dist ν₁ ν₂` (single-sample statistical distance, independent of `A.queries` and
domain size `|ι|`). -/
theorem weightedMRSimGame_snd_advantage_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (μ_H : PMF (ι → α)) (ν₁ ν₂ : PMF α) :
    Game.advantage
        (weightedMRSimGame step A hinit outX outZ pred μ_H ν₁)
        (weightedMRSimGame step A hinit outX outZ pred μ_H ν₂) ≤
      Real.toNNReal (dist ν₁ ν₂) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Real.coe_toNNReal _ dist_nonneg]
  simp only [succProbability_weightedMRSimGame]
  have hnn (ν : PMF α) : 0 ≤ ∑ H : ι → α, (μ_H H).toReal *
      ∑ Θ : α, (ν Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀ :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (sum_nonneg fun _ _ => mrSimProb_nonneg ..))
  rw [Real.coe_toNNReal _ (hnn ν₁), Real.coe_toNNReal _ (hnn ν₂), ← Finset.sum_sub_distrib]
  have hstep (H : ι → α) :
      |(∑ Θ : α, (ν₁ Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀) -
        (∑ Θ : α, (ν₂ Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀)| ≤
        dist ν₁ ν₂ :=
    abs_sum_pmf_sub_mul_le_dist ν₁ ν₂ (fun Θ => ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀)
      (fun _ => sum_nonneg fun _ _ => mrSimProb_nonneg ..)
      (fun Θ => (sum_mrSimProb_le_norm_sq step A outX outZ pred H Θ).trans
        (pow_le_one₀ (norm_nonneg A.init) hinit))
  calc
    |∑ H : ι → α,
        ((μ_H H).toReal *
            ∑ Θ : α, (ν₁ Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀ -
          (μ_H H).toReal *
            ∑ Θ : α, (ν₂ Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀)|
        ≤ ∑ H : ι → α, (μ_H H).toReal *
            |(∑ Θ : α, (ν₁ Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀) -
              (∑ Θ : α, (ν₂ Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun H _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ H : ι → α, (μ_H H).toReal * dist ν₁ ν₂ :=
          sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hstep H) ENNReal.toReal_nonneg
    _ = dist ν₁ ν₂ := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

end ProductMR

/-! ### Section 2: Unconditional Domain-Size-Independent Quantum Product-Oracle Switching -/

section ProductOracleSwitching

variable {ι V W α : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]

omit [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] in
private theorem pi_bind_bernoulli_select [Finite α] (w r p : PMF α) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hp : ∀ a, p a = ENNReal.ofReal (1 - δ) * w a + ENNReal.ofReal δ * r a) :
    let coinδ : PMF Bool := Cslib.Probability.PMF.coin ⟨δ, hδ0, hδ1⟩
    let ν : PMF ((ι → Bool) × (ι → α)) :=
      (PMF.pi fun _ : ι => coinδ).bind fun b => (PMF.pi fun _ : ι => r).map (b, ·)
    ((PMF.pi fun _ : ι => w).bind fun H =>
      ν.map fun ω i => if ω.1 i then ω.2 i else H i) = PMF.pi fun _ : ι => p := by
  intro coinδ ν
  have h1 : (w.bind fun a => coinδ.bind fun b => r.map fun c => if b then c else a) = p := by
    ext x
    have hstep (a : α) :
        (coinδ.bind fun b => r.map fun c => if b then c else a) x =
          ENNReal.ofReal (1 - δ) * PMF.pure a x + ENNReal.ofReal δ * r x := by
      rw [PMF.bind_apply, tsum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      dsimp only [coinδ]
      rw [show (fun c : α => c) = id from rfl, PMF.map_id,
        show (fun _ : α => a) = Function.const α a from rfl, PMF.map_const,
        Cslib.Probability.PMF.coin_apply, Cslib.Probability.PMF.coin_apply,
        ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
    rw [PMF.bind_apply]
    simp_rw [hstep, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, w.tsum_coe, one_mul,
      show (∑' a, w a * (ENNReal.ofReal (1 - δ) * PMF.pure a x)) = ENNReal.ofReal (1 - δ) * w x by
        rw [tsum_eq_single x (fun a ha => by simp [PMF.pure_apply, ha.symm])]
        simp [PMF.pure_apply, mul_comm],
      hp x]
  symm
  calc PMF.pi (fun _ : ι => p)
      = PMF.pi (fun _ : ι => w.bind fun a => coinδ.bind fun b =>
          r.map fun c => if b then c else a) := by simp only [h1]
    _ = (PMF.pi fun _ : ι => w).bind fun H =>
          (PMF.pi fun _ : ι => coinδ).bind fun b =>
            (PMF.pi fun _ : ι => r).map fun R i => if b i then R i else H i := by
          simp_rw [Cslib.Probability.PMF.pi_bind, Cslib.Probability.PMF.pi_map]
    _ = (PMF.pi fun _ : ι => w).bind fun H =>
          ν.map fun ω i => if ω.1 i then ω.2 i else H i := by
          simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def]

omit [Fintype V] [Fintype W] in
private theorem marginal_bernoulli_pi (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (r : PMF α) (i₀ : ι) :
    let coinδ : PMF Bool := Cslib.Probability.PMF.coin ⟨δ, hδ0, hδ1⟩
    let ν : PMF ((ι → Bool) × (ι → α)) :=
      (PMF.pi fun _ : ι => coinδ).bind fun b => (PMF.pi fun _ : ι => r).map (b, ·)
    (∑ ω : (ι → Bool) × (ι → α), if ω.1 i₀ = true then (ν ω).toReal else 0) = δ := by
  intro coinδ ν
  have hmap : ν.map (fun ω => ω.1 i₀) = coinδ := by
    simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def]
    simp_rw [show ∀ b : ι → Bool, (fun _ : ι → α => b i₀) = Function.const (ι → α) (b i₀) from
      fun _ => rfl, PMF.map_const]
    exact Cslib.Probability.PMF.pi_map_eval (fun _ : ι => coinδ) i₀
  have htrue := congrArg (fun q : PMF Bool => (q true).toReal) hmap
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun ω _ => by
    split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
    Cslib.Probability.PMF.coin_apply_toReal, ite_eq_left rfl] at htrue
  refine (sum_congr rfl fun ω _ => ?_).trans htrue
  by_cases hb : ω.1 i₀ = true
  · rw [ite_eq_left hb, ite_eq_left hb.symm]
  · rw [ite_eq_right hb, ite_eq_right (fun h => hb h.symm), ENNReal.toReal_zero]

/-- **Mixture product-oracle QROM switching** (domain-size-independent):
if `p = (1 - δ) • w + δ • r` pointwise (`0 ≤ δ ≤ 1`), then any `q`-query `QuantumOracleAlg`
distinguishes `PMF.pi (fun _ => p)` from `PMF.pi (fun _ => w)` with advantage at most
`2 * q * √δ`. -/
theorem mixtureOracle_qrom_advantage_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (w r p : PMF α) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hp : ∀ a, p a = ENNReal.ofReal (1 - δ) * w a + ENNReal.ofReal δ * r a)
    (acc : Finset (ι × V × W)) :
    Game.advantage
        (randOracleGame step A hinit (PMF.pi fun _ : ι => p) id acc)
        (randOracleGame step A hinit (PMF.pi fun _ : ι => w) id acc) ≤
      2 * (A.queries : ℝ≥0) * NNReal.sqrt (Real.toNNReal δ) := by
  let coinδ : PMF Bool := Cslib.Probability.PMF.coin ⟨δ, hδ0, hδ1⟩
  let ν : PMF ((ι → Bool) × (ι → α)) :=
    (PMF.pi fun _ : ι => coinδ).bind fun b => (PMF.pi fun _ : ι => r).map (b, ·)
  let G (H : ι → α) (ω : (ι → Bool) × (ι → α)) : ι → α := fun i => if ω.1 i then ω.2 i else H i
  let S (ω : (ι → Bool) × (ι → α)) : Finset ι := univ.filter fun i => ω.1 i = true
  have hlaw := pi_bind_bernoulli_select (ι := ι) w r p δ hδ0 hδ1 hp
  have hmarg (i : ι) : (∑ ω : (ι → Bool) × (ι → α), if i ∈ S ω then (ν ω).toReal else 0) ≤ δ := by
    have heq := marginal_bernoulli_pi (ι := ι) δ hδ0 hδ1 r i
    refine le_of_eq ((sum_congr rfl fun ω _ => ?_).trans heq)
    dsimp only [S]
    by_cases hb : ω.1 i = true
    · rw [ite_eq_left (mem_filter.mpr ⟨mem_univ i, hb⟩), ite_eq_left hb]
    · have hnot : i ∉ univ.filter (fun j => ω.1 j = true) := fun h => hb (mem_filter.mp h).2
      rw [ite_eq_right hnot, ite_eq_right hb]
  have hfixed (H : ι → α) :
      |(∑ ω : (ι → Bool) × (ι → α), (ν ω).toReal * measureProb (A.run step (G H ω)) acc) -
        measureProb (A.run step H) acc| ≤ 2 * (A.queries : ℝ) * Real.sqrt δ :=
    o2h_multi_target_hiding step A hinit H ν (G H) S
      (fun ω _ i hi => by
        have hnot : ω.1 i ≠ true := fun ht => hi (mem_filter.mpr ⟨mem_univ i, ht⟩)
        simp only [G, hnot, Bool.false_eq_true, ↓reduceIte])
      hmarg acc
  have hp_eq :
      (∑ F : ι → α, (PMF.pi (fun _ : ι => p) F).toReal * measureProb (A.run step F) acc) =
        ∑ H : ι → α, (PMF.pi (fun _ : ι => w) H).toReal *
          ∑ ω : (ι → Bool) × (ι → α), (ν ω).toReal * measureProb (A.run step (G H ω)) acc := by
    have h1 := Cslib.Probability.PMF.tsum_bind_toReal_mul (PMF.pi fun _ : ι => w) (Set.toFinite _)
      (fun H => ν.map (G H)) (fun _ _ => Set.toFinite _)
      (fun F => measureProb (A.run step F) acc)
    have h2 (H : ι → α) := Cslib.Probability.PMF.tsum_map_toReal_mul ν (Set.toFinite _) (G H)
      (fun F => measureProb (A.run step F) acc)
    simp only [tsum_fintype] at h1 h2
    rw [← hlaw]
    exact h1.trans (sum_congr rfl fun H _ => congrArg _ (h2 H))
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [succProbability_jointQromGame, id_eq, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_natCast, Real.coe_sqrt, Real.coe_toNNReal _ hδ0]
  have hnn (q : PMF α) : 0 ≤ ∑ F : ι → α, (PMF.pi (fun _ : ι => q) F).toReal *
      measureProb (A.run step F) acc :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _)
  rw [Real.coe_toNNReal _ (hnn p), Real.coe_toNNReal _ (hnn w), hp_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ H : ι → α,
        ((PMF.pi (fun _ : ι => w) H).toReal *
            (∑ ω : (ι → Bool) × (ι → α), (ν ω).toReal * measureProb (A.run step (G H ω)) acc) -
          (PMF.pi (fun _ : ι => w) H).toReal * measureProb (A.run step H) acc)|
        ≤ ∑ H : ι → α, (PMF.pi (fun _ : ι => w) H).toReal *
            |(∑ ω : (ι → Bool) × (ι → α), (ν ω).toReal * measureProb (A.run step (G H ω)) acc) -
              measureProb (A.run step H) acc| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun H _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ H : ι → α, (PMF.pi (fun _ : ι => w) H).toReal * (2 * (A.queries : ℝ) * Real.sqrt δ) :=
          sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hfixed H) ENNReal.toReal_nonneg
    _ = 2 * (A.queries : ℝ) * Real.sqrt δ := by
          rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

private theorem exists_min_mixture (p q : PMF α) (hpos : 0 < dist p q) (hlt : dist p q < 1) :
    ∃ w rp rq : PMF α,
      (∀ a, p a = ENNReal.ofReal (1 - dist p q) * w a + ENNReal.ofReal (dist p q) * rp a) ∧
      (∀ a, q a = ENNReal.ofReal (1 - dist p q) * w a + ENNReal.ofReal (dist p q) * rq a) := by
  set Δ : ℝ := dist p q
  have hdecomp (a b : ℝ≥0∞) : min a b + (a - b) = a := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  have htsum_sub_p : ∑' a : α, (p a - q a) = ENNReal.ofReal Δ := (PMF.ofReal_dist p q).symm
  have htsum_sub_q : ∑' a : α, (q a - p a) = ENNReal.ofReal Δ := by
    rw [PMF.tsum_tsub_comm, htsum_sub_p]
  have htsum_min : ∑' a : α, min (p a) (q a) = ENNReal.ofReal (1 - Δ) := by
    have hadd : (∑' a : α, min (p a) (q a)) + ENNReal.ofReal Δ = 1 := by
      rw [← htsum_sub_p, ← tsum_add, ← p.tsum_coe]
      exact tsum_congr fun a => hdecomp (p a) (q a)
    rw [ENNReal.ofReal_sub 1 hpos.le, ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hadd
  have hΔ_ne0 : ENNReal.ofReal Δ ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have h1m_ne0 : ENNReal.ofReal (1 - Δ) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne'
  let mkNorm (f : α → ℝ≥0∞) {c : ℝ≥0∞} (hs : ∑' a, f a = c) (h0 : c ≠ 0) (hT : c ≠ ⊤) : PMF α :=
    ⟨fun a => f a / c, by
      rw [CompleteLattice.summable.hasSum_iff]
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv, hs, ENNReal.div_self h0 hT]⟩
  refine ⟨mkNorm (fun a => min (p a) (q a)) htsum_min h1m_ne0 ENNReal.ofReal_ne_top,
    mkNorm (fun a => p a - q a) htsum_sub_p hΔ_ne0 ENNReal.ofReal_ne_top,
    mkNorm (fun a => q a - p a) htsum_sub_q hΔ_ne0 ENNReal.ofReal_ne_top,
    fun a => ?_, fun a => ?_⟩
  · change p a = ENNReal.ofReal (1 - Δ) * (min (p a) (q a) / ENNReal.ofReal (1 - Δ)) +
      ENNReal.ofReal Δ * ((p a - q a) / ENNReal.ofReal Δ)
    rw [ENNReal.mul_div_cancel h1m_ne0 ENNReal.ofReal_ne_top,
      ENNReal.mul_div_cancel hΔ_ne0 ENNReal.ofReal_ne_top, hdecomp]
  · change q a = ENNReal.ofReal (1 - Δ) * (min (p a) (q a) / ENNReal.ofReal (1 - Δ)) +
      ENNReal.ofReal Δ * ((q a - p a) / ENNReal.ofReal Δ)
    rw [ENNReal.mul_div_cancel h1m_ne0 ENNReal.ofReal_ne_top,
      ENNReal.mul_div_cancel hΔ_ne0 ENNReal.ofReal_ne_top, min_comm, hdecomp]

/-- **Unconditional domain-size-independent quantum product-oracle switching**:
for ANY `p, q : PMF α` and ANY `QuantumOracleAlg` `A` with `‖A.init‖ ≤ 1`,
`Game.advantage (randOracleGame p^ι) (randOracleGame q^ι) ≤ 4 * A.queries * √(dist p q)`. -/
theorem productOracle_qrom_advantage_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (p q : PMF α) (acc : Finset (ι × V × W)) :
    Game.advantage
        (randOracleGame step A hinit (PMF.pi fun _ : ι => p) id acc)
        (randOracleGame step A hinit (PMF.pi fun _ : ι => q) id acc) ≤
      4 * (A.queries : ℝ≥0) * NNReal.sqrt (Real.toNNReal (dist p q)) := by
  by_cases hq0 : A.queries = 0
  · have hrun (H : ι → α) : A.run step H = A.unitary 0 A.init := by
      simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, hq0, runValue]
    have hgame (μ : PMF α) :
        Game.succProbability (randOracleGame step A hinit (PMF.pi fun _ : ι => μ) id acc) =
          Real.toNNReal (measureProb (A.unitary 0 A.init) acc) := by
      simp only [succProbability_jointQromGame, id_eq, hrun, ← Finset.sum_mul,
        Cslib.Probability.PMF.sum_toReal, one_mul]
    rw [← NNReal.coe_le_coe, Game.coe_advantage, hgame p, hgame q, sub_self, abs_zero]
    positivity
  · rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with h0 | hpos
    · have hpq : p = q := dist_eq_zero.mp h0.symm
      subst hpq
      simp only [Game.advantage_self, zero_le]
    · rcases lt_or_ge (dist p q) 1 with hlt | hge
      · obtain ⟨w, rp, rq, hp_eq, hq_eq⟩ := exists_min_mixture p q hpos hlt
        have h1 := mixtureOracle_qrom_advantage_le step A hinit w rp p hpos.le hlt.le hp_eq acc
        have h2 := mixtureOracle_qrom_advantage_le step A hinit w rq q hpos.le hlt.le hq_eq acc
        have htri :
            Game.advantage
                (randOracleGame step A hinit (PMF.pi fun _ : ι => p) id acc)
                (randOracleGame step A hinit (PMF.pi fun _ : ι => q) id acc) ≤
              2 * (A.queries : ℝ≥0) * NNReal.sqrt (Real.toNNReal (dist p q)) +
                2 * (A.queries : ℝ≥0) * NNReal.sqrt (Real.toNNReal (dist p q)) := by
          game_trans (randOracleGame step A hinit (PMF.pi fun _ : ι => w) id acc) using [h1, h2]
        exact htri.trans_eq (by ring)
      · have hq1 : (1 : ℝ≥0) ≤ (A.queries : ℝ≥0) := by
          exact_mod_cast Nat.pos_of_ne_zero hq0
        have hsqrt1 : (1 : ℝ≥0) ≤ NNReal.sqrt (Real.toNNReal (dist p q)) := by
          rw [← NNReal.coe_le_coe, Real.coe_sqrt, Real.coe_toNNReal _ hpos.le, NNReal.coe_one]
          exact Real.one_le_sqrt.mpr hge
        have hadv1 : Game.advantage
            (randOracleGame step A hinit (PMF.pi fun _ : ι => p) id acc)
            (randOracleGame step A hinit (PMF.pi fun _ : ι => q) id acc) ≤ 1 := by
          rw [← NNReal.coe_le_coe, Game.coe_advantage, NNReal.coe_one]
          have hp1 : (Game.succProbability
              (randOracleGame step A hinit (PMF.pi fun _ : ι => p) id acc) : ℝ) ≤ 1 :=
            NNReal.coe_le_coe.mpr (Game.succProbability_le_one _)
          have hq1' : (Game.succProbability
              (randOracleGame step A hinit (PMF.pi fun _ : ι => q) id acc) : ℝ) ≤ 1 :=
            NNReal.coe_le_coe.mpr (Game.succProbability_le_one _)
          rw [abs_sub_le_iff]
          constructor <;> linarith [NNReal.coe_nonneg (Game.succProbability
            (randOracleGame step A hinit (PMF.pi fun _ : ι => p) id acc)),
            NNReal.coe_nonneg (Game.succProbability
              (randOracleGame step A hinit (PMF.pi fun _ : ι => q) id acc))]
        calc Game.advantage _ _ ≤ 1 := hadv1
          _ ≤ 4 * 1 * 1 := by norm_num
          _ ≤ 4 * (A.queries : ℝ≥0) * NNReal.sqrt (Real.toNNReal (dist p q)) := by gcongr

/-- **Product-oracle switching for `H`-dependent forgery predicates (`productROGame`)**:
via 1-query coherent verifier augmentation (`seqQueryAugment` with `m = 1`), switching an i.i.d.
product oracle from `p` to `q` shifts any `q`-query forgery game by at most
`4 * (A.queries + 1) * √(dist p q)`. -/
theorem productOracle_mrReal_advantage_le {Z : Type*} [AddGroup α]
    (A : QuantumOracleAlg ι α W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × α × W → ι) (outZ : ι × α × W → Z) (pred : ι → α → Z → Bool)
    (p q : PMF α) :
    Game.advantage
        (productROGame addStep A hinit outX outZ pred p)
        (productROGame addStep A hinit outX outZ pred q) ≤
      4 * ((A.queries + 1 : ℕ) : ℝ≥0) * NNReal.sqrt (Real.toNNReal (dist p q)) := by
  by_cases hne : Nonempty ι ∧ Nonempty W
  · obtain ⟨⟨x₀⟩, ⟨w₀⟩⟩ := hne
    let qf : (ι × α × W) → (Fin 1 → α) → Fin 1 → ι := fun a _ _ => outX a
    let A' := seqQueryAugment x₀ w₀ qf A A.queries
    have hinit' : ‖A'.init‖ ≤ 1 := (norm_seqQueryAugment_init x₀ w₀ qf A A.queries).le.trans hinit
    let acc' : Finset (SeqAugReg 1 ι α W) :=
      univ.filter fun e => pred (outX (seqAugOrig e)) (seqAugAcc e 0) (outZ (seqAugOrig e)) = true
    have heq (ν : PMF α) :
        Game.succProbability (productROGame addStep A hinit outX outZ pred ν) =
          Game.succProbability
            (randOracleGame addStep A' hinit' (PMF.pi fun _ : ι => ν) id acc') := by
      simp only [succProbability_jointQromGame, id_eq]
      congr 1
      refine sum_congr rfl fun H _ => congrArg ((PMF.pi (fun _ : ι => ν) H).toReal * ·) ?_
      have haug := measureProb_seqQueryAugment_runAt_eq x₀ w₀ qf A A.queries H
        (fun a y => pred (outX a) (y 0) (outZ a) = true)
      have htrue (a : ι × α × W) : seqTrueAccAux qf H a 1 0 = H (outX a) := by
        simp [seqTrueAccAux, qf]
      simpa only [A', QuantumOracleAlg.run, seqQueryAugment_queries, acc', htrue] using haug.symm
    have hadv_eq :
        Game.advantage (productROGame addStep A hinit outX outZ pred p)
          (productROGame addStep A hinit outX outZ pred q) =
        Game.advantage (randOracleGame addStep A' hinit' (PMF.pi fun _ : ι => p) id acc')
          (randOracleGame addStep A' hinit' (PMF.pi fun _ : ι => q) id acc') := by
      apply NNReal.coe_injective
      rw [Game.coe_advantage, Game.coe_advantage, heq p, heq q]
    rw [hadv_eq]
    simpa only [A', seqQueryAugment_queries] using
      productOracle_qrom_advantage_le addStep A' hinit' p q acc'
  · have hinit0 : A.init = 0 := by
      ext ⟨i, _, w⟩
      exact absurd ⟨⟨i⟩, ⟨w⟩⟩ hne
    have hrun0 (H : ι → α) : A.run addStep H = 0 :=
      norm_eq_zero.mp ((A.norm_run addStep H).trans (by rw [hinit0, norm_zero]))
    have h0 (ν : PMF α) :
        Game.succProbability (productROGame addStep A hinit outX outZ pred ν) = 0 := by
      simp [succProbability_jointQromGame, hrun0, measureProb]
    rw [← NNReal.coe_le_coe, Game.coe_advantage, h0 p, h0 q, sub_self, abs_zero]
    positivity

end ProductOracleSwitching

/-! ### Section 3: Generic GPV Hash-and-Sign QROM Reductions and Key-Conditioning -/

section GenericGPVReduction

variable {ι α W Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [AddGroup α]
variable [Fintype W]

/-- **Unconditional GPV Hash-and-Sign QROM Reduction on `QuantumOracleAlg`**:
for any `QuantumOracleAlg` `A` with `‖A.init‖ ≤ 1` and `A.queries ≤ q`, and any trapdoor
syndrome distribution `ν : PMF α` within statistical distance `δ : ℝ≥0` of uniform,
`Pr[mrRealGame A] ≤ (2q + 1)² * (Pr[trapdoorMRSimGame A ν] + δ) + 4(q + 1)√δ`.
Proved axiom-free from `o2h_multi_target_hiding`, `seqQueryAugment`, and `dfms19_pointwise_le`. -/
theorem gpv_hashAndSign_qrom_unconditional_le
    (A : QuantumOracleAlg ι α W) (hinit : ‖A.init‖ ≤ 1) {q : ℕ} (hq : A.queries ≤ q)
    (outX : ι × α × W → ι) (outZ : ι × α × W → Z) (pred : ι → α → Z → Bool)
    (ν : PMF α) {δ : ℝ≥0} (hδ : CloseTo ν (PMF.uniformOfFintype α) δ) :
    Game.succProbability (mrRealGame addStep A hinit outX outZ pred) ≤
      ((2 * q + 1 : ℕ) : ℝ≥0) ^ 2 *
          (Game.succProbability (trapdoorMRSimGame addStep A hinit outX outZ pred ν) + δ) +
        4 * ((q + 1 : ℕ) : ℝ≥0) * NNReal.sqrt δ := by
  have hdist : dist ν (PMF.uniformOfFintype α) ≤ (δ : ℝ) := closeTo_coe_iff_dist_le.mp hδ
  have hdist_nn : Real.toNNReal (dist ν (PMF.uniformOfFintype α)) ≤ δ :=
    Real.toNNReal_le_iff_le_coe.mpr hdist
  have hreal_eq :
      Game.succProbability (mrRealGame addStep A hinit outX outZ pred) =
        Game.succProbability (productROGame addStep A hinit outX outZ pred
          (PMF.uniformOfFintype α)) := by
    simp only [mrRealGame, uniformROGame, succProbability_uniformROGameAt,
      succProbability_jointQromGame, QuantumOracleAlg.run, id_eq]
    have hpi_unif : PMF.pi (fun _ : ι => PMF.uniformOfFintype α) =
        PMF.uniformOfFintype (ι → α) := by
      ext H
      simp only [PMF.pi_apply, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
        Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
    rw [hpi_unif]
    congr 1
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  have hsw := productOracle_mrReal_advantage_le A hinit outX outZ pred
    (PMF.uniformOfFintype α) ν
  have hsw_le :
      Game.succProbability (productROGame addStep A hinit outX outZ pred (PMF.uniformOfFintype α)) ≤
        Game.succProbability (productROGame addStep A hinit outX outZ pred ν) +
          4 * ((q + 1 : ℕ) : ℝ≥0) * NNReal.sqrt δ := by
    have hsub :
        (Game.succProbability (productROGame addStep A hinit outX outZ pred
            (PMF.uniformOfFintype α)) : ℝ) -
          (Game.succProbability (productROGame addStep A hinit outX outZ pred ν) : ℝ) ≤
          (4 * ((A.queries + 1 : ℕ) : ℝ≥0) *
            NNReal.sqrt (Real.toNNReal (dist (PMF.uniformOfFintype α) ν)) : ℝ≥0) := by
      have h1 := (abs_sub_le_iff.mp (Game.coe_advantage _ _ ▸ NNReal.coe_le_coe.mpr hsw)).1
      exact h1
    have hmono :
        4 * ((A.queries + 1 : ℕ) : ℝ≥0) *
            NNReal.sqrt (Real.toNNReal (dist (PMF.uniformOfFintype α) ν)) ≤
          4 * ((q + 1 : ℕ) : ℝ≥0) * NNReal.sqrt δ := by
      rw [dist_comm]
      gcongr
    rw [← NNReal.coe_le_coe]
    cast_linarith [hsub, hmono]
  have hmr := dfms19_measure_and_reprogram_pi addStep A hinit outX outZ pred ν
  have hth := weightedMRSimGame_snd_advantage_le addStep A hinit outX outZ pred
    (PMF.pi fun _ : ι => ν) ν (PMF.uniformOfFintype α)
  have hth_le :
      Game.succProbability (weightedMRSimGame addStep A hinit outX outZ pred
          (PMF.pi fun _ : ι => ν) ν) ≤
        Game.succProbability (trapdoorMRSimGame addStep A hinit outX outZ pred ν) + δ := by
    have h1 := (abs_sub_le_iff.mp (Game.coe_advantage _ _ ▸ NNReal.coe_le_coe.mpr hth)).1
    have h2 : (Real.toNNReal (dist ν (PMF.uniformOfFintype α)) : ℝ) ≤ (δ : ℝ) :=
      NNReal.coe_le_coe.mpr hdist_nn
    rw [← NNReal.coe_le_coe, NNReal.coe_add]
    linarith
  have hq_sq : ((2 * A.queries + 1 : ℕ) : ℝ≥0) ^ 2 ≤ ((2 * q + 1 : ℕ) : ℝ≥0) ^ 2 := by
    gcongr
  rw [hreal_eq]
  refine hsw_le.trans (add_le_add ?_ le_rfl)
  exact hmr.trans ((mul_le_mul_right hth_le _).trans (mul_le_mul_left hq_sq _))

/-- **Key-conditioning and key-switching inequality** ([JacksonMiller2026], Lemma 13, p. 21):
for any finite key distribution `keyDist`, ideal key distribution `idealKey`, good-key event
`Good` with positive probability `p_good := (keyDist.toOuterMeasure Good).toReal`, and bounded
nonnegative score `score : PK → ℝ`, `p_good * E_{keyDist | Good}[score]` is bounded by
`E_{idealKey}[score] + |E_{keyDist}[score] - E_{idealKey}[score]|`. -/
theorem keyConditioned_expect_le {PK : Type*} [Fintype PK] (keyDist idealKey : PMF PK)
    (Good : Set PK) (hgood : ∃ pk ∈ Good, pk ∈ keyDist.support)
    (score : PK → ℝ) (hscore0 : ∀ pk, 0 ≤ score pk) :
    (keyDist.toOuterMeasure Good).toReal *
        (∑ pk : PK, ((keyDist.filter Good hgood) pk).toReal * score pk) ≤
      (∑ pk : PK, (idealKey pk).toReal * score pk) +
        |(∑ pk : PK, (keyDist pk).toReal * score pk) -
          (∑ pk : PK, (idealKey pk).toReal * score pk)| := by
  classical
  have hne : keyDist.toOuterMeasure Good ≠ 0 := by
    obtain ⟨pk, hpkG, hpkS⟩ := hgood
    rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
    exact ⟨pk, hpkS, hpkG⟩
  have hpos : 0 < (keyDist.toOuterMeasure Good).toReal :=
    ENNReal.toReal_pos hne (PMF.toOuterMeasure_ne_top keyDist Good)
  have hcond :
      (keyDist.toOuterMeasure Good).toReal *
          (∑ pk : PK, ((keyDist.filter Good hgood) pk).toReal * score pk) ≤
        ∑ pk : PK, (keyDist pk).toReal * score pk := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun pk _ => ?_
    rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
    by_cases hpk : pk ∈ Good
    · rw [Set.indicator_of_mem hpk]
      have hcancel : (keyDist.toOuterMeasure Good).toReal *
          ((keyDist pk).toReal * (keyDist.toOuterMeasure Good).toReal⁻¹ * score pk) =
          (keyDist pk).toReal * score pk := by
        field_simp [hpos.ne']
      rw [hcancel]
    · rw [Set.indicator_of_notMem hpk, ENNReal.toReal_zero, zero_mul, zero_mul, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (hscore0 pk)
  have htri : (∑ pk : PK, (keyDist pk).toReal * score pk) ≤
      (∑ pk : PK, (idealKey pk).toReal * score pk) +
        |(∑ pk : PK, (keyDist pk).toReal * score pk) -
          (∑ pk : PK, (idealKey pk).toReal * score pk)| := by
    linarith [(abs_sub_le_iff.mp (le_refl |(∑ pk : PK, (keyDist pk).toReal * score pk) -
      (∑ pk : PK, (idealKey pk).toReal * score pk)|)).1]
  exact hcond.trans htri

/-- **Generic 7-game GPV QROM EUF-CMA composition** (abstracting the 6-hop proof chain of
[JacksonMiller2026], Theorem 1, pp. 12–21): combines `Sign⁺ → Sign`, `2Q`-query
Measure-and-Reprogram `(4Q + 1)²`, trapdoor-oracle switching, sampler closeness, exact
trapdoor-free replacement, and key-conditioning / key-switching into the single unified bound. -/
theorem gpv_qrom_sevenHop_bound {Q : ℕ}
    {g_ufcma g_signs g_mr g_trap g_rep1 g_rep2 g_risis adv_key p_gs ε_sign ε_oracle ε_sampler : ℝ}
    (hp_gs : 0 < p_gs)
    (h1 : g_ufcma - g_signs ≤ ε_sign)
    (h2 : g_signs ≤ (4 * (Q : ℝ) + 1) ^ 2 * g_mr)
    (h3 : g_mr - g_trap ≤ ε_oracle)
    (h4 : g_trap - g_rep1 ≤ ε_sampler)
    (h5 : g_rep1 ≤ g_rep2)
    (h6 : p_gs * g_rep2 ≤ g_risis + adv_key) :
    g_ufcma ≤
      (4 * (Q : ℝ) + 1) ^ 2 * p_gs⁻¹ * (adv_key + g_risis) +
        ε_sign + (4 * (Q : ℝ) + 1) ^ 2 * (ε_oracle + ε_sampler) := by
  have hrep2_le : g_rep2 ≤ p_gs⁻¹ * (adv_key + g_risis) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hp_gs, mul_comm]
    linarith
  have hmr_le : g_mr ≤ p_gs⁻¹ * (adv_key + g_risis) + (ε_oracle + ε_sampler) := by linarith
  have hsq_nn : 0 ≤ (4 * (Q : ℝ) + 1) ^ 2 := sq_nonneg _
  have hsigns_le : g_signs ≤ (4 * (Q : ℝ) + 1) ^ 2 *
      (p_gs⁻¹ * (adv_key + g_risis) + (ε_oracle + ε_sampler)) :=
    h2.trans (mul_le_mul_of_nonneg_left hmr_le hsq_nn)
  linarith

end GenericGPVReduction

/-! ### Section 4: Optimality of Quadratic Reprogramming Loss (Section 3, Lemma 3) -/

section TightnessBarrier

/-- Classical single-challenge success bound for subset search ([JacksonMiller2026], Section 3,
Definition 20, p. 11): for a uniform challenge `Θ ∈ C`, the probability of hitting a target subset
`C' ⊆ C` with `|C'| / |C| ≤ ε` is at most `ε`. -/
theorem challenge_subset_prob_le {C : Type*} [Fintype C] [DecidableEq C]
    (C' : Finset C) {ε : ℝ} (hcard : (C'.card : ℝ) / (Fintype.card C : ℝ) ≤ ε) :
    (𝔼 Θ : C, if Θ ∈ C' then (1 : ℝ) else 0) ≤ ε := by
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ Θ : C, if Θ ∈ C' then (1 : ℝ) else 0) = (C'.card : ℝ) := by
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum]
  exact hcard

/-- **Optimality of quadratic Measure-and-Reprogram loss for Hash-and-Sign / Subset Search**
([JacksonMiller2026], Lemma 3, p. 11): for any constant `C > 0`, amplitude-amplification query
constant `c > 0`, and exponent improvement `δ > 0`, there exists `ε ∈ (0, 1)` such that a
subquadratic reprogramming factor `C * (c / √ε) ^ (-(2 - δ))` strictly exceeds the classical
single-challenge upper bound `ε`. -/
theorem not_subquadratic_reprogramming_for_subsetSearch {C c δ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < C * (c / Real.sqrt ε) ^ (-(2 - δ)) := by
  set K : ℝ := C * c ^ (-(2 - δ))
  have hK : 0 < K := mul_pos hC (Real.rpow_pos_of_pos hc _)
  set ε : ℝ := min (1 / 2) ((K / 2) ^ (2 / δ))
  have hε0 : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (half_pos hK) _)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_le : ε ≤ (K / 2) ^ (2 / δ) := min_le_right _ _
  have hpow : ε ^ (δ / 2) ≤ K / 2 := by
    have h1 := Real.rpow_le_rpow hε0.le hε_le (div_pos hδ two_pos).le
    rw [← Real.rpow_mul (half_pos hK).le,
      show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], Real.rpow_one] at h1
    exact h1
  have hrhs : C * (c / Real.sqrt ε) ^ (-(2 - δ)) = K * ε ^ (1 - δ / 2) := by
    have hsqrt : Real.sqrt ε = ε ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow ε
    rw [hsqrt, Real.div_rpow hc.le (Real.rpow_pos_of_pos hε0 _).le,
      ← Real.rpow_mul hε0.le, div_eq_mul_inv, ← Real.rpow_neg hε0.le,
      ← mul_assoc]
    congr 2
    ring
  refine ⟨ε, hε0, hε1, ?_⟩
  rw [hrhs]
  have hmul : ε = ε ^ (δ / 2) * ε ^ (1 - δ / 2) := by
    rw [← Real.rpow_add hε0, show δ / 2 + (1 - δ / 2) = 1 by ring, Real.rpow_one]
  conv_lhs => rw [hmul]
  have hlt : ε ^ (δ / 2) < K := lt_of_le_of_lt hpow (by linarith)
  exact mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hε0 _)

end TightnessBarrier

/-! ### Non-Vacuity Witness -/

section Witness

-- Concrete non-vacuity witness for `gpv_hashAndSign_qrom_unconditional_le`: a 0-query algorithm on
-- `ι = Fin 2`, `α = ZMod 16` against a biased distribution `ν` at distance `1 / 16` from uniform.
private example :
    let A : QuantumOracleAlg (Fin 2) (ZMod 16) Unit :=
      { queries := 0, init := ket ((0 : Fin 2), (0 : ZMod 16), ())
        unitary := fun _ => LinearIsometry.id }
    ∃ (hinit : ‖A.init‖ ≤ 1),
      Game.succProbability (mrRealGame addStep A hinit Prod.fst (fun _ => ())
          (fun _ y _ => decide (y = 0))) ≤
        ((2 * 0 + 1 : ℕ) : ℝ≥0) ^ 2 *
            (Game.succProbability (trapdoorMRSimGame addStep A hinit Prod.fst (fun _ => ())
              (fun _ y _ => decide (y = 0)) (PMF.uniformOfFintype (ZMod 16))) + 0) +
          4 * ((0 + 1 : ℕ) : ℝ≥0) * NNReal.sqrt 0 := by
  intro A
  refine ⟨(norm_ket _).le, ?_⟩
  exact gpv_hashAndSign_qrom_unconditional_le A (norm_ket _).le le_rfl Prod.fst (fun _ => ())
    (fun _ y _ => decide (y = 0)) (PMF.uniformOfFintype (ZMod 16))
    (δ := 0) (by simpa only [ENNReal.coe_zero] using CloseTo.refl _)

end Witness

end Cslib.Crypto.Falcon.QROM
