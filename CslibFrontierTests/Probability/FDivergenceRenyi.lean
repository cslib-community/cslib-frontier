/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests for Csiszár f-divergences and full-spectrum Rényi divergence/entropy)

import CslibFrontier.Probability.ChiSquare
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.FDivergence
import CslibFrontier.Probability.Hellinger
import CslibFrontier.Probability.HockeyStick
import CslibFrontier.Probability.JensenShannon
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.Renyi
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Csiszár `f`-divergence and full-spectrum Rényi divergence/entropy tests

Concrete checked witnesses exercising:
* off-support atoms (`q x = 0`, `p x > 0`) verifying `recTop` across TV, hockey-stick, squared
  Hellinger, Jensen–Shannon, `χ²`, KL, and sub-unit vs super-unit Rényi divergence;
* Jensen–Shannon data processing (`bind`, `map`), injective invariance, joint convexity, and
  event data processing (`efDiv_indicator_le`);
* full-spectrum Rényi divergence order identifications (`α = 1/2, 1, 2, ∞`), monotonicity in `α`,
  and sub-unit data processing;
* Rényi entropy unification (`H_∞ ≤ H_2 ≤ H_1 ≤ H_{1/2} ≤ log₂ |X|`) on a concrete biased coin
  and boundary uniform / point-mass distributions.
-/

set_option linter.privateModule false

section

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal unitInterval

private noncomputable def coinRat (a b : ℕ) (h : a ≤ b) (hb : 0 < b) : PMF Bool :=
  coin ⟨(a : ℝ) / b, by positivity, (div_le_one (by exact_mod_cast hb)).mpr
    (by exact_mod_cast h)⟩

private lemma coinRat_apply_true (a b : ℕ) (h : a ≤ b) (hb : 0 < b) :
    (coinRat a b h hb true).toReal = (a : ℝ) / b := by
  simp [coinRat, coin_apply_toReal]

private lemma coinRat_apply_false (a b : ℕ) (h : a ≤ b) (hb : 0 < b) :
    (coinRat a b h hb false).toReal = 1 - (a : ℝ) / b := by
  simp [coinRat, coin_apply_toReal]

/-- Disjoint point masses (`p = δ_true`, `q = δ_false`): verifies `recTop` on the off-support
atom `true` across all canonical generators and the `α = 1/2` disjoint-support `⊤` boundary. -/
example :
    efDiv tvGen (1 / 2) (PMF.pure true) (PMF.pure false) = 1 ∧
      efDiv (hockeyStickGen 2) 1 (PMF.pure true) (PMF.pure false) = 1 ∧
      efDiv hellingerSqGen (1 / 2) (PMF.pure true) (PMF.pure false) = 1 ∧
      efDiv jensenShannonGen (1 / 2) (PMF.pure true) (PMF.pure false) = 1 ∧
      jensenShannon (PMF.pure true) (PMF.pure false) = 1 ∧
      efDiv chiSquareGen ⊤ (PMF.pure true) (PMF.pure false) = ⊤ ∧
      efDiv InformationTheory.klFun ⊤ (PMF.pure true) (PMF.pure false) = ⊤ ∧
      renyiDiv (1 / 2) (PMF.pure true) (PMF.pure false) = ⊤ := by
  have hdisj : Disjoint (PMF.pure true).support (PMF.pure false).support := by simp
  have htv : efDiv tvGen (1 / 2) (PMF.pure true) (PMF.pure false) = 1 := by
    rw [efDiv_tvGen_eq_tsum_tsub, tsum_fintype, Fintype.sum_bool]
    simp
  have hhs : efDiv (hockeyStickGen 2) 1 (PMF.pure true) (PMF.pure false) = 1 := by
    have h2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    have h := hockeyStick_eq_efDiv h2 (PMF.pure true) (PMF.pure false)
    rw [ENNReal.toReal_ofNat] at h
    rw [← h, hockeyStick, tsum_fintype, Fintype.sum_bool]
    simp
  have hhel : efDiv hellingerSqGen (1 / 2) (PMF.pure true) (PMF.pure false) = 1 := by
    rw [← ofReal_hellingerSq_eq_efDiv, hellingerSq_eq_one_sub_bhattacharyya,
      (bhattacharyya_eq_zero_iff _ _).mpr hdisj, sub_zero, ENNReal.ofReal_one]
  have hjs_ef : efDiv jensenShannonGen (1 / 2) (PMF.pure true) (PMF.pure false) = 1 := by
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.pure_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      efDivTerm_zero_right, mul_one, efDivTerm_of_ne_zero _ _ one_ne_zero, ENNReal.toReal_zero,
      zero_div, jensenShannonGen_zero, one_mul]
    ennreal_to_real
    norm_num
  have hjs : jensenShannon (PMF.pure true) (PMF.pure false) = 1 := by
    have h := ofReal_jensenShannon_eq_efDiv (PMF.pure true) (PMF.pure false)
    rw [hjs_ef, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (jensenShannon_nonneg _ _) zero_le_one).mp h
  have hchi : efDiv chiSquareGen ⊤ (PMF.pure true) (PMF.pure false) = ⊤ := by
    rw [← echiSquare_eq_efDiv, echiSquare_eq_top_iff]
    intro h
    have : (true : Bool) ∈ (PMF.pure false).support := h (by simp)
    simp at this
  have hkl : efDiv InformationTheory.klFun ⊤ (PMF.pure true) (PMF.pure false) = ⊤ := by
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp
  have hr : renyiDiv (1 / 2) (PMF.pure true) (PMF.pure false) = ⊤ :=
    (renyiDiv_eq_top_iff_of_lt_one (by norm_num) (by norm_num) _ _).mpr hdisj
  exact ⟨htv, hhs, hhel, hjs_ef, hjs, hchi, hkl, hr⟩

/-- Partial off-support boundary (`p = Bernoulli(1/2)`, `q = δ_false`): `true` has `p true = 1/2`
and `q true = 0` while `false` is shared. Finite-`recTop` divergences and `D_{1/2}` remain finite,
whereas `D_1` (KL), `D_2` (`χ²`), and `D_∞` (`maxDiv`) are `⊤`. -/
example :
    let p := coinRat 1 2 (by decide) (by decide)
    let q := PMF.pure false
    efDiv tvGen (1 / 2) p q = 1 / 2 ∧
      efDiv chiSquareGen ⊤ p q = ⊤ ∧
      renyiDiv (1 / 2) p q = ENNReal.ofReal (-2 * Real.log (Real.sqrt (1 / 2))) ∧
      renyiDiv 1 p q = ⊤ ∧
      renyiDiv 2 p q = ⊤ ∧
      maxDiv p q = ⊤ := by
  intro p q
  have hpt : (p true).toReal = 1 / 2 := by rw [coinRat_apply_true]; norm_num
  have hpf : (p false).toReal = 1 / 2 := by rw [coinRat_apply_false]; norm_num
  have hpt_enn : p true = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top true), hpt]
    ennreal_to_real
  have hpf_enn : p false = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top false), hpf]
    ennreal_to_real
  have hpt_ne0 : p true ≠ 0 := by rw [hpt_enn]; norm_num
  have htv : efDiv tvGen (1 / 2) p q = 1 / 2 := by
    rw [efDiv_tvGen_eq_tsum_tsub, tsum_fintype, Fintype.sum_bool, hpt_enn, hpf_enn]
    have hle1 : (2⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.mpr one_le_two
    simp [q, tsub_eq_zero_of_le hle1]
  have hchi : efDiv chiSquareGen ⊤ p q = ⊤ := by
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp [q, hpt_ne0]
  have hbc : bhattacharyya p q = Real.sqrt (1 / 2) := by
    rw [bhattacharyya_pure_right, hpf]
  have hr_half : renyiDiv (1 / 2) p q = ENNReal.ofReal (-2 * Real.log (Real.sqrt (1 / 2))) := by
    rw [renyiDiv_half (by rw [hbc]; positivity), hbc]
  have hr_one : renyiDiv 1 p q = ⊤ := by
    rw [renyiDiv_one, efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp [q, hpt_ne0]
  have hr_two : renyiDiv 2 p q = ⊤ := by
    rw [renyiDiv_eq_top_iff one_lt_two, renyiMoment_two, echiSquare_eq_efDiv, hchi, add_top]
  have hmax : maxDiv p q = ⊤ := by
    rw [maxDiv_eq_top_iff]
    refine top_unique ?_
    refine le_trans ?_ (le_iSup (fun x => p x / q x) true)
    simp [q, ENNReal.div_zero hpt_ne0]
  exact ⟨htv, hchi, hr_half, hr_one, hr_two, hmax⟩

/-- Jensen–Shannon DPI (`bind`, `map`), injective invariance, joint convexity, and binary event
data processing (`efDiv_indicator_le`). -/
example (p q : PMF Bool) (K : Bool → PMF (Fin 3)) (f : Bool → Fin 3) (hf : Function.Injective f)
    (μ : PMF Bool) (P Q : Bool → PMF Bool) (S : Set Bool) :
    jensenShannon (p.bind K) (q.bind K) ≤ jensenShannon p q ∧
      jensenShannon (p.map f) (q.map f) = jensenShannon p q ∧
      jensenShannon (μ.bind P) (μ.bind Q) ≤ ∑' b, (μ b).toReal * jensenShannon (P b) (Q b) ∧
      efDivTerm jensenShannonGen (1 / 2) (p.toOuterMeasure S) (q.toOuterMeasure S) +
        efDivTerm jensenShannonGen (1 / 2) (p.toOuterMeasure Sᶜ) (q.toOuterMeasure Sᶜ) ≤
        efDiv jensenShannonGen (1 / 2) p q :=
  ⟨jensenShannon_bind_le p q K, jensenShannon_map_of_injective p q hf,
    jensenShannon_bind_le_sum μ P Q, efDiv_indicator_le isFDivGen_jensenShannonGen p q S⟩

/-- Full-spectrum Rényi divergence identifications (`α = 1/2, 1, 2, ∞`), order monotonicity
`D_{1/2} ≤ D_1 ≤ D_2 ≤ D_∞`, and sub-unit Markov-kernel DPI on `Bernoulli(1/5)` vs
`Bernoulli(4/5)`. -/
example (K : Bool → PMF (Fin 3)) :
    let p := coinRat 1 5 (by decide) (by decide)
    let q := coinRat 4 5 (by decide) (by decide)
    renyiDiv (1 / 2) p q = ENNReal.ofReal (-2 * Real.log (4 / 5)) ∧
      renyiDiv 2 p q = ENNReal.ofReal (Real.log (13 / 4)) ∧
      maxDiv p q ≤ ENNReal.ofReal (Real.log 4) ∧
      renyiDiv (1 / 2) p q ≤ renyiDiv 1 p q ∧
      renyiDiv 1 p q ≤ renyiDiv 2 p q ∧
      renyiDiv 2 p q ≤ maxDiv p q ∧
      renyiDiv (1 / 2) (p.bind K) (q.bind K) ≤ renyiDiv (1 / 2) p q := by
  intro p q
  have hbc : bhattacharyya p q = 4 / 5 := by
    rw [bhattacharyya_eq_sum, Fintype.sum_bool, coinRat_apply_true, coinRat_apply_true,
      coinRat_apply_false, coinRat_apply_false]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hsupp : p.support ⊆ q.support := by
    intro b _
    rw [PMF.mem_support_iff]
    intro h0
    have htr : (q b).toReal = 0 := by simp [h0]
    cases b
    · rw [coinRat_apply_false] at htr; norm_num at htr
    · rw [coinRat_apply_true] at htr; norm_num at htr
  have hchi : chiSquare p q = 9 / 4 := by
    rw [chiSquare_eq_sum hsupp, Fintype.sum_bool, coinRat_apply_true, coinRat_apply_true,
      coinRat_apply_false, coinRat_apply_false]
    norm_num
  have hr_half : renyiDiv (1 / 2) p q = ENNReal.ofReal (-2 * Real.log (4 / 5)) := by
    rw [renyiDiv_half (by rw [hbc]; norm_num), hbc]
  have hr_two : renyiDiv 2 p q = ENNReal.ofReal (Real.log (13 / 4)) := by
    rw [renyiDiv_two (echiSquare_ne_top_iff.mpr hsupp), hchi]
    norm_num
  have hmax : maxDiv p q ≤ ENNReal.ofReal (Real.log 4) := by
    rw [maxDiv_le_ofReal_iff (Real.log_nonneg (by norm_num))]
    intro b
    have hpb := p.apply_ne_top b
    have hqb := q.apply_ne_top b
    rw [Real.exp_log (by norm_num)]
    cases b
    · have h1 : (p false).toReal = 4 / 5 := by rw [coinRat_apply_false]; norm_num
      have h2 : (q false).toReal = 1 / 5 := by rw [coinRat_apply_false]; norm_num
      ennreal_to_real
      linarith
    · have h1 : (p true).toReal = 1 / 5 := by rw [coinRat_apply_true]; norm_num
      have h2 : (q true).toReal = 4 / 5 := by rw [coinRat_apply_true]; norm_num
      ennreal_to_real
      linarith
  exact ⟨hr_half, hr_two, hmax, renyiDiv_mono (by norm_num) (by norm_num) p q,
    renyiDiv_mono zero_lt_one one_le_two p q, renyiDiv_le_maxDiv two_pos p q,
    renyiDiv_bind_le (by norm_num) p q K⟩

/-- Rényi entropy unification and antitonicity chain on `Bernoulli(1/4)` plus uniform and
point-mass endpoints. -/
example :
    let p := coinRat 1 4 (by decide) (by decide)
    collisionProbability p = 5 / 8 ∧
      renyiEntropy 2 p = -Real.logb 2 (5 / 8) ∧
      renyiEntropy 1 p = entropy p ∧
      minEntropy p ≤ -Real.logb 2 (collisionProbability p) ∧
      -Real.logb 2 (collisionProbability p) ≤ entropy p ∧
      entropy p ≤ renyiEntropy (1 / 2) p ∧
      renyiEntropy (1 / 2) p ≤ 1 ∧
      renyiEntropy (1 / 2) (uniformOfFintype Bool) = 1 ∧
      renyiEntropy 2 (PMF.pure true) = 0 := by
  intro p
  have hcol : collisionProbability p = 5 / 8 := by
    rw [collisionProbability_eq_sum, Fintype.sum_bool, coinRat_apply_true, coinRat_apply_false]
    norm_num
  have h2 : renyiEntropy 2 p = -Real.logb 2 (5 / 8) := by
    rw [renyiEntropy_two, hcol]
  have hle1 : renyiEntropy (1 / 2) p ≤ 1 := by
    have h := renyiEntropy_le_logb_card (by norm_num : (0 : ℝ) < 1 / 2) p
    simpa [Fintype.card_bool] using h
  have hunif : renyiEntropy (1 / 2) (uniformOfFintype Bool) = 1 := by
    rw [renyiEntropy_uniform (X := Bool) (by norm_num : (0 : ℝ) < 1 / 2), Fintype.card_bool]
    norm_num
  exact ⟨hcol, h2, renyiEntropy_one p, minEntropy_le_collisionEntropy p,
    collisionEntropy_le_entropy p,
    (renyiEntropy_one p ▸ renyiEntropy_anti (by norm_num) (by norm_num) p), hle1, hunif,
    renyiEntropy_pure two_pos true⟩

end
