/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests for Csiszár f-divergences and full-spectrum Rényi divergence)

import CslibFrontier.Probability.FDivergence
import CslibFrontier.Probability.Hellinger
import CslibFrontier.Probability.JensenShannon
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.Renyi
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Csiszár `f`-divergence and full-spectrum Rényi divergence tests

Concrete checked witnesses exercising:
* disjoint point masses (`p = δ_true`, `q = δ_false`) evaluating `efDivTerm` directly on the
  off-support boundary for finite vs infinite `recTop` (`jensenShannonGen` and `klFun`);
* partial off-support boundaries (`Bernoulli(1/2)` vs `δ_false`) across finite-`recTop` and
  infinite-`recTop` divergences (`tvGen`, `chiSquareGen`, `renyiDiv` at `1/2, 1, 2`, `maxDiv`);
* exact finite `maxDiv` evaluation (`maxDiv p q = ENNReal.ofReal (Real.log 4)`) on
  `Bernoulli(1/5)` vs `Bernoulli(4/5)`.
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

/-- Disjoint point masses (`p = δ_true`, `q = δ_false`): directly evaluates `efDivTerm` on the
off-support atom `true` for finite (`jensenShannonGen`, `recTop = 1/2`) and infinite
(`InformationTheory.klFun`, `recTop = ⊤`) recession slopes. -/
example :
    efDiv jensenShannonGen (1 / 2) (PMF.pure true) (PMF.pure false) = 1 ∧
      jensenShannon (PMF.pure true) (PMF.pure false) = 1 ∧
      efDiv InformationTheory.klFun ⊤ (PMF.pure true) (PMF.pure false) = ⊤ := by
  have hjs_ef : efDiv jensenShannonGen (1 / 2) (PMF.pure true) (PMF.pure false) = 1 := by
    have hjs0 : jensenShannonGen 0 = 1 / 2 := by
      simp only [jensenShannonGen, zero_mul, zero_add, div_one]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp [hlog2]
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.pure_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      efDivTerm_zero_right, mul_one, efDivTerm_of_ne_zero _ _ one_ne_zero, ENNReal.toReal_zero,
      zero_div, hjs0, one_mul]
    ennreal_to_real
    norm_num
  have hjs : jensenShannon (PMF.pure true) (PMF.pure false) = 1 := by
    have h := ofReal_jensenShannon_eq_efDiv (PMF.pure true) (PMF.pure false)
    rw [hjs_ef, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (jensenShannon_nonneg _ _) zero_le_one).mp h
  have hkl : efDiv InformationTheory.klFun ⊤ (PMF.pure true) (PMF.pure false) = ⊤ := by
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp
  exact ⟨hjs_ef, hjs, hkl⟩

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

/-- Exact finite max-divergence witness on `Bernoulli(1/5)` vs `Bernoulli(4/5)`: the maximum
likelihood ratio is `4` (attained at `false`), giving `maxDiv p q = ENNReal.ofReal (Real.log 4)`. -/
example :
    maxDiv (coinRat 1 5 (by decide) (by decide)) (coinRat 4 5 (by decide) (by decide)) =
      ENNReal.ofReal (Real.log 4) := by
  set p := coinRat 1 5 (by decide) (by decide)
  set q := coinRat 4 5 (by decide) (by decide)
  have hpf : (p false).toReal = 4 / 5 := by rw [coinRat_apply_false]; norm_num
  have hqf : (q false).toReal = 1 / 5 := by rw [coinRat_apply_false]; norm_num
  have hpt : (p true).toReal = 1 / 5 := by rw [coinRat_apply_true]; norm_num
  have hqt : (q true).toReal = 4 / 5 := by rw [coinRat_apply_true]; norm_num
  have hle : maxDiv p q ≤ ENNReal.ofReal (Real.log 4) := by
    rw [maxDiv_le_ofReal_iff (Real.log_nonneg (by norm_num)), Real.exp_log (by norm_num)]
    intro b
    have hpb := p.apply_ne_top b
    have hqb := q.apply_ne_top b
    cases b <;> (ennreal_to_real; linarith)
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hfin : maxDiv p q ≠ ⊤ := ne_top_of_lt hlt
  have hle_self := (maxDiv_le_ofReal_iff ENNReal.toReal_nonneg p q).mp
    (ENNReal.ofReal_toReal hfin).ge false
  have hlt_real : (maxDiv p q).toReal < Real.log 4 := by
    rw [← ENNReal.ofReal_toReal hfin] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))).mp hlt
  have hexp_lt : Real.exp (maxDiv p q).toReal < 4 := by
    calc Real.exp (maxDiv p q).toReal < Real.exp (Real.log 4) := Real.exp_lt_exp.mpr hlt_real
      _ = 4 := Real.exp_log (by norm_num)
  have hpf_top := p.apply_ne_top false
  have hqf_top := q.apply_ne_top false
  have hreal_le : (p false).toReal ≤ Real.exp (maxDiv p q).toReal * (q false).toReal := by
    ennreal_to_real using hle_self
  rw [hpf, hqf] at hreal_le
  linarith

end
