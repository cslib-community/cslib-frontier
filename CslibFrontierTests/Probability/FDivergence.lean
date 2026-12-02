/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests for Csiszár f-divergences)

import CslibFrontier.Probability.FDivergence
import CslibFrontier.Probability.JensenShannon
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.Renyi
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Csiszár `f`-divergence boundary tests

Concrete checked witnesses exercising:
* disjoint point masses (`p = δ_true`, `q = δ_false`) evaluating `efDivTerm` directly on the
  off-support boundary for finite vs infinite `recTop` (`jensenShannonGen` and `klFun`);
* partial off-support boundaries (`Bernoulli(1/2)` vs `δ_false`) across finite-`recTop` and
  infinite-`recTop` divergences (`tvGen`, `chiSquareGen`, `klFun`, and `renyiDiv 2`);
* standard specialization boundaries (`IsStdFDivGen`, `fDivRecSlope`, `stdEFDiv`), contrasting
  the upward-jump generator at `0` (admissible for `IsFDivGen _ 0` with divergence `1`, rejected
  by `¬ IsStdFDivGen`) and the zero generator (`efDiv 0 1 = 1` vs `stdEFDiv 0 = 0`), plus
  exact `fDivRecSlope` and strict-convexity-at-`1` definiteness on `hockeyStickGen 1` (which
  vanishes on `[0, 1]`) and `tvGen`.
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
and `q true = 0` while `false` is shared. Finite-`recTop` total variation remains finite (`1/2`),
whereas infinite-`recTop` `χ²`, KL, and `renyiDiv 2` evaluate to `⊤`. -/
example :
    let p := coinRat 1 2 (by decide) (by decide)
    let q := PMF.pure false
    efDiv tvGen (1 / 2) p q = 1 / 2 ∧
      efDiv chiSquareGen ⊤ p q = ⊤ ∧
      efDiv InformationTheory.klFun ⊤ p q = ⊤ ∧
      renyiDiv 2 p q = ⊤ := by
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
  have hkl : efDiv InformationTheory.klFun ⊤ p q = ⊤ := by
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp [q, hpt_ne0]
  have hr_two : renyiDiv 2 p q = ⊤ := by
    rw [renyiDiv_eq_top_iff, renyiMoment_eq_efDiv one_lt_two, efDiv_eq_tsum, tsum_fintype,
      Fintype.sum_bool]
    simp [q, hpt_ne0]
  exact ⟨htv, hchi, hkl, hr_two⟩

/-- Both support-boundary counterexamples distinguishing the generalized engine `IsFDivGen` /
`efDiv` from the standard specialization `IsStdFDivGen` / `stdEFDiv`:
1. An upward jump at `0` (`fJump 0 = 1`, `fJump t = 0` for `t ≠ 0`) satisfies `IsFDivGen fJump 0`
   with `efDiv fJump 0 δ_true δ_false = 1`, but fails `IsStdFDivGen fJump` (`fJump 0 ≠ lim_{0⁺}`).
2. The zero generator satisfies `IsFDivGen 0 1` with `efDiv 0 1 δ_true δ_false = 1`, whereas
   `IsStdFDivGen 0` fixes `fDivRecSlope 0 = 0` and gives `stdEFDiv 0 δ_true δ_false = 0`. -/
example :
    let fJump : ℝ → ℝ := fun t => if t = 0 then 1 else 0
    let fZero : ℝ → ℝ := fun _ => 0
    IsFDivGen fJump 0 ∧
      efDiv fJump 0 (PMF.pure true) (PMF.pure false) = 1 ∧
      ¬ IsStdFDivGen fJump ∧
      IsStdFDivGen fZero ∧
      fDivRecSlope fZero = 0 ∧
      stdEFDiv fZero (PMF.pure true) (PMF.pure false) = 0 ∧
      efDiv fZero 1 (PMF.pure true) (PMF.pure false) = 1 := by
  intro fJump fZero
  have hjump_gen : IsFDivGen fJump 0 := by
    rw [← ENNReal.ofReal_zero]
    refine IsFDivGen.of_sub_le le_rfl ?_ (fun t _ => by dsimp [fJump]; split_ifs <;> norm_num) ?_
    · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      have hx' : 0 ≤ x := hx
      have hy' : 0 ≤ y := hy
      simp only [fJump, smul_eq_mul]
      by_cases hsum : a * x + b * y = 0
      · simp only [hsum, ↓reduceIte]
        have hax : a * x = 0 := by nlinarith
        have hby : b * y = 0 := by nlinarith
        by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
        · simp [hx0, hy0, hab]
        · have hb0 : b = 0 := (mul_eq_zero.mp hby).resolve_right hy0
          simp [hx0, hy0, hb0]; linarith
        · have ha0 : a = 0 := (mul_eq_zero.mp hax).resolve_right hx0
          simp [hx0, hy0, ha0]; linarith
        · have ha0 : a = 0 := (mul_eq_zero.mp hax).resolve_right hx0
          have hb0 : b = 0 := (mul_eq_zero.mp hby).resolve_right hy0
          linarith
      · simp only [hsum, ↓reduceIte]
        positivity
    · intro t h ht hh
      dsimp only [fJump]
      by_cases hth : t + h = 0
      · have ht0 : t = 0 := by linarith
        have hh0 : h = 0 := by linarith
        simp [ht0, hh0]
      · simp only [hth, ↓reduceIte]
        split_ifs <;> norm_num
  have hjump_ef : efDiv fJump 0 (PMF.pure true) (PMF.pure false) = 1 := by
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp [fJump, efDivTerm_of_ne_zero _ _ one_ne_zero]
  have hjump_not_std : ¬ IsStdFDivGen fJump := by
    intro hstd
    have htend0 : Filter.Tendsto fJump (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => by
        dsimp only [fJump]
        exact (ite_eq_right_iff.mpr fun h => absurd h (ne_of_gt hx)).symm)
    have h01 : (0 : ℝ) = fJump 0 := tendsto_nhds_unique htend0 hstd.tendsto_zero
    norm_num [fJump] at h01
  have hzero_std : IsStdFDivGen fZero :=
    ⟨convexOn_const 0 (convex_Ici 0), fun _ _ => le_rfl, rfl, tendsto_const_nhds⟩
  have hzero_slope : fDivRecSlope fZero = 0 := by
    refine fDivRecSlope_eq_of_tendsto hzero_std.convexOn hzero_std.nonneg ?_
    simp [fZero]
  have hzero_std_val : stdEFDiv fZero (PMF.pure true) (PMF.pure false) = 0 := by
    have hdisj : Disjoint (PMF.pure true).support (PMF.pure false).support := by
      simp [PMF.support_pure]
    rw [stdEFDiv_of_disjoint fZero hdisj, hzero_slope]
    simp [fZero]
  have hzero_ef1 : efDiv fZero 1 (PMF.pure true) (PMF.pure false) = 1 := by
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp [fZero, efDivTerm_of_ne_zero _ _ one_ne_zero]
  exact ⟨hjump_gen, hjump_ef, hjump_not_std, hzero_std, hzero_slope, hzero_std_val, hzero_ef1⟩

/-- Standard generators at both finite and infinite asymptotic slopes (`tvGen` with slope `1/2`,
`hockeyStickGen 1` with slope `1`, and `klFun` with slope `⊤`), including strict-convexity-at-`1`
definiteness on the one-sided generator `hockeyStickGen 1` (which vanishes identically on `[0, 1]`).
-/
example :
    IsStdFDivGen tvGen ∧ fDivRecSlope tvGen = 1 / 2 ∧
      (∀ p q : PMF Bool, stdEFDiv tvGen p q = efDiv tvGen (1 / 2) p q) ∧
      IsStdFDivGen (hockeyStickGen 1) ∧ fDivRecSlope (hockeyStickGen 1) = 1 ∧
      (∀ p q : PMF Bool, stdEFDiv (hockeyStickGen 1) p q = 0 ↔ p = q) ∧
      IsStdFDivGen InformationTheory.klFun ∧ fDivRecSlope InformationTheory.klFun = ⊤ := by
  have htv_std : IsStdFDivGen tvGen :=
    ⟨isFDivGen_tvGen.convexOn, isFDivGen_tvGen.nonneg, by simp [tvGen],
      (((continuous_id.sub continuous_const).abs.div_const 2).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds⟩
  have htv_slope : fDivRecSlope tvGen = 1 / 2 := by
    refine fDivRecSlope_eq_of_tendsto htv_std.convexOn htv_std.nonneg ?_
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by ennreal_to_real
    rw [h12]
    refine (ENNReal.continuous_ofReal.tendsto (1 / 2)).comp ?_
    have hlim : Filter.Tendsto (fun t : ℝ => (1 - 1 / t) / 2) Filter.atTop (nhds (1 / 2)) := by
      have h1 : Filter.Tendsto (fun t : ℝ => 1 - 1 / t) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      simpa only [sub_zero] using h1.div_const 2
    refine hlim.congr' ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht => ?_)
    have hpos : 0 < t := by linarith
    simp only [tvGen, abs_of_pos (sub_pos.mpr ht)]
    field_simp [hpos.ne']
  have hhs_std : IsStdFDivGen (hockeyStickGen 1) :=
    ⟨(isFDivGen_hockeyStickGen 1).convexOn, (isFDivGen_hockeyStickGen 1).nonneg,
      by simp [hockeyStickGen],
      (((continuous_id.sub continuous_const).max continuous_const).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds⟩
  have hhs_slope : fDivRecSlope (hockeyStickGen 1) = 1 := by
    refine fDivRecSlope_eq_of_tendsto hhs_std.convexOn hhs_std.nonneg ?_
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.continuous_ofReal.tendsto 1).comp ?_
    have hlim : Filter.Tendsto (fun t : ℝ => 1 - 1 / t) Filter.atTop (nhds (1 : ℝ)) := by
      have h1 : Filter.Tendsto (fun t : ℝ => 1 - 1 / t) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      simpa only [sub_zero] using h1
    refine hlim.congr' ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht => ?_)
    have hpos : 0 < t := by linarith
    simp only [hockeyStickGen, max_eq_left (sub_nonneg.mpr ht.le)]
    field_simp [hpos.ne']
  have hhs_def : ∀ p q : PMF Bool, stdEFDiv (hockeyStickGen 1) p q = 0 ↔ p = q := fun p q => by
    refine stdEFDiv_eq_zero_iff hhs_std (fun s t a b _ _ hne ha hb hab hcomb => ?_) p q
    simp only [hockeyStickGen, sub_self, max_self]
    by_cases hgt : 1 < s ∨ 1 < t
    · rcases hgt with hs | ht
      · have h1 : 0 < a * max (s - 1) 0 := mul_pos ha (lt_max_of_lt_left (sub_pos.mpr hs))
        have h2 : 0 ≤ b * max (t - 1) 0 := mul_nonneg hb.le (le_max_right _ _)
        linarith
      · have h1 : 0 ≤ a * max (s - 1) 0 := mul_nonneg ha.le (le_max_right _ _)
        have h2 : 0 < b * max (t - 1) 0 := mul_pos hb (lt_max_of_lt_left (sub_pos.mpr ht))
        linarith
    · push Not at hgt
      exfalso
      rcases lt_or_eq_of_le hgt.1 with hs | rfl
      · nlinarith
      · rcases lt_or_eq_of_le hgt.2 with ht | rfl
        · nlinarith
        · exact hne rfl
  have hkl_std : IsStdFDivGen InformationTheory.klFun :=
    ⟨isFDivGen_klFun.convexOn, isFDivGen_klFun.nonneg, InformationTheory.klFun_one,
      (InformationTheory.continuous_klFun.continuousAt.tendsto).mono_left nhdsWithin_le_nhds⟩
  have hkl_slope : fDivRecSlope InformationTheory.klFun = ⊤ := by
    refine fDivRecSlope_eq_of_tendsto hkl_std.convexOn hkl_std.nonneg ?_
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro b
    have hlim : Filter.Tendsto (fun t : ℝ => Real.log t - 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Real.tendsto_log_atTop
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      hlim.eventually_gt_atTop (b : ℝ)] with t ht hgt
    have hle : Real.log t - 1 ≤ InformationTheory.klFun t / t := by
      rw [InformationTheory.klFun_apply]
      have hdiv : (t * Real.log t + 1 - t) / t = Real.log t - 1 + 1 / t := by
        field_simp [ht.ne']
        ring
      rw [hdiv]
      linarith [one_div_pos.mpr ht]
    have hlt : (b : ℝ) < InformationTheory.klFun t / t := lt_of_lt_of_le hgt hle
    exact (ENNReal.ofReal_coe_nnreal (p := b)).symm.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt b.coe_nonneg hlt)).mpr hlt)
  exact ⟨htv_std, htv_slope, fun p q => by rw [stdEFDiv_eq_efDiv, htv_slope],
    hhs_std, hhs_slope, hhs_def, hkl_std, hkl_slope⟩

end
