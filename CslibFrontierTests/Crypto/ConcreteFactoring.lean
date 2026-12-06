/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Factoring.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked tests for concrete factoring bounds and quantitative factoring attacks

Exercises `Cslib.Crypto.WithinModulusTime`, `WithinFactorTime`, `withinModulusTime_mono`,
`modulusFactoringGame_succWithin_of_totientGame_within`,
`totientGame_succWithin_of_modulusFactoringGame_within`, `sharedPrimeModuliGame`,
`knownCompanionGcdAdversary`, `fermatFactorAdversary`, `fermatFactorLinearAdversary`, and
`rhoFactorAdversary` on explicit numerical moduli, partial-mass distributions, and enlarged
Floyd step budgets.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteFactoring

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Prime, RSA, and modulus-distribution fixtures -/

private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num

private noncomputable def pointGen (N : ℕ) : ℕ → PMF ℕ :=
  fun _ => PMF.pure N

private noncomputable def mixedCloseGen : ℕ → PMF ℕ :=
  fun _ => PMF.uniformOfFinset {10403, 303} (by simp)

private noncomputable def sharedPairGen : ℕ → PMF (ℕ × ℕ) :=
  fun _ => PMF.pure (10403, 10807)

private def rsa10403 : RSADesc where
  p := 101
  q := 103
  e := 7
  d := 8743
  hp := prime_101
  hq := prime_103
  hpq := by decide
  he := by decide
  hed := by decide

private def rsa15251 : RSADesc where
  p := 101
  q := 151
  e := 7
  d := 2143
  hp := prime_101
  hq := prime_151
  hpq := by decide
  he := by decide
  hed := by decide

private noncomputable def mixedRsaGen : RSAGen :=
  fun _ => (PMF.uniformOfFintype Bool).bind fun b => PMF.pure (if b then rsa10403 else rsa15251)

/-! ### 2. `WithinFactorTime` monotonicity and close-factor attacks -/

private theorem withinFactorTime_fermat_mono :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ n, WithinFactorTime (fun _ => 14) n (B n + 5) fermatFactorAdversary := by
  obtain ⟨B, hB, hwithin⟩ := exists_withinFactorTime_fermatFactorAdversary (.const 14)
  exact ⟨B, hB, fun n => withinModulusTime_mono (Nat.le_add_right _ 5) (hwithin n)⟩

private theorem close_10403 : HasClosePrimeFactors 10403 := by
  refine ⟨101, 103, by norm_num, by norm_num, ⟨102, by norm_num⟩, ?_, by norm_num⟩
  rw [abs_sub_lt_two_mul_rpow_iff (by positivity)]
  norm_num

private theorem succProb_close_10403_eq_one (n : ℕ) :
    Game.succProbability (modulusFactoringGame (pointGen 10403) fermatFactorAdversary n) = 1 := by
  refine succProbability_modulusFactoringGame_fermatFactor_eq_one (pointGen 10403) n ?_
  intro N hN
  rw [pointGen, PMF.support_pure, Set.mem_singleton_iff] at hN
  exact hN ▸ close_10403

private theorem not_succWithin_close_10403 :
    ¬ Game.SuccWithin (modulusFactoringGame (pointGen 10403))
        (WithinFactorTime (fun _ => 14)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨B, _, hB⟩ := exists_withinFactorTime_fermatFactorAdversary (.const 14)
  refine not_modulusFactoring_succWithin_of_closePrimes 0 (B 0) {10403} ?_ (hB 0) ?_
  · intro N hN
    rw [Set.mem_singleton_iff] at hN
    exact hN ▸ close_10403
  · have hmass : ((pointGen 10403 0).toOuterMeasure {10403}).toNNReal = 1 := by
      simp [pointGen, PMF.toOuterMeasure_pure_apply]
    rw [hmass]
    norm_num

private theorem mixedCloseGen_mass_10403 (n : ℕ) :
    ((mixedCloseGen n).toOuterMeasure {10403}).toNNReal = (2 : ℝ≥0)⁻¹ := by
  rw [mixedCloseGen, PMF.toOuterMeasure_uniformOfFinset]
  have hfilt (inst : DecidablePred (· ∈ ({10403} : Set ℕ))) :
      @Finset.filter ℕ (· ∈ ({10403} : Set ℕ)) inst {10403, 303} = {10403} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨Or.inl hx, hx⟩⟩
  have hcard2 : ({10403, 303} : Finset ℕ).card = 2 := by decide
  have h2 : (2 : ℝ≥0∞).toNNReal = 2 := by simpa using ENNReal.toNNReal_coe (2 : ℝ≥0)
  rw [hfilt _, Finset.card_singleton, hcard2]
  simp [h2]

private theorem succProb_mixedCloseGen_ge_half (n : ℕ) :
    (2 : ℝ≥0)⁻¹ ≤
      Game.succProbability (modulusFactoringGame mixedCloseGen fermatFactorAdversary n) := by
  rw [← mixedCloseGen_mass_10403 n]
  refine succProbability_modulusFactoringGame_fermatFactor_ge_toOuterMeasure
    mixedCloseGen n {10403} ?_
  intro N hN
  rw [Set.mem_singleton_iff] at hN
  exact hN ▸ close_10403

private theorem not_succWithin_mixedCloseGen :
    ¬ Game.SuccWithin (modulusFactoringGame mixedCloseGen)
        (WithinFactorTime (fun _ => 14)) (fun _ _ => (1 / 3 : ℝ≥0)) := by
  obtain ⟨B, _, hB⟩ := exists_withinFactorTime_fermatFactorAdversary (.const 14)
  refine not_modulusFactoring_succWithin_of_closePrimes 0 (B 0) {10403} ?_ (hB 0) ?_
  · intro N hN
    rw [Set.mem_singleton_iff] at hN
    exact hN ▸ close_10403
  · rw [mixedCloseGen_mass_10403 0]
    norm_num

private theorem not_hard_mixedCloseGen : ¬ ModulusFactoringHard mixedCloseGen := by
  refine not_modulusFactoringHard_of_closePrimes (fun _ => {10403}) ?_ ?_
  · intro _ N hN
    rw [Set.mem_singleton_iff] at hN
    exact hN ▸ close_10403
  · simp_rw [mixedCloseGen_mass_10403]
    exact not_negligible_const (by positivity)

private theorem fermatFactor_303_fails :
    fermatFactor 303 = (22, 13) ∧ (22 : ℕ) * 13 ≠ 303 := by
  refine ⟨?_, by decide⟩
  norm_num [fermatFactor, factorOfTotient]

/-! ### 3. Shared-factor pairwise and known-companion GCD attacks -/

private theorem succProb_sharedPair_eq_one (n : ℕ) :
    Game.succProbability (sharedPrimeModuliGame sharedPairGen sharedPrimeGcdAdversary n) = 1 := by
  refine succProbability_sharedPrimeModuliGame_gcd_eq_one sharedPairGen n ?_
  intro pair hpair
  rw [sharedPairGen, PMF.support_pure, Set.mem_singleton_iff] at hpair
  refine ⟨101, 103, 107, by norm_num, by norm_num, by norm_num, by decide, ?_⟩
  simp [hpair]

private theorem not_sharedPair_succWithin_half :
    ¬ Game.SuccWithin (sharedPrimeModuliGame sharedPairGen)
        (fun _ (_ : Unit) A => A = sharedPrimeGcdAdversary) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_sharedPrimeModuli_succWithin_lt 0 () {(10403, 10807)} ?_ rfl ?_
  · intro pair hpair
    rw [Set.mem_singleton_iff] at hpair
    exact ⟨101, 103, 107, by norm_num, by norm_num, by norm_num, by decide, by simp [hpair],
      by simp [hpair]⟩
  · have hmass : ((sharedPairGen 0).toOuterMeasure {(10403, 10807)}).toNNReal = 1 := by
      simp [sharedPairGen, PMF.toOuterMeasure_pure_apply]
    rw [hmass]
    norm_num

private def companion10403 : ℕ → ℕ :=
  fun _ => 10403

private theorem succProb_knownCompanion_1717_eq_one (n : ℕ) :
    Game.succProbability (modulusFactoringGame (pointGen 1717)
      (knownCompanionGcdAdversary companion10403) n) = 1 := by
  refine succProbability_modulusFactoringGame_knownCompanionGcd_eq_one
    (pointGen 1717) companion10403 n ?_
  intro N hN
  rw [pointGen, PMF.support_pure, Set.mem_singleton_iff] at hN
  exact ⟨101, 17, 103, by norm_num, by norm_num, by decide, by norm_num [hN],
    by norm_num [companion10403]⟩

private theorem not_succWithin_knownCompanion_1717 :
    ¬ Game.SuccWithin (modulusFactoringGame (pointGen 1717))
        (WithinFactorTime (fun _ => 14)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨B, _, hB⟩ := exists_withinFactorTime_knownCompanionGcdAdversary
    (M₀ := companion10403) (by unfold companion10403; fun_prop) (.const 14)
  refine not_modulusFactoring_succWithin_of_sharedPrime companion10403 0 (B 0) {1717} ?_ (hB 0) ?_
  · intro N hN
    rw [Set.mem_singleton_iff] at hN
    exact ⟨101, 17, 103, by norm_num, by norm_num, by decide, by norm_num [hN],
      by norm_num [companion10403]⟩
  · have hmass : ((pointGen 1717 0).toOuterMeasure {1717}).toNNReal = 1 := by
      simp [pointGen, PMF.toOuterMeasure_pure_apply]
    rw [hmass]
    norm_num

private theorem not_hard_knownCompanion_1717 : ¬ ModulusFactoringHard (pointGen 1717) := by
  refine not_modulusFactoringHard_of_sharedPrime
    (M₀ := companion10403) (by unfold companion10403; fun_prop) (fun _ => {1717}) ?_ ?_
  · intro _ N hN
    rw [Set.mem_singleton_iff] at hN
    exact ⟨101, 17, 103, by norm_num, by norm_num, by decide, by norm_num [hN],
      by norm_num [companion10403]⟩
  · have hmass : ∀ n, ((pointGen 1717 n).toOuterMeasure {1717}).toNNReal = 1 := by
      intro n
      simp [pointGen, PMF.toOuterMeasure_pure_apply]
    simp_rw [hmass]
    exact not_negligible_const one_ne_zero

/-! ### 4. Linear-relation Fermat factoring attack (`15251 = 101 * 151`, `3 * 101 ≈ 2 * 151`) -/

private theorem linear_15251 : HasLinearCloseFactors 3 2 15251 := by
  refine ⟨101, 151, by norm_num, by norm_num, by decide, by decide, ?_, by norm_num⟩
  norm_num
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

private theorem succProb_linear_15251_eq_one (n : ℕ) :
    Game.succProbability
      (modulusFactoringGame (pointGen 15251) (fermatFactorLinearAdversary 3 2) n) = 1 := by
  refine succProbability_modulusFactoringGame_fermatFactorLinear_eq_one
    (pointGen 15251) 3 2 n ?_
  intro N hN
  rw [pointGen, PMF.support_pure, Set.mem_singleton_iff] at hN
  exact hN ▸ linear_15251

private theorem not_succWithin_linear_15251 :
    ¬ Game.SuccWithin (modulusFactoringGame (pointGen 15251))
        (WithinFactorTime (fun _ => 14)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨B, _, hB⟩ := exists_withinFactorTime_fermatFactorLinearAdversary 3 2 (.const 14)
  refine not_modulusFactoring_succWithin_of_linearRelation 3 2 0 (B 0) {15251} ?_ (hB 0) ?_
  · intro N hN
    rw [Set.mem_singleton_iff] at hN
    exact hN ▸ linear_15251
  · have hmass : ((pointGen 15251 0).toOuterMeasure {15251}).toNNReal = 1 := by
      simp [pointGen, PMF.toOuterMeasure_pure_apply]
    rw [hmass]
    norm_num

private theorem not_hard_linear_15251 : ¬ ModulusFactoringHard (pointGen 15251) := by
  refine not_modulusFactoringHard_of_linearRelation 3 2 (fun _ => {15251}) ?_ ?_
  · intro _ N hN
    rw [Set.mem_singleton_iff] at hN
    exact hN ▸ linear_15251
  · have hmass : ∀ n, ((pointGen 15251 n).toOuterMeasure {15251}).toNNReal = 1 := by
      intro n
      simp [pointGen, PMF.toOuterMeasure_pure_apply]
    simp_rw [hmass]
    exact not_negligible_const one_ne_zero

/-!
### 5. Pollard's rho Floyd cycle-detection attack (`15 = 3 * 5`) and `t ≤ j` budget enlargement
-/

private def rhoStep15 : ∀ N : ℕ, (ZMod N)ˣ → (ZMod N)ˣ
  | 15 => fun u => ZMod.unitOfCoprime 2 (by decide) * u
  | _ => id

private def rhoStart15 : ∀ N : ℕ, (ZMod N)ˣ :=
  fun _ => 1

private theorem rhoStep15_mod3 (u v : (ZMod 15)ˣ)
    (huv : (u : ZMod 15).val ≡ (v : ZMod 15).val [MOD 3]) :
    (rhoStep15 15 u : ZMod 15).val ≡ (rhoStep15 15 v : ZMod 15).val [MOD 3] := by
  have h2 : (2 : ZMod 15).val = 2 := by decide
  have hval (x : (ZMod 15)ˣ) :
      ((rhoStep15 15 x : (ZMod 15)ˣ) : ZMod 15).val = (2 * (x : ZMod 15).val) % 15 := by
    change ((ZMod.unitOfCoprime 2 (by decide) * x : (ZMod 15)ˣ) : ZMod 15).val = _
    simp [Units.val_mul, ZMod.val_mul, ZMod.coe_unitOfCoprime, h2]
  rw [hval u, hval v, Nat.ModEq, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 15),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 15)]
  exact huv.mul_left 2

private theorem rhoStep15_iter_vals :
    ((rhoStep15 15)^[0] (rhoStart15 15) : ZMod 15).val = 1 ∧
      ((rhoStep15 15)^[1] (rhoStart15 15) : ZMod 15).val = 2 ∧
      ((rhoStep15 15)^[2] (rhoStart15 15) : ZMod 15).val = 4 ∧
      ((rhoStep15 15)^[4] (rhoStart15 15) : ZMod 15).val = 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private theorem floyd_witness_15 {B : ℕ} (hB : 2 ≤ B) :
    HasFloydCycleWitness rhoStep15 rhoStart15 B 15 := by
  refine ⟨by decide, 3, 0, 2, by decide, by decide, by decide, hB, rhoStep15_mod3, ?_, ?_⟩
  · rw [rhoStep15_iter_vals.1, rhoStep15_iter_vals.2.2.1]
    decide
  · intro t ht1 ht2 hmod heq
    have hval := congrArg (fun x : (ZMod 15)ˣ => (x : ZMod 15).val) heq
    have : t = 1 ∨ t = 2 := by omega
    rcases this with rfl | rfl
    · rw [rhoStep15_iter_vals.2.1, mul_one, rhoStep15_iter_vals.2.2.1] at hmod
      exact absurd hmod (by decide)
    · rw [rhoStep15_iter_vals.2.2.1, rhoStep15_iter_vals.2.2.2] at hval
      exact absurd hval (by decide)

private theorem succProb_rho_15_eq_one_B4 (n : ℕ) :
    Game.succProbability
      (modulusFactoringGame (pointGen 15)
        (rhoFactorAdversary rhoStep15 rhoStart15 (fun _ => 4)) n) = 1 := by
  refine succProbability_modulusFactoringGame_rho_eq_one_of_floyd
    (pointGen 15) rhoStep15 rhoStart15 (fun _ => 4) n ?_
  intro N hN
  rw [pointGen, PMF.support_pure, Set.mem_singleton_iff] at hN
  subst hN
  exact floyd_witness_15 (by decide)

private theorem not_succWithin_rho_15 :
    ¬ Game.SuccWithin (modulusFactoringGame (pointGen 15))
        (fun _ (_ : Unit) A => A = rhoFactorAdversary rhoStep15 rhoStart15 (fun _ => 2))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_modulusFactoring_succWithin_of_floyd
    rhoStep15 rhoStart15 (fun _ => 2) 0 () {15} ?_ rfl ?_
  · intro N hN
    rw [Set.mem_singleton_iff] at hN
    subst hN
    exact floyd_witness_15 le_rfl
  · have hmass : ((pointGen 15 0).toOuterMeasure {15}).toNNReal = 1 := by
      simp [pointGen, PMF.toOuterMeasure_pure_apply]
    rw [hmass]
    norm_num

private theorem rhoFactor_zero_budget_fails :
    rhoFactorLoop 15 (rhoStep15 15) 0 (rhoStart15 15) (rhoStart15 15) = none ∧
      rhoFactorPure rhoStep15 rhoStart15 (fun _ => 0) 0 15 = (1, 15) := by
  refine ⟨rfl, ?_⟩
  simp [rhoFactorPure, rhoFactorLoop]

/-! ### 6. Conditional `Totient` ↔ `ModulusFactoring` `SuccWithin` algebraic transfer helpers -/

private theorem mixedRsaGen_mass_10403 :
    (((mixedRsaGen 0).map RSADesc.modulus).toOuterMeasure {10403}).toNNReal = (2 : ℝ≥0)⁻¹ := by
  have hm1 : rsa10403.modulus = 10403 := by norm_num [RSADesc.modulus, rsa10403]
  have hm2 : rsa15251.modulus = 15251 := by norm_num [RSADesc.modulus, rsa15251]
  have happly : ((mixedRsaGen 0).map RSADesc.modulus) 10403 = (2 : ℝ≥0∞)⁻¹ := by
    simp [mixedRsaGen, PMF.map_bind, PMF.bind_apply, hm1, hm2]
  rw [PMF.toOuterMeasure_apply, tsum_eq_single 10403]
  · simp [Set.indicator_of_mem, happly, ENNReal.toNNReal_ofNat]
  · intro N hN
    simp [Set.indicator_of_notMem, hN]

private theorem not_totient_mixedRsa_succWithin :
    ¬ Game.SuccWithin (totientGame mixedRsaGen)
        (fun _ (_ : Unit) T => T = factorToTotient fermatFactorAdversary)
        (fun _ _ => (1 / 3 : ℝ≥0)) := by
  intro htot
  have hfac := modulusFactoringGame_succWithin_of_totientGame_within mixedRsaGen
    (FWithin := fun _ (_ : Unit) F => F = fermatFactorAdversary) htot
    (fun _ _ => ()) fun _ _ _ h => h ▸ rfl
  refine not_modulusFactoring_succWithin_of_closePrimes 0 () {10403} ?_ rfl ?_ hfac
  · intro N hN
    rw [Set.mem_singleton_iff] at hN
    exact hN ▸ close_10403
  · rw [mixedRsaGen_mass_10403]
    norm_num

private theorem not_modulusFactoring_mixedRsa_via_totient_succWithin :
    ¬ Game.SuccWithin (modulusFactoringGame fun k => (mixedRsaGen k).map RSADesc.modulus)
        (fun _ (_ : Unit) F => F = totientToFactor (factorToTotient fermatFactorAdversary))
        (fun _ _ => (1 / 3 : ℝ≥0)) := by
  intro hfac
  have htot := totientGame_succWithin_of_modulusFactoringGame_within
    (TWithin := fun _ (_ : Unit) T => T = factorToTotient fermatFactorAdversary)
    mixedRsaGen hfac (fun _ _ => ()) fun _ _ _ h => h ▸ rfl
  have hbound : (2 : ℝ≥0)⁻¹ ≤
      Game.succProbability (totientGame mixedRsaGen (factorToTotient fermatFactorAdversary) 0) := by
    rw [totientGame_factorToTotient, ← mixedRsaGen_mass_10403]
    refine succProbability_modulusFactoringGame_fermatFactor_ge_toOuterMeasure
      (fun k => (mixedRsaGen k).map RSADesc.modulus) 0 {10403} ?_
    intro N hN
    rw [Set.mem_singleton_iff] at hN
    exact hN ▸ close_10403
  exact absurd (hbound.trans (htot 0 () _ rfl)) (by norm_num)

end CslibFrontierTests.Crypto.ConcreteFactoring
