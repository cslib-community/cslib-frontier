/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module

import CslibFrontier.Crypto.Computational.Factoring.Concrete
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked tests for concrete factoring bounds and quantitative factoring attacks

Exercises `Cslib.Crypto.WithinModulusTime`, `WithinFactorTime`, `withinModulusTime_mono`,
`modulusFactoringGame_succWithin_of_totientGame`, `totientGame_succWithin_of_modulusFactoringGame`,
`sharedPrimeModuliGame`, `knownCompanionGcdAdversary`, `fermatFactorAdversary`,
`fermatFactorLinearAdversary`, and `rhoFactorAdversary` on explicit numerical moduli and
partial-mass distributions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteFactoring

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Prime, RSA, and modulus-distribution fixtures -/

private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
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

private noncomputable def rsa10403Gen : RSAGen :=
  fun _ => PMF.pure rsa10403

/-! ### 2. `WithinFactorTime` monotonicity and close-prime attacks -/

private theorem withinFactorTime_fermat_mono :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ n, WithinFactorTime (fun _ => 14) n (B n + 5) fermatFactorAdversary := by
  obtain ⟨B, hB, hwithin⟩ := exists_withinFactorTime_fermatFactorAdversary (.const 14)
  exact ⟨B, hB, fun n => withinModulusTime_mono (Nat.le_add_right _ 5) (hwithin n)⟩

private theorem close_10403 :
    Even (101 + 103) ∧ |(101 : ℝ) - 103| < 2 * ((101 : ℝ) * 103) ^ (1 / 4 : ℝ) := by
  refine ⟨⟨102, by norm_num⟩, ?_⟩
  rw [abs_sub_lt_two_mul_rpow_iff (by positivity)]
  norm_num

private theorem succProb_close_10403_eq_one (n : ℕ) :
    Game.succProbability (modulusFactoringGame (pointGen 10403) fermatFactorAdversary n) = 1 := by
  refine succProbability_modulusFactoringGame_fermatFactor_eq_one (pointGen 10403) n ?_
  intro N hN
  rw [pointGen, PMF.support_pure, Set.mem_singleton_iff] at hN
  exact ⟨101, 103, by norm_num, by norm_num, close_10403.1, close_10403.2, by norm_num [hN]⟩

private theorem not_succWithin_close_10403 :
    ¬ Game.SuccWithin (modulusFactoringGame (pointGen 10403))
        (WithinFactorTime (fun _ => 14)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨B, _, hB⟩ := exists_withinFactorTime_fermatFactorAdversary (.const 14)
  refine not_modulusFactoring_succWithin_of_closePrimes 0 (B 0) {10403} ?_ (hB 0) ?_
  · intro N hN
    rw [Set.mem_singleton_iff] at hN
    exact ⟨101, 103, by norm_num, by norm_num, close_10403.1, close_10403.2, by norm_num [hN]⟩
  · have hmass : ((pointGen 10403 0).toOuterMeasure {10403}).toNNReal = 1 := by
      simp [pointGen, PMF.toOuterMeasure_pure_apply]
    rw [hmass]
    norm_num

private theorem not_hard_close_10403 : ¬ ModulusFactoringHard (pointGen 10403) := by
  refine not_modulusFactoringHard_of_closePrimes fun _ N hN => ?_
  rw [pointGen, PMF.support_pure, Set.mem_singleton_iff] at hN
  exact ⟨101, 103, by norm_num, by norm_num, close_10403.1, close_10403.2, by norm_num [hN]⟩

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
  exact ⟨101, 103, by norm_num, by norm_num, close_10403.1, close_10403.2, by norm_num [hN]⟩

private theorem not_succWithin_mixedCloseGen :
    ¬ Game.SuccWithin (modulusFactoringGame mixedCloseGen)
        (WithinFactorTime (fun _ => 14)) (fun _ _ => (1 / 3 : ℝ≥0)) := by
  obtain ⟨B, _, hB⟩ := exists_withinFactorTime_fermatFactorAdversary (.const 14)
  refine not_modulusFactoring_succWithin_of_closePrimes 0 (B 0) {10403} ?_ (hB 0) ?_
  · intro N hN
    rw [Set.mem_singleton_iff] at hN
    exact ⟨101, 103, by norm_num, by norm_num, close_10403.1, close_10403.2, by norm_num [hN]⟩
  · rw [mixedCloseGen_mass_10403 0]
    norm_num

private theorem fermatFactor_303_fails :
    fermatFactor 303 = (22, 13) ∧ (22 : ℕ) * 13 ≠ 303 := by
  refine ⟨?_, by decide⟩
  norm_num [fermatFactor, factorOfTotient]

/-! ### 3. Shared-prime pairwise and known-companion GCD attacks -/

private theorem succProb_sharedPair_eq_one (n : ℕ) :
    Game.succProbability (sharedPrimeModuliGame sharedPairGen sharedPrimeGcdAdversary n) = 1 := by
  refine succProbability_sharedPrimeModuliGame_gcd_eq_one sharedPairGen n ?_
  intro pair hpair
  rw [sharedPairGen, PMF.support_pure, Set.mem_singleton_iff] at hpair
  refine ⟨101, 103, 107, by norm_num, prime_103, prime_107, by norm_num, ?_⟩
  simp [hpair]

private theorem not_sharedPair_succWithin_half :
    ¬ Game.SuccWithin (sharedPrimeModuliGame sharedPairGen)
        (fun _ (_ : Unit) A =>
          IsPPTOn (encProd encUnary (encProd encNat encNat)) encNat fun x => A x.1 x.2)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_sharedPrimeModuli_succWithin_lt 0 () ?_ isPPTOn_sharedPrimeGcdAdversary (by norm_num)
  intro pair hpair
  rw [sharedPairGen, PMF.support_pure, Set.mem_singleton_iff] at hpair
  refine ⟨101, 103, 107, by norm_num, prime_103, prime_107, by norm_num, ?_⟩
  simp [hpair]

private def companion10807 : ℕ → ℕ :=
  fun _ => 10807

private theorem succProb_knownCompanion_eq_one (n : ℕ) :
    Game.succProbability (modulusFactoringGame (pointGen 10403)
      (knownCompanionGcdAdversary companion10807) n) = 1 := by
  refine succProbability_modulusFactoringGame_knownCompanionGcd_eq_one
    (pointGen 10403) companion10807 n ?_
  intro N hN
  rw [pointGen, PMF.support_pure, Set.mem_singleton_iff] at hN
  exact ⟨101, 103, 107, by norm_num, prime_103, prime_107, by norm_num, by norm_num [hN],
    by norm_num [companion10807]⟩

private theorem not_succWithin_knownCompanion :
    ¬ Game.SuccWithin (modulusFactoringGame (pointGen 10403))
        (WithinFactorTime (fun _ => 14)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨B, _, hB⟩ := exists_withinFactorTime_knownCompanionGcdAdversary
    (M₀ := companion10807) (by unfold companion10807; fun_prop) (.const 14)
  refine not_modulusFactoring_succWithin_of_sharedPrime companion10807 0 (B 0) {10403} ?_ (hB 0) ?_
  · intro N hN
    rw [Set.mem_singleton_iff] at hN
    exact ⟨101, 103, 107, by norm_num, prime_103, prime_107, by norm_num, by norm_num [hN],
      by norm_num [companion10807]⟩
  · have hmass : ((pointGen 10403 0).toOuterMeasure {10403}).toNNReal = 1 := by
      simp [pointGen, PMF.toOuterMeasure_pure_apply]
    rw [hmass]
    norm_num

private theorem not_hard_knownCompanion : ¬ ModulusFactoringHard (pointGen 10403) := by
  refine not_modulusFactoringHard_of_sharedPrime
    (M₀ := companion10807) (by unfold companion10807; fun_prop) fun _ N hN => ?_
  rw [pointGen, PMF.support_pure, Set.mem_singleton_iff] at hN
  exact ⟨101, 103, 107, by norm_num, prime_103, prime_107, by norm_num, by norm_num [hN],
    by norm_num [companion10807]⟩

/-! ### 4. Linear-relation Fermat factoring attack (`15251 = 101 * 151`, `3 * 101 ≈ 2 * 151`) -/

private theorem linear_15251 :
    Nat.Coprime (2 * 3) 151 ∧ Nat.Coprime (2 * 2) 101 ∧
      |(3 : ℝ) * 101 - 2 * 151| < (4 * (3 : ℝ) * 2 * 101 * 151) ^ (1 / 4 : ℝ) := by
  refine ⟨by decide, by decide, ?_⟩
  norm_num
  have hpow : (1 : ℝ) < (366024 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  exact hpow

private theorem succProb_linear_15251_eq_one (n : ℕ) :
    Game.succProbability
      (modulusFactoringGame (pointGen 15251) (fermatFactorLinearAdversary 3 2) n) = 1 := by
  refine succProbability_modulusFactoringGame_fermatFactorLinear_eq_one
    (pointGen 15251) 3 2 n ?_
  intro N hN
  rw [pointGen, PMF.support_pure, Set.mem_singleton_iff] at hN
  exact ⟨101, 151, by norm_num, by norm_num, linear_15251.1, linear_15251.2.1,
    linear_15251.2.2, by norm_num [hN]⟩

private theorem not_succWithin_linear_15251 :
    ¬ Game.SuccWithin (modulusFactoringGame (pointGen 15251))
        (WithinFactorTime (fun _ => 14)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨B, _, hB⟩ := exists_withinFactorTime_fermatFactorLinearAdversary 3 2 (.const 14)
  refine not_modulusFactoring_succWithin_of_linearRelation 3 2 0 (B 0) {15251} ?_ (hB 0) ?_
  · intro N hN
    rw [Set.mem_singleton_iff] at hN
    exact ⟨101, 151, by norm_num, by norm_num, linear_15251.1, linear_15251.2.1,
      linear_15251.2.2, by norm_num [hN]⟩
  · have hmass : ((pointGen 15251 0).toOuterMeasure {15251}).toNNReal = 1 := by
      simp [pointGen, PMF.toOuterMeasure_pure_apply]
    rw [hmass]
    norm_num

private theorem not_hard_linear_15251 : ¬ ModulusFactoringHard (pointGen 15251) := by
  refine not_modulusFactoringHard_of_linearRelation 3 2 fun _ N hN => ?_
  rw [pointGen, PMF.support_pure, Set.mem_singleton_iff] at hN
  exact ⟨101, 151, by norm_num, by norm_num, linear_15251.1, linear_15251.2.1,
    linear_15251.2.2, by norm_num [hN]⟩

/-! ### 5. Pollard's rho Floyd cycle-detection attack (`15 = 3 * 5`) and step-budget boundary -/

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

private theorem floyd_witness_15 :
    ∃ (_hne : NeZero 15) (p i j : ℕ),
      p ∣ 15 ∧ 1 < p ∧ i < j ∧ j ≤ 2 ∧
      (∀ u v : (ZMod 15)ˣ,
        (u : ZMod 15).val ≡ (v : ZMod 15).val [MOD p] →
          (rhoStep15 15 u : ZMod 15).val ≡ (rhoStep15 15 v : ZMod 15).val [MOD p]) ∧
      ((rhoStep15 15)^[i] (rhoStart15 15) : ZMod 15).val ≡
        ((rhoStep15 15)^[j] (rhoStart15 15) : ZMod 15).val [MOD p] ∧
      (∀ t, 1 ≤ t → t ≤ 2 →
        ((rhoStep15 15)^[t] (rhoStart15 15) : ZMod 15).val ≡
          ((rhoStep15 15)^[2 * t] (rhoStart15 15) : ZMod 15).val [MOD p] →
          (rhoStep15 15)^[t] (rhoStart15 15) ≠ (rhoStep15 15)^[2 * t] (rhoStart15 15)) := by
  refine ⟨inferInstance, 3, 0, 2, by decide, by decide, by decide, le_rfl, rhoStep15_mod3, ?_, ?_⟩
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

private theorem succProb_rho_15_eq_one (n : ℕ) :
    Game.succProbability
      (modulusFactoringGame (pointGen 15)
        (rhoFactorAdversary rhoStep15 rhoStart15 (fun _ => 2)) n) = 1 := by
  refine succProbability_modulusFactoringGame_rho_eq_one_of_floyd
    (pointGen 15) rhoStep15 rhoStart15 (fun _ => 2) n ?_
  intro N hN
  rw [pointGen, PMF.support_pure, Set.mem_singleton_iff] at hN
  subst hN
  exact floyd_witness_15

private theorem not_succWithin_rho_15 :
    ¬ Game.SuccWithin (modulusFactoringGame (pointGen 15))
        (fun _ (_ : Unit) A => A = rhoFactorAdversary rhoStep15 rhoStart15 (fun _ => 2))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_modulusFactoring_succWithin_of_floyd
    rhoStep15 rhoStart15 (fun _ => 2) 0 () {15} ?_ rfl ?_
  · intro N hN
    rw [Set.mem_singleton_iff] at hN
    subst hN
    exact floyd_witness_15
  · have hmass : ((pointGen 15 0).toOuterMeasure {15}).toNNReal = 1 := by
      simp [pointGen, PMF.toOuterMeasure_pure_apply]
    rw [hmass]
    norm_num

private theorem rhoFactor_zero_budget_fails :
    rhoFactorLoop 15 (rhoStep15 15) 0 (rhoStart15 15) (rhoStart15 15) = none ∧
      rhoFactorPure rhoStep15 rhoStart15 (fun _ => 0) 0 15 = (1, 15) := by
  refine ⟨rfl, ?_⟩
  simp [rhoFactorPure, rhoFactorLoop]

/-! ### 6. Concrete `Totient` ↔ `ModulusFactoring` `SuccWithin` transfers -/

private theorem modulusFactoring_succWithin_of_totient_rsa10403
    {ε : ℕ → Unit → ℝ≥0}
    (hsource : Game.SuccWithin (totientGame rsa10403Gen)
      (fun _ (_ : Unit) T =>
        IsPPTOn (encProd encUnary encNat) encNat fun input => T input.1 input.2) ε) :
    Game.SuccWithin (modulusFactoringGame fun k => (rsa10403Gen k).map RSADesc.modulus)
      (fun _ (_ : Unit) F =>
        IsPPTOn (encProd encUnary encNat) (encProd encNat encNat) fun input => F input.1 input.2)
      ε :=
  modulusFactoringGame_succWithin_of_totientGame rsa10403Gen hsource (fun _ _ => ())
    fun _ _ _ hF => isPPTOn_factorToTotient hF

private theorem totient_succWithin_of_modulusFactoring_rsa10403
    {ε : ℕ → Unit → ℝ≥0}
    (hsource : Game.SuccWithin
      (modulusFactoringGame fun k => (rsa10403Gen k).map RSADesc.modulus)
      (fun _ (_ : Unit) F =>
        IsPPTOn (encProd encUnary encNat) (encProd encNat encNat) fun input => F input.1 input.2)
      ε) :
    Game.SuccWithin (totientGame rsa10403Gen)
      (fun _ (_ : Unit) T =>
        IsPPTOn (encProd encUnary encNat) encNat fun input => T input.1 input.2) ε :=
  totientGame_succWithin_of_modulusFactoringGame rsa10403Gen hsource (fun _ _ => ())
    fun _ _ _ hT => isPPTOn_totientToFactor hT

end CslibFrontierTests.Crypto.ConcreteFactoring
