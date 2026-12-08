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

/-!
# Checked tests for quantitative factoring attacks

Exercises `sharedFactorModuliGame`, `knownCompanionGcdAdversary`, `fermatFactorAdversary`,
`fermatFactorLinearAdversary`, and `rhoFactorAdversary` on explicit numerical moduli, a
partial-mass distribution (`mixedCloseGen`, mass `1 / 2` on a close-factor modulus), every Floyd
step budget `B ≥ 2`, and the zero-budget boundary.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteFactoring

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Modulus-distribution fixtures -/

private noncomputable def pointGen (N : ℕ) : ℕ → PMF ℕ :=
  fun _ => PMF.pure N

private theorem pointGen_mass (N n : ℕ) : ((pointGen N n).toOuterMeasure {N}).toNNReal = 1 := by
  simp [pointGen, PMF.toOuterMeasure_pure_apply]

private noncomputable def mixedCloseGen : ℕ → PMF ℕ :=
  fun _ => PMF.uniformOfFinset {10403, 303} (by simp)

private noncomputable def sharedPairGen : ℕ → PMF (ℕ × ℕ) :=
  fun _ => PMF.pure (10403, 10807)

/-! ### 2. Close-factor Fermat attack (`10403 = 101 * 103`) -/

private theorem close_10403 : HasCloseFactors 10403 := by
  refine ⟨101, 103, by norm_num, by norm_num, ⟨102, by norm_num⟩, ?_, by norm_num⟩
  rw [abs_sub_lt_two_mul_rpow_iff (by positivity)]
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

/-- Partial-mass bound: `fermatFactorAdversary` wins on `mixedCloseGen` with probability at least
`1 / 2`, although it fails on the other support point `303`. -/
private theorem succProb_mixedCloseGen_ge_half (n : ℕ) :
    (2 : ℝ≥0)⁻¹ ≤
      Game.succProbability (modulusFactoringGame mixedCloseGen fermatFactorAdversary n) := by
  rw [← mixedCloseGen_mass_10403 n]
  refine succProbability_modulusFactoringGame_fermatFactor_ge_toOuterMeasure
    mixedCloseGen n {10403} ?_
  intro N hN
  rw [Set.mem_singleton_iff] at hN
  exact hN ▸ close_10403

private theorem not_hard_mixedCloseGen : ¬ ModulusFactoringHard mixedCloseGen := by
  refine not_modulusFactoringHard_of_closeFactors (fun _ => {10403}) ?_ ?_
  · intro _ N hN
    rw [Set.mem_singleton_iff] at hN
    exact hN ▸ close_10403
  · simp_rw [mixedCloseGen_mass_10403]
    exact not_negligible_const (by positivity)

/-! ### 3. Shared-factor pairwise and known-companion GCD attacks -/

private theorem one_le_succProb_sharedPair (n : ℕ) :
    (1 : ℝ≥0) ≤
      Game.succProbability (sharedFactorModuliGame sharedPairGen sharedFactorGcdAdversary n) := by
  have hmass : ((sharedPairGen n).toOuterMeasure {(10403, 10807)}).toNNReal = 1 := by
    simp [sharedPairGen, PMF.toOuterMeasure_pure_apply]
  rw [← hmass]
  refine succProbability_sharedFactorModuliGame_gcd_ge_toOuterMeasure sharedPairGen n _ ?_
  intro pair hpair
  rw [Set.mem_singleton_iff] at hpair
  exact ⟨101, 103, 107, by norm_num, by norm_num, by norm_num, by decide, by simp [hpair],
    by simp [hpair]⟩

private def companion10403 : ℕ → ℕ :=
  fun _ => 10403

/-- `succProbability_modulusFactoringGame_pure_eq_one` on the point distribution at
`1717 = 101 * 17` with companion `10403 = 101 * 103`. -/
private theorem succProb_knownCompanion_1717_eq_one (n : ℕ) :
    Game.succProbability (modulusFactoringGame (pointGen 1717)
      (knownCompanionGcdAdversary companion10403) n) = 1 := by
  refine succProbability_modulusFactoringGame_pure_eq_one (pointGen 1717)
    (fun k N => (Nat.gcd N (companion10403 k), N / Nat.gcd N (companion10403 k))) n ?_
  intro N hN
  rw [pointGen, PMF.support_pure, Set.mem_singleton_iff] at hN
  subst hN
  simp only [companion10403]
  decide

private theorem not_hard_knownCompanion_1717 : ¬ ModulusFactoringHard (pointGen 1717) := by
  refine not_modulusFactoringHard_of_sharedFactor
    (M₀ := companion10403) (by unfold companion10403; fun_prop) (fun _ => {1717}) ?_ ?_
  · intro _ N hN
    rw [Set.mem_singleton_iff] at hN
    exact ⟨101, 17, 103, by norm_num, by norm_num, by decide, by norm_num [hN],
      by norm_num [companion10403]⟩
  · simp_rw [pointGen_mass]
    exact not_negligible_const one_ne_zero

/-! ### 4. Linear-relation Fermat factoring attack (`15251 = 101 * 151`, `3 * 101 ≈ 2 * 151`) -/

private theorem linear_15251 : HasLinearCloseFactors 3 2 15251 := by
  refine ⟨101, 151, by norm_num, by norm_num, by decide, by decide, ?_, by norm_num⟩
  norm_num
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

private theorem not_hard_linear_15251 : ¬ ModulusFactoringHard (pointGen 15251) := by
  refine not_modulusFactoringHard_of_linearRelation 3 2 (fun _ => {15251}) ?_ ?_
  · intro _ N hN
    rw [Set.mem_singleton_iff] at hN
    exact hN ▸ linear_15251
  · simp_rw [pointGen_mass]
    exact not_negligible_const one_ne_zero

/-! ### 5. Pollard's rho Floyd cycle-detection attack (`15 = 3 * 5`) -/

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

/-- `rhoFactorAdversary` factors `15` with probability `1` for every step budget `B ≥ 2`. -/
private theorem succProb_rho_15 {B : ℕ} (hB : 2 ≤ B) (n : ℕ) :
    (1 : ℝ≥0) ≤
      Game.succProbability
        (modulusFactoringGame (pointGen 15) (rhoFactorAdversary rhoStep15 rhoStart15 (fun _ => B))
          n) := by
  rw [← pointGen_mass 15 n]
  refine succProbability_modulusFactoringGame_rho_ge_toOuterMeasure
    (pointGen 15) rhoStep15 rhoStart15 (fun _ => B) n {15} ?_
  intro N hN
  rw [Set.mem_singleton_iff] at hN
  subst hN
  exact floyd_witness_15 hB

private theorem rhoFactor_zero_budget_fails :
    rhoFactorLoop 15 (rhoStep15 15) 0 (rhoStart15 15) (rhoStart15 15) = none ∧
      rhoFactorPure rhoStep15 rhoStart15 (fun _ => 0) 0 15 = (1, 15) := by
  refine ⟨rfl, ?_⟩
  simp [rhoFactorPure, rhoFactorLoop]

end CslibFrontierTests.Crypto.ConcreteFactoring
