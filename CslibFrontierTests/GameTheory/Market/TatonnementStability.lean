/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Market.ContinuousTatonnement
public import CslibFrontier.GameTheory.Market.ScarfInstability
public import CslibFrontier.GameTheory.Market.TatonnementMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regression tests for tâtonnement map, gross substitutes, and Scarf's counterexample

Non-vacuous concrete witnesses verifying:
1. `gndPriceMap` fixed points and price-raising step on a 2-good system (`TatonnementMap`).
2. Strict negative Arrow–Block–Hurwicz Lyapunov derivative, sphere conservation, and global
   convergence to the equilibrium ray `![7, 10]` for an asymmetric 2-good Cobb–Douglas economy
   starting at `![1, 1]` (`ContinuousTatonnement`).
3. Both conservation laws (`∑ p_j^2 = 14`, `∏ p_j = 6`), exact excess demand at `![1, 2, 3]`,
   equilibrium ray `![2, 2, 2]`, and global non-convergence in Scarf's 1960 3-good Leontief
   economy (`ScarfInstability`).
-/

public section

namespace CslibFrontierTests.GameTheory.Market.TatonnementStability

open Cslib.GameTheory.Market
open Filter Finset Set
open scoped Topology

section GNDPriceMapTests

def twoGoodZ (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 1 - p 0, p 0 - p 1]

private lemma twoGoodZ_continuousOn : ContinuousOn twoGoodZ (priceSimplex (Fin 2)) := by
  refine continuousOn_pi.2 fun g => ?_
  fin_cases g
  · exact ((continuous_apply 1).sub (continuous_apply 0)).continuousOn
  · exact ((continuous_apply 0).sub (continuous_apply 1)).continuousOn

private lemma twoGoodZ_walras (p : Fin 2 → ℝ) : expenditure p (twoGoodZ p) ≤ 0 := by
  rw [expenditure_eq_sum, Fin.sum_univ_two]
  simp only [twoGoodZ, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (p 0 - p 1)]

/-- `![1 / 2, 1 / 2]` is a fixed point of `gndPriceMap twoGoodZ` and a Walrasian equilibrium. -/
theorem twoGoodZ_fixedPt_and_equilibrium :
    let pEq : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    pEq ∈ priceSimplex (Fin 2) ∧
      Function.IsFixedPt (gndPriceMap twoGoodZ) pEq ∧
      IsWalrasianEquilibrium twoGoodZ pEq := by
  dsimp only
  have hp_mem : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ priceSimplex (Fin 2) := by
    refine ⟨fun g => ?_, ?_⟩
    · fin_cases g <;> norm_num
    · rw [Fin.sum_univ_two]
      norm_num
  have hnonpos : ∀ g : Fin 2, twoGoodZ ![1 / 2, 1 / 2] g ≤ 0 := fun g => by
    fin_cases g <;> simp [twoGoodZ]
  have hfix : Function.IsFixedPt (gndPriceMap twoGoodZ) ![1 / 2, 1 / 2] :=
    (isFixedPt_gndPriceMap_iff (twoGoodZ_walras _)).2 hnonpos
  have heq : IsWalrasianEquilibrium twoGoodZ ![1 / 2, 1 / 2] :=
    (isWalrasianEquilibrium_iff_isFixedPt_gndPriceMap
      (fun g => by fin_cases g <;> norm_num) (twoGoodZ_walras _)).2 hfix
  exact ⟨hp_mem, hfix, heq⟩

/-- At `![1 / 3, 2 / 3]`, `gndPriceMap twoGoodZ` strictly raises the price of the over-demanded
first good to `1 / 2` and stays in `priceSimplex (Fin 2)`. -/
theorem twoGoodZ_off_eq_step :
    let pOff : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    pOff ∈ priceSimplex (Fin 2) ∧
      ¬ Function.IsFixedPt (gndPriceMap twoGoodZ) pOff ∧
      gndPriceMap twoGoodZ pOff ∈ priceSimplex (Fin 2) ∧
      gndPriceMap twoGoodZ pOff 0 = 1 / 2 ∧
      gndPriceMap twoGoodZ pOff 1 = 1 / 2 := by
  dsimp only
  have hp_mem : (![1 / 3, 2 / 3] : Fin 2 → ℝ) ∈ priceSimplex (Fin 2) := by
    refine ⟨fun g => ?_, ?_⟩
    · fin_cases g <;> norm_num
    · rw [Fin.sum_univ_two]
      norm_num
  have hnot : ¬ Function.IsFixedPt (gndPriceMap twoGoodZ) ![1 / 3, 2 / 3] := by
    intro hfix
    have hle := (isFixedPt_gndPriceMap_iff (twoGoodZ_walras _)).1 hfix 0
    simp only [twoGoodZ, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  have hsum_max :
      (∑ k : Fin 2, max (twoGoodZ ![1 / 3, 2 / 3] k) 0) = 1 / 3 := by
    rw [Fin.sum_univ_two]
    simp only [twoGoodZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hg0 : gndPriceMap twoGoodZ ![1 / 3, 2 / 3] 0 = 1 / 2 := by
    rw [gndPriceMap_apply, hsum_max]
    simp only [twoGoodZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hg1 : gndPriceMap twoGoodZ ![1 / 3, 2 / 3] 1 = 1 / 2 := by
    rw [gndPriceMap_apply, hsum_max]
    simp only [twoGoodZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hp_mem, hnot, gndPriceMap_mapsTo twoGoodZ hp_mem, hg0, hg1⟩

/-- `exists_isFixedPt_gndPriceMap` and `exists_excessDemand_le_zero_of_gndPriceMap` find the
unique simplex equilibrium `![1 / 2, 1 / 2]` for `twoGoodZ`. -/
theorem twoGoodZ_exists_gnd_fixedPt :
    ∃ p ∈ priceSimplex (Fin 2), Function.IsFixedPt (gndPriceMap twoGoodZ) p ∧
      p 0 = 1 / 2 ∧ p 1 = 1 / 2 := by
  obtain ⟨p, hp, hfix⟩ := exists_isFixedPt_gndPriceMap twoGoodZ_continuousOn
  have hle := (isFixedPt_gndPriceMap_iff (twoGoodZ_walras p)).1 hfix
  have h0 : twoGoodZ p 0 ≤ 0 := hle 0
  have h1 : twoGoodZ p 1 ≤ 0 := hle 1
  simp only [twoGoodZ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hsum : p 0 + p 1 = 1 := by simpa only [Fin.sum_univ_two] using hp.2
  exact ⟨p, hp, hfix, by linarith, by linarith⟩

end GNDPriceMapTests

section CobbDouglasStabilityTests

noncomputable def cd2x2Market : CobbDouglasExchangeMarket (Fin 2) (Fin 2) where
  endowment := ![![2, 1], ![1, 2]]
  weight := ![![1 / 2, 1 / 2], ![1 / 3, 2 / 3]]
  endowment_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num
  weight_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num
  sum_weight i := by fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num

private lemma cd2x2_pHat_eq :
    IsWalrasianEquilibrium cd2x2Market.excessDemandFn ![7, 10] := by
  refine ⟨fun g => by fin_cases g <;> dsimp only <;> norm_num, fun g => ?_⟩
  rw [cd2x2Market.excessDemandFn_eq, ExchangeMarket.totalSupply_eq_sum]
  fin_cases g <;> dsimp only <;> rw [Fin.sum_univ_two, Fin.sum_univ_two] <;>
    simp only [cd2x2Market, CobbDouglasExchangeMarket.toExchangeMarket_endowment,
      expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue] <;> norm_num

private lemma cd2x2_p0_excessDemand :
    cd2x2Market.excessDemandFn ![1, 1] = ![-1 / 2, 1 / 2] := by
  funext g
  rw [cd2x2Market.excessDemandFn_eq, ExchangeMarket.totalSupply_eq_sum]
  fin_cases g <;> dsimp only <;> rw [Fin.sum_univ_two, Fin.sum_univ_two] <;>
    simp only [cd2x2Market, CobbDouglasExchangeMarket.toExchangeMarket_endowment,
      expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue] <;> norm_num

/-- End-to-end Cobb–Douglas regression test: starting from `![1, 1]` under unit adjustment speed,
the unique trajectory conserves `‖p(t)‖² = 2`, has Arrow–Block–Hurwicz Lyapunov derivative `-3 < 0`
at `t = 0` relative to `![7, 10]`, and converges to a positive multiple of `![7, 10]`. -/
theorem cd2x2_tatonnement_lyapunov_and_convergence :
    ∃ p : ℝ → Fin 2 → ℝ, p 0 = ![1, 1] ∧
      IsContinuousTatonnementOn cd2x2Market.excessDemandFn (fun _ z => z) (Set.Ici 0) p ∧
      (∀ t ≥ 0, ∑ g : Fin 2, p t g ^ 2 = 2) ∧
      HasDerivAt (fun τ => ∑ g : Fin 2, (p τ g - (![7, 10] : Fin 2 → ℝ) g) ^ 2) (-3) 0 ∧
      ∃ r : ℝ, 0 < r ∧ Tendsto p atTop (𝓝 (r • (![7, 10] : Fin 2 → ℝ))) := by
  have hend : ∀ i g : Fin 2, 0 < cd2x2Market.endowment i g := fun i g => by
    fin_cases i <;> fin_cases g <;> norm_num [cd2x2Market]
  have hw : ∀ i g : Fin 2, 0 < cd2x2Market.weight i g := fun i g => by
    fin_cases i <;> fin_cases g <;> norm_num [cd2x2Market]
  have hp0 : (![1, 1] : Fin 2 → ℝ) ∈ posOrthant (Fin 2) := fun g => by
    fin_cases g <;> norm_num
  obtain ⟨pHat, heq, p, hp_at0, hode1, hp_pos, _, c, hc, hlim⟩ :=
    cd2x2Market.existsUnique_tatonnement_and_tendsto hend hw (fun _ => one_pos) hp0
  have hode : IsContinuousTatonnementOn cd2x2Market.excessDemandFn (fun _ z => z) (Set.Ici 0) p :=
    fun t ht g => by simpa only [one_mul] using hode1 t ht g
  have hsum_sq : ∀ t ≥ 0, ∑ g : Fin 2, p t g ^ 2 = 2 := fun t ht => by
    have hcon := sum_sq_eq_of_isContinuousTatonnementOn
      cd2x2Market.satisfiesWalrasLaw_excessDemandFn hode hp_pos ht
    have h0 : ∑ g : Fin 2, p 0 g ^ 2 = 2 := by
      rw [hp_at0, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact hcon.trans h0
  have hderiv :
      HasDerivAt (fun τ => ∑ g : Fin 2, (p τ g - (![7, 10] : Fin 2 → ℝ) g) ^ 2) (-3) 0 := by
    have hd := hasDerivAt_sum_sq_sub_of_isContinuousTatonnementOn hode
      cd2x2Market.satisfiesWalrasLaw_excessDemandFn (mem_Ici.2 le_rfl) (hp_pos 0 le_rfl)
      (pHat := ![7, 10])
    have hval : -2 * expenditure (![7, 10] : Fin 2 → ℝ) (cd2x2Market.excessDemandFn (p 0)) =
        -3 := by
      rw [hp_at0, cd2x2_p0_excessDemand, expenditure_eq_sum, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rwa [hval] at hd
  have hGS : IsGrossSubstitutes cd2x2Market.excessDemandFn :=
    cd2x2Market.isGrossSubstitutes_excessDemandFn fun g j _ => ⟨0, hw 0 g, hend 0 j⟩
  obtain ⟨k, hk, hsmul⟩ := hGS.eq_smul_of_isWalrasianEquilibrium
    cd2x2Market.isHomogeneousDegZero_excessDemandFn
    cd2x2Market.satisfiesWalrasLaw_excessDemandFn heq cd2x2_pHat_eq
  refine ⟨p, hp_at0, hode, hsum_sq, hderiv, c * k⁻¹, mul_pos hc (inv_pos.2 hk), ?_⟩
  have hck : c * k⁻¹ * k = c := by rw [mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
  rw [hsmul, smul_smul, hck]
  exact hlim

end CobbDouglasStabilityTests

section ScarfInstabilityTests

/-- Equilibrium ray check: `![2, 2, 2]` is a Walrasian equilibrium and a constant tâtonnement
solution in Scarf's economy. -/
theorem scarf_equilibrium_ray :
    IsWalrasianEquilibrium scarfExcessDemand ![2, 2, 2] ∧
      IsContinuousTatonnementOn scarfExcessDemand (fun _ z => z) univ (fun _ => ![2, 2, 2]) := by
  have heq : IsWalrasianEquilibrium scarfExcessDemand ![2, 2, 2] :=
    isWalrasianEquilibrium_scarfExcessDemand_iff.2
      ⟨fun j => by fin_cases j <;> norm_num, by simp, by simp⟩
  have hode1 := (isWalrasianEquilibrium_iff_const_isContinuousTatonnementOn
    satisfiesWalrasLaw_scarfExcessDemand (fun _ : Fin 3 => one_pos) heq.1).1 heq
  exact ⟨heq, fun t ht g => by simpa only [one_mul] using hode1 t ht g⟩

/-- At `p₀ = ![1, 2, 3]`, Scarf's `LeontiefExchangeMarket` produces the exact excess demand
`![1 / 12, -4 / 15, 3 / 20]` and satisfies both conservation laws and global non-convergence. -/
theorem scarf_nonconvergence_from_123 :
    let p₀ : Fin 3 → ℝ := ![1, 2, 3]
    ¬ IsWalrasianEquilibrium scarfExcessDemand p₀ ∧
      (∀ x : Fin 3 → Fin 3 → ℝ, (∀ i, x i ∈ scarfMarket.toExchangeMarket.demandSet p₀ i) →
        scarfMarket.toExchangeMarket.excessDemand x = ![1 / 12, -4 / 15, 3 / 20]) ∧
      ∃ p : ℝ → Fin 3 → ℝ, p 0 = p₀ ∧
        IsContinuousTatonnementOn scarfExcessDemand (fun _ z => z) (Set.Ici 0) p ∧
        (∀ t ≥ 0, ∑ j : Fin 3, p t j ^ 2 = 14) ∧
        (∀ t ≥ 0, ∏ j : Fin 3, p t j = 6) ∧
        ∀ pStar, ¬ Tendsto p atTop (𝓝 pStar) := by
  dsimp only
  have hp₀ : (![1, 2, 3] : Fin 3 → ℝ) ∈ posOrthant (Fin 3) := fun j => by
    fin_cases j <;> norm_num
  have hnot_eq : ¬ IsWalrasianEquilibrium scarfExcessDemand ![1, 2, 3] := by
    intro heq
    have h01 := (isWalrasianEquilibrium_scarfExcessDemand_iff.1 heq).2.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    norm_num at h01
  have hv0 : (![1, 2, 3] : Fin 3 → ℝ) 0 = 1 := by simp
  have hv1 : (![1, 2, 3] : Fin 3 → ℝ) 1 = 2 := by simp
  have hv2 : (![1, 2, 3] : Fin 3 → ℝ) 2 = 3 := by simp
  have hdem_eq : ∀ x : Fin 3 → Fin 3 → ℝ,
      (∀ i, x i ∈ scarfMarket.toExchangeMarket.demandSet ![1, 2, 3] i) →
      scarfMarket.toExchangeMarket.excessDemand x = ![1 / 12, -4 / 15, 3 / 20] := by
    intro x hx
    rw [scarfMarket_excessDemand_eq hp₀ hx]
    funext j
    fin_cases j
    · change scarfExcessDemand ![1, 2, 3] 0 = (![1 / 12, -4 / 15, 3 / 20] : Fin 3 → ℝ) 0
      have ha : (0 : Fin 3) + 1 = 1 := by decide
      have hs : (0 : Fin 3) - 1 = 2 := by decide
      rw [scarfExcessDemand_apply, ha, hs, hv0, hv1, hv2]
      have hr : (![1 / 12, -4 / 15, 3 / 20] : Fin 3 → ℝ) 0 = 1 / 12 := by simp
      rw [hr]
      norm_num
    · change scarfExcessDemand ![1, 2, 3] 1 = (![1 / 12, -4 / 15, 3 / 20] : Fin 3 → ℝ) 1
      have ha : (1 : Fin 3) + 1 = 2 := by decide
      have hs : (1 : Fin 3) - 1 = 0 := by decide
      rw [scarfExcessDemand_apply, ha, hs, hv0, hv1, hv2]
      have hr : (![1 / 12, -4 / 15, 3 / 20] : Fin 3 → ℝ) 1 = -4 / 15 := by simp
      rw [hr]
      norm_num
    · change scarfExcessDemand ![1, 2, 3] 2 = (![1 / 12, -4 / 15, 3 / 20] : Fin 3 → ℝ) 2
      have ha : (2 : Fin 3) + 1 = 0 := by decide
      have hs : (2 : Fin 3) - 1 = 1 := by decide
      rw [scarfExcessDemand_apply, ha, hs, hv0, hv1, hv2]
      have hr : (![1 / 12, -4 / 15, 3 / 20] : Fin 3 → ℝ) 2 = 3 / 20 := by simp
      rw [hr]
      norm_num
  have hne : ¬ ((![1, 2, 3] : Fin 3 → ℝ) 0 = (![1, 2, 3] : Fin 3 → ℝ) 1 ∧
      (![1, 2, 3] : Fin 3 → ℝ) 1 = (![1, 2, 3] : Fin 3 → ℝ) 2) := by
    rw [hv0, hv1, hv2]
    norm_num
  obtain ⟨p, hp0, hode, _, hsum, hprod, hnot_lim⟩ := exists_scarf_tatonnement_not_tendsto hp₀ hne
  have hsum14 : ∀ t ≥ 0, ∑ j : Fin 3, p t j ^ 2 = 14 := fun t ht => by
    have h := hsum t ht
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hv0, hv1, hv2] at h
    norm_num at h
    rwa [Fin.sum_univ_three]
  have hprod6 : ∀ t ≥ 0, ∏ j : Fin 3, p t j = 6 := fun t ht => by
    have h := hprod t ht
    rw [Fin.prod_univ_three, Fin.prod_univ_three, hv0, hv1, hv2] at h
    norm_num at h
    rwa [Fin.prod_univ_three]
  exact ⟨hnot_eq, hdem_eq, p, hp0, hode, hsum14, hprod6, hnot_lim⟩

end ScarfInstabilityTests

end CslibFrontierTests.GameTheory.Market.TatonnementStability
