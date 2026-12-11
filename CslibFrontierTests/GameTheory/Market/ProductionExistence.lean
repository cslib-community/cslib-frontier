/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Market.ProductionExistence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for Arrow–Debreu equilibrium existence with production

* **Diminishing-returns labor-and-good economy (`laborOutputEconomy`):** two consumers with
  non-orthant consumption sets `[-1, ∞) × [0, ∞)` (allowing negative labor supply up to `1` unit),
  fractional profit shares `1/3` and `2/3`, and a convex diminishing-returns firm `y 1 ^ 2 ≤ -y 0`;
  checks existence of a competitive equilibrium `(x, y, p)` via
  `ProductionEconomy.exists_isCompetitiveEquilibrium` with strictly positive prices, strictly
  positive firm profit, Pareto optimality, and share-weighted core membership.
* **Sharpness counterexample 1 (`reversibleTwoFirmEconomy`):** satisfies Arrow–Debreu Assumptions
  I.a, I.b (if inputs are distinct), and II except irreversibility I.c (`Y ∩ (-Y) = {0}` fails);
  attainable production is unbounded.
* **Sharpness counterexample 2 (`freeProductionEconomy`):** satisfies I.a and II–IV except no free
  production I.b (`Y ∩ ℝ_+^G = {0}` fails); no competitive equilibrium exists.
-/

public section

namespace CslibFrontierTests.GameTheory.Market.ProductionExistence

open Cslib.GameTheory.Market
open Finset Set

section LaborOutputWitness

/-- Two-consumer, one-firm, two-good Arrow–Debreu production economy where good `0` may be supplied
as labor down to `-1` (`consumptionSet _ = [-1, ∞) × [0, ∞)`) and the firm transforms good `0` into
good `1` with diminishing returns `y 1 ^ 2 ≤ -y 0`. -/
noncomputable def laborOutputEconomy : ProductionEconomy (Fin 2) (Fin 1) (Fin 2) where
  consumptionSet _ := {x : Fin 2 → ℝ | -1 ≤ x 0 ∧ 0 ≤ x 1}
  utility i x := match i with
    | 0 => x 0 + 2 * x 1
    | 1 => 2 * x 0 + x 1
  endowment i := match i with
    | 0 => ![1, 1]
    | 1 => ![1, 2]
  productionSet _ := {y : Fin 2 → ℝ | y 0 ≤ 0 ∧ (max 0 (y 1)) ^ 2 ≤ -y 0}
  share i _ := match i with
    | 0 => 1 / 3
    | 1 => 2 / 3
  share_nonneg i _ := by fin_cases i <;> norm_num
  share_sum _ := by norm_num [Fin.sum_univ_two]

private lemma isClosed_laborConsumptionSet :
    IsClosed {x : Fin 2 → ℝ | -1 ≤ x 0 ∧ 0 ≤ x 1} :=
  (isClosed_Ici.preimage (continuous_apply 0)).inter (isClosed_Ici.preimage (continuous_apply 1))

private lemma convex_laborConsumptionSet :
    Convex ℝ {x : Fin 2 → ℝ | -1 ≤ x 0 ∧ 0 ≤ x 1} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [hx.1, hy.1]

private lemma isClosed_diminishingProdSet :
    IsClosed {y : Fin 2 → ℝ | y 0 ≤ 0 ∧ (max 0 (y 1)) ^ 2 ≤ -y 0} := by
  have hEq : {y : Fin 2 → ℝ | y 0 ≤ 0 ∧ (max 0 (y 1)) ^ 2 ≤ -y 0} =
      ((fun y : Fin 2 → ℝ => y 0) ⁻¹' Iic 0) ∩
      ((fun y : Fin 2 → ℝ => (max 0 (y 1)) ^ 2 + y 0) ⁻¹' Iic 0) := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun ⟨h0, h1⟩ => ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ => ⟨h0, by linarith⟩⟩
  rw [hEq]
  refine (isClosed_Iic.preimage (continuous_apply 0)).inter (isClosed_Iic.preimage ?_)
  exact ((continuous_const.max (continuous_apply 1)).pow 2).add (continuous_apply 0)

private lemma convex_diminishingProdSet :
    Convex ℝ {y : Fin 2 → ℝ | y 0 ≤ 0 ∧ (max 0 (y 1)) ^ 2 ≤ -y 0} := by
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.1)
    (mul_nonpos_of_nonneg_of_nonpos hb hy.1), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hmax_le : max 0 (a * x 1 + b * y 1) ≤ a * max 0 (x 1) + b * max 0 (y 1) :=
    max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  have hmax_nn : 0 ≤ max 0 (a * x 1 + b * y 1) := le_max_left _ _
  have hsq_le : (max 0 (a * x 1 + b * y 1)) ^ 2 ≤ (a * max 0 (x 1) + b * max 0 (y 1)) ^ 2 :=
    pow_le_pow_left₀ hmax_nn hmax_le 2
  have hconv_sq : (a * max 0 (x 1) + b * max 0 (y 1)) ^ 2 ≤
      a * (max 0 (x 1)) ^ 2 + b * (max 0 (y 1)) ^ 2 := by
    have hdiff : 0 ≤ a * b * (max 0 (x 1) - max 0 (y 1)) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have ha_eq : a ^ 2 = a - a * b := by
      calc
        a ^ 2 = a * (a + b) - a * b := by ring
        _ = a - a * b := by rw [hab, mul_one]
    have hb_eq : b ^ 2 = b - a * b := by
      calc
        b ^ 2 = b * (a + b) - a * b := by ring
        _ = b - a * b := by rw [hab, mul_one]
    nlinarith
  have hy_lin : a * (max 0 (x 1)) ^ 2 + b * (max 0 (y 1)) ^ 2 ≤ -(a * x 0 + b * y 0) := by
    nlinarith [hx.2, hy.2]
  exact hsq_le.trans (hconv_sq.trans hy_lin)

theorem laborOutputEconomy_lns :
    ∀ i, IsLocallyNonsatiatedOn (laborOutputEconomy.consumptionSet i)
      (laborOutputEconomy.utility i) := by
  intro i x hx ε hε
  refine ⟨x + ![0, ε / 2], ⟨by simpa using hx.1, ?_⟩, fun g => ?_, ?_⟩
  · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith [hx.2]
  · fin_cases g
    · simp [hε]
    · simp [abs_of_pos (half_pos hε), hε]
  · fin_cases i <;>
      · simp only [laborOutputEconomy, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith

theorem laborOutputEconomy_exists_equilibrium :
    ∃ (x : Fin 2 → Fin 2 → ℝ) (y : Fin 1 → Fin 2 → ℝ) (p : Fin 2 → ℝ),
      p ∈ priceSimplex (Fin 2) ∧ laborOutputEconomy.IsCompetitiveEquilibrium x y p ∧
      laborOutputEconomy.IsParetoOptimal x y ∧ laborOutputEconomy.IsInCore x y ∧
      0 < p 0 ∧ 0 < p 1 ∧ 0 < expenditure p (y 0) := by
  have htot : ∀ y : Fin 1 → Fin 2 → ℝ, ProductionEconomy.totalProduction y = y 0 := fun y => by
    ext g; rw [ProductionEconomy.totalProduction_eq_sum]; simp
  have hy1_le : ∀ y : Fin 2 → ℝ, y ∈ laborOutputEconomy.productionSet 0 → y 0 = 0 → y 1 ≤ 0 :=
    fun y hy hy0 => by
      have hsq : (max 0 (y 1)) ^ 2 ≤ 0 := by simpa [hy0] using hy.2
      have hm0 : max 0 (y 1) ≤ 0 := by nlinarith [le_max_left (0 : ℝ) (y 1)]
      exact (le_max_right _ _).trans hm0
  have hY_noFree : ∀ v ∈ laborOutputEconomy.aggregateProduction, (∀ g, 0 ≤ v g) → v = 0 := by
    rintro v hv_mem hv_nn
    rw [laborOutputEconomy.mem_aggregateProduction] at hv_mem
    rcases hv_mem with ⟨y, hy, rfl⟩
    rw [htot] at hv_nn ⊢
    have hv0 : y 0 0 = 0 := le_antisymm (hy 0).1 (hv_nn 0)
    have hv1 : y 0 1 = 0 := le_antisymm (hy1_le (y 0) (hy 0) hv0) (hv_nn 1)
    ext g; fin_cases g <;> simp [hv0, hv1]
  have hY_irrev : ∀ v ∈ laborOutputEconomy.aggregateProduction,
      (-v) ∈ laborOutputEconomy.aggregateProduction → v = 0 := by
    rintro v hv_pos hv_neg
    rw [laborOutputEconomy.mem_aggregateProduction] at hv_pos hv_neg
    rcases hv_pos with ⟨y₁, hy₁, rfl⟩
    rcases hv_neg with ⟨y₂, hy₂, hneg⟩
    rw [htot] at hneg ⊢
    rw [htot] at hneg
    have hv0 : y₁ 0 0 = 0 := le_antisymm (hy₁ 0).1 (by
      have : y₂ 0 0 = -(y₁ 0 0) := (congr_fun hneg 0).symm
      linarith [(hy₂ 0).1])
    have hy20_eq : y₂ 0 0 = 0 := by
      have : y₂ 0 0 = -(y₁ 0 0) := (congr_fun hneg 0).symm
      simpa [hv0] using this
    have hv1 : y₁ 0 1 = 0 := le_antisymm (hy1_le (y₁ 0) (hy₁ 0) hv0) (by
      have : y₂ 0 1 = -(y₁ 0 1) := (congr_fun hneg 1).symm
      linarith [hy1_le (y₂ 0) (hy₂ 0) hy20_eq])
    ext g; fin_cases g <;> simp [hv0, hv1]
  obtain ⟨x, y, p, hp_simplex, heq⟩ := laborOutputEconomy.exists_isCompetitiveEquilibrium
    (fun _ => isClosed_diminishingProdSet)
    (fun _ => convex_diminishingProdSet)
    (fun _ => ⟨le_rfl, by simp⟩)
    hY_noFree
    hY_irrev
    (fun _ => isClosed_laborConsumptionSet)
    (fun _ => convex_laborConsumptionSet)
    (fun _ => ⟨![-1, 0], fun x hx g => by
      fin_cases g
      · exact hx.1
      · exact hx.2⟩)
    (fun i => by
      fin_cases i
      · exact ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1))).continuousOn
      · exact ((continuous_const.mul (continuous_apply 0)).add (continuous_apply 1)).continuousOn)
    (fun i x hx => by
      refine ⟨x + ![0, 1], ⟨by simpa using hx.1, ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith [hx.2]
      · fin_cases i <;>
          · simp only [laborOutputEconomy, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith)
    (fun i x y _ _ hlt t ht_pos _ => by
      fin_cases i <;>
        · simp only [laborOutputEconomy, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
          nlinarith)
    (fun i => ⟨![0, 0], ⟨by norm_num, by norm_num⟩, fun g => by
      fin_cases i <;> fin_cases g <;> norm_num [laborOutputEconomy]⟩)
  have ⟨_, hsup, hdem, _, _⟩ := heq
  have ⟨hx0_feas, hx0_opt⟩ := mem_demandSetOn.1 (laborOutputEconomy.mem_demandSet.1 (hdem 0))
  have hx0_mem : x 0 ∈ laborOutputEconomy.consumptionSet 0 := hx0_feas.1
  have hp_pos : ∀ g : Fin 2, 0 < p g := fun g => by
    refine lt_of_le_of_ne (hp_simplex.1 g) ?_
    intro hpg_eq
    let x' : Fin 2 → ℝ := fun k => x 0 k + if k = g then 1 else 0
    have hx'_mem : x' ∈ laborOutputEconomy.consumptionSet 0 := by
      refine ⟨?_, ?_⟩ <;> dsimp [x'] <;> split_ifs <;> linarith [hx0_mem.1, hx0_mem.2]
    have hx'_exp : expenditure p x' ≤ laborOutputEconomy.income p y 0 := by
      have hexp_eq : expenditure p x' = expenditure p (x 0) := by
        fin_cases g <;> (dsimp at hpg_eq; simp [x', expenditure_eq_sum, Fin.sum_univ_two, ← hpg_eq])
      exact hexp_eq ▸ hx0_feas.2
    have hu_lt : laborOutputEconomy.utility 0 (x 0) < laborOutputEconomy.utility 0 x' := by
      fin_cases g <;> simp [laborOutputEconomy, x']
    linarith [hx0_opt x' ⟨hx'_mem, hx'_exp⟩]
  have hp0_pos : 0 < p 0 := hp_pos 0
  have hp1_pos : 0 < p 1 := hp_pos 1
  have hprof_pos : 0 < expenditure p (y 0) := by
    let t : ℝ := p 1 / (2 * p 0)
    have ht_pos : 0 < t := div_pos hp1_pos (by linarith)
    let y' : Fin 2 → ℝ := ![-(t ^ 2), t]
    have hy'_mem : y' ∈ laborOutputEconomy.productionSet 0 := by
      refine ⟨by dsimp [y']; linarith [sq_nonneg t], ?_⟩
      dsimp [y']
      rw [max_eq_right ht_pos.le]
      simp
    have hy'_exp : 0 < expenditure p y' := by
      have hmul : 2 * p 0 * t = p 1 := by
        dsimp [t]
        exact mul_div_cancel₀ (p 1) (by linarith)
      have hexp : expenditure p y' = p 1 * t / 2 := by
        simp only [y', expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith [sq t]
      rw [hexp]
      positivity
    have hy_opt := (laborOutputEconomy.mem_supplySet.1 (hsup 0)).2 y' hy'_mem
    exact hy'_exp.trans_le hy_opt
  exact ⟨x, y, p, hp_simplex, heq, heq.isParetoOptimal laborOutputEconomy_lns,
    heq.isInCore laborOutputEconomy_lns, hp0_pos, hp1_pos, hprof_pos⟩

end LaborOutputWitness

section SharpnessCounterexamples

/-- Two-firm economy violating irreversibility `I.c` (`Y ∩ (-Y) = {0}`): firm `0` sells good `1`
for good `0` (`[-k, k]`), while firm `1` reverses the conversion (`[k, -k]`), allowing arbitrarily
large feasible production plans. -/
def reversibleTwoFirmEconomy : ProductionEconomy (Fin 1) (Fin 2) (Fin 2) where
  consumptionSet _ := {x : Fin 2 → ℝ | ∀ g, 0 ≤ x g}
  utility _ x := x 0 + x 1
  endowment _ := ![1, 1]
  productionSet j := match j with
    | 0 => {y : Fin 2 → ℝ | y 0 + y 1 = 0 ∧ y 0 ≤ 0}
    | 1 => {y : Fin 2 → ℝ | y 0 + y 1 = 0 ∧ 0 ≤ y 0}
  share _ _ := 1
  share_nonneg _ _ := zero_le_one
  share_sum _ := by simp

theorem reversibleTwoFirmEconomy_not_isBounded_attainableProduction :
    ¬ Bornology.IsBounded (reversibleTwoFirmEconomy.attainableProduction 0) := by
  intro hbd
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)] at hbd
  obtain ⟨R, hR⟩ := hbd
  let k : ℝ := max 0 R + 1
  have hk_nn : 0 ≤ k := by positivity
  let x : Fin 1 → Fin 2 → ℝ := fun _ => ![0, 0]
  let y : Fin 2 → Fin 2 → ℝ := fun j => match j with
    | 0 => ![-k, k]
    | 1 => ![k, -k]
  have hfeas : reversibleTwoFirmEconomy.IsFeasibleAllocation x y := by
    refine ⟨fun _ g => by fin_cases g <;> simp [x], fun j => ?_, fun g => ?_⟩
    · fin_cases j
      · exact ⟨by simp [y], by simp only [y, Matrix.cons_val_zero]; linarith⟩
      · exact ⟨by simp [y], by simp only [y, Matrix.cons_val_zero]; linarith⟩
    · have hprod : ProductionEconomy.totalProduction y g = 0 := by
        rw [ProductionEconomy.totalProduction_eq_sum, Fin.sum_univ_two]
        fin_cases g <;> simp [y]
      rw [reversibleTwoFirmEconomy.totalSupply_eq, hprod, add_zero,
        reversibleTwoFirmEconomy.totalEndowment_eq_sum]
      fin_cases g <;> simp [x, reversibleTwoFirmEconomy]
  have hy0_mem : (![-k, k] : Fin 2 → ℝ) ∈ reversibleTwoFirmEconomy.attainableProduction 0 :=
    (reversibleTwoFirmEconomy.mem_attainableProduction).2 ⟨x, y, hfeas, rfl⟩
  have hnorm_le : ‖(![-k, k] : Fin 2 → ℝ)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hy0_mem
  have hk_le : k ≤ ‖(![-k, k] : Fin 2 → ℝ)‖ :=
    (Real.le_norm_self k).trans (norm_le_pi_norm (![-k, k] : Fin 2 → ℝ) 1)
  dsimp [k] at hk_le
  linarith [le_max_right (0 : ℝ) R]

/-- Single-firm economy violating no free production `I.b` (`Y ∩ ℝ_+^G = {0}`): the firm can
costlessly generate nonnegative output of any good, so profit has no maximum at any simplex price
vector and no competitive equilibrium exists. -/
def freeProductionEconomy : ProductionEconomy (Fin 1) (Fin 1) (Fin 2) where
  consumptionSet _ := {x : Fin 2 → ℝ | ∀ g, 0 ≤ x g}
  utility _ x := x 0 + x 1
  endowment _ := ![1, 1]
  productionSet _ := {y : Fin 2 → ℝ | ∀ g, 0 ≤ y g}
  share _ _ := 1
  share_nonneg _ _ := zero_le_one
  share_sum _ := by simp

theorem freeProductionEconomy_no_equilibrium :
    ∀ (x : Fin 1 → Fin 2 → ℝ) (y : Fin 1 → Fin 2 → ℝ) (p : Fin 2 → ℝ),
      p ∈ priceSimplex (Fin 2) → ¬ freeProductionEconomy.IsCompetitiveEquilibrium x y p := by
  intro x y p hp_simplex heq
  have hex_pos : ∃ g₀ : Fin 2, 0 < p g₀ := by
    by_contra! hall
    have h0 : ∑ g : Fin 2, p g = 0 :=
      Finset.sum_eq_zero fun g _ => le_antisymm (hall g) (hp_simplex.1 g)
    linarith [hp_simplex.2]
  obtain ⟨g₀, hpg₀⟩ := hex_pos
  have ⟨_, hsup_set, _, _, _⟩ := heq
  have hsup := freeProductionEconomy.mem_supplySet.1 (hsup_set 0)
  let y' : Fin 2 → ℝ := y 0 + Pi.single g₀ 1
  have hy'_mem : y' ∈ freeProductionEconomy.productionSet 0 := fun g => by
    dsimp [y']
    by_cases hg : g = g₀
    · subst hg
      simp only [Pi.single_eq_same]
      linarith [hsup.1 g]
    · simp only [Pi.single_eq_of_ne hg, add_zero]
      exact hsup.1 g
  have hexp_lt : expenditure p (y 0) < expenditure p y' := by
    have hsingle : expenditure p (Pi.single g₀ 1) = p g₀ := by
      rw [expenditure_eq_sum, Finset.sum_eq_single g₀ (fun g _ hg => by simp [hg]) (by simp)]
      simp
    have hadd : expenditure p y' = expenditure p (y 0) + expenditure p (Pi.single g₀ 1) :=
      expenditure_add p (y 0) (Pi.single g₀ 1)
    linarith
  linarith [hsup.2 y' hy'_mem]

end SharpnessCounterexamples

end CslibFrontierTests.GameTheory.Market.ProductionExistence
