/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Market.CRSProduction
import CslibFrontier.GameTheory.Market.Production
import CslibFrontier.Init
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option linter.privateModule false

/-!
# Tests for Arrow–Debreu production economies and the First Welfare Theorem

* **Robinson Crusoe economy (`robinsonCrusoe`):** one consumer, one firm, two goods (`0` = input
  corn/labor, `1` = produced good) with convex technology `y 1 ^ 2 ≤ -y 0` and utility `b 0 * b 1`,
  checking equilibrium, exact market clearing, Pareto optimality via
  `ProductionEconomy.IsCompetitiveEquilibrium.isParetoOptimal`, and core membership via
  `ProductionEconomy.IsCompetitiveEquilibrium.isInCore`.
* **Sharpness counterexample 1 (`satiatedEcon`):** with a satiated consumer, a competitive
  equilibrium need not be Pareto optimal.
* **Sharpness counterexample 2 (`nonProfitMaxEcon`):** with a locally nonsatiated consumer and a
  firm that fails to maximize profit, consumer demand optimality plus exact clearing fail even weak
  Pareto optimality.
* **Exchange-market bridge witness (`bridgeEx`):** verifies
  `ExchangeMarket.toProductionEconomy_isCompetitiveEquilibrium_iff`,
  `ExchangeMarket.toProductionEconomy_isParetoOptimal_iff`, and
  `ProductionEconomy.IsCompetitiveEquilibrium.isParetoOptimal`.
-/


namespace CslibFrontierTests.GameTheory.Market.Production

open Cslib.GameTheory.Market
open Finset

section RobinsonCrusoe

/-- Robinson Crusoe production economy: one consumer with endowment `![3, 0]` and utility
`b 0 * b 1`, and one firm converting good `0` into good `1` via `y 1 ^ 2 ≤ -y 0`. -/
def robinsonCrusoe : ProductionEconomy Unit Unit (Fin 2) where
  consumptionSet _ := {b | ∀ g, 0 ≤ b g}
  utility _ b := b 0 * b 1
  endowment _ := ![3, 0]
  productionSet _ := {y | y 0 ≤ 0 ∧ (0 ≤ y 1 → y 1 ^ 2 ≤ -y 0)}
  share _ _ := 1
  share_nonneg _ _ := zero_le_one
  share_sum _ := by simp

theorem robinsonCrusoe_lns :
    ∀ i, IsLocallyNonsatiatedOn (robinsonCrusoe.consumptionSet i) (robinsonCrusoe.utility i) := by
  intro _ b hb ε hε
  let b' : Fin 2 → ℝ := ![b 0 + ε / 2, b 1 + ε / 2]
  refine ⟨b', fun g => by fin_cases g <;> dsimp [b'] <;> linarith [hb 0, hb 1], ?_, ?_⟩
  · intro g
    fin_cases g <;>
      · dsimp [b']
        rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
  · dsimp [robinsonCrusoe, b']
    nlinarith [hb 0, hb 1]

theorem robinsonCrusoe_isCompetitiveEquilibrium :
    robinsonCrusoe.IsCompetitiveEquilibrium
      (fun _ => ![2, 1]) (fun _ => ![-1, 1]) ![1, 2] := by
  refine ⟨fun g => by fin_cases g <;> norm_num, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [ProductionEconomy.mem_supplySet]
    refine ⟨⟨by norm_num, fun _ => by norm_num⟩, fun y' hy' => ?_⟩
    simp only [expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    by_cases hy1 : 0 ≤ y' 1
    · have hsq := hy'.2 hy1
      nlinarith [sq_nonneg (y' 1 - 1)]
    · have hy0 : y' 0 ≤ 0 := hy'.1
      linarith
  · intro _
    rw [ProductionEconomy.mem_demandSet, mem_demandSetOn]
    refine ⟨⟨fun g => by fin_cases g <;> norm_num, ?_⟩, ?_⟩
    · simp only [ProductionEconomy.income_eq, robinsonCrusoe, Finset.univ_unique,
        Finset.sum_singleton, expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
      norm_num
    · rintro b ⟨hb_nn, hb_exp⟩
      simp only [ProductionEconomy.income_eq, robinsonCrusoe, Finset.univ_unique,
        Finset.sum_singleton, expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue] at hb_exp ⊢
      nlinarith [sq_nonneg (b 0 - 2 * b 1), hb_nn 0, hb_nn 1]
  · intro g
    fin_cases g
    · simp [ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
        ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum,
        robinsonCrusoe]
      norm_num
    · simp [ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
        ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum,
        robinsonCrusoe]
  · intro g
    fin_cases g
    · simp [ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
        ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum,
        robinsonCrusoe]
      norm_num
    · simp [ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
        ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum,
        robinsonCrusoe]

theorem robinsonCrusoe_isExactFeasible :
    robinsonCrusoe.IsExactFeasibleAllocation (fun _ => ![2, 1]) (fun _ => ![-1, 1]) :=
  robinsonCrusoe_isCompetitiveEquilibrium.isExactFeasibleAllocation_of_price_pos
    fun g => by fin_cases g <;> norm_num

theorem robinsonCrusoe_isParetoOptimal :
    robinsonCrusoe.IsParetoOptimal (fun _ => ![2, 1]) (fun _ => ![-1, 1]) :=
  robinsonCrusoe_isCompetitiveEquilibrium.isParetoOptimal robinsonCrusoe_lns

theorem robinsonCrusoe_isInCore :
    robinsonCrusoe.IsInCore (fun _ => ![2, 1]) (fun _ => ![-1, 1]) :=
  robinsonCrusoe_isCompetitiveEquilibrium.isInCore robinsonCrusoe_lns

end RobinsonCrusoe

section Counterexamples

/-- Two-consumer pure-exchange economy where consumer `0` is completely satiated (`u₀ ≡ 0`). -/
def satiatedEcon : ProductionEconomy (Fin 2) Empty Unit where
  consumptionSet _ := {b | ∀ g, 0 ≤ b g}
  utility i b := if i = 0 then 0 else b ()
  endowment _ _ := 1
  productionSet := Empty.elim
  share _ := Empty.elim
  share_nonneg _ j := j.elim
  share_sum j := j.elim

theorem satiatedEcon_isCompetitiveEquilibrium :
    satiatedEcon.IsCompetitiveEquilibrium (fun _ _ => 1) Empty.elim (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun j => j.elim, ?_, ?_, ?_⟩
  · intro i
    rw [ProductionEconomy.mem_demandSet, mem_demandSetOn]
    fin_cases i
    · refine ⟨⟨fun _ => zero_le_one, ?_⟩, fun b _ => le_rfl⟩
      simp [satiatedEcon, ProductionEconomy.income_eq, expenditure_eq_sum]
    · refine ⟨⟨fun _ => zero_le_one, ?_⟩, fun b hb => ?_⟩
      · simp [satiatedEcon, ProductionEconomy.income_eq, expenditure_eq_sum]
      · simpa [satiatedEcon, ProductionEconomy.income_eq, expenditure_eq_sum] using hb.2
  · intro _
    simp [satiatedEcon, ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
      ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum]
  · intro _
    simp [satiatedEcon, ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
      ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum]

theorem satiatedEcon_not_isParetoOptimal :
    ¬ satiatedEcon.IsParetoOptimal (fun _ _ => 1) Empty.elim := by
  rintro ⟨_, h⟩
  let x' : Fin 2 → Unit → ℝ := fun i _ => if i = 0 then 0 else 2
  refine h ⟨x', Empty.elim, ?_, ?_, 1, ?_⟩
  · refine ⟨fun i _ => by fin_cases i <;> norm_num [satiatedEcon, x'], fun j => j.elim, fun _ => ?_⟩
    simp [satiatedEcon, ProductionEconomy.totalSupply_eq, ProductionEconomy.totalEndowment_eq_sum,
      ProductionEconomy.totalProduction_eq_sum, Fin.sum_univ_two, x']
  · intro i
    fin_cases i <;> norm_num [satiatedEcon, x']
  · norm_num [satiatedEcon, x']

/-- Production economy where consumer utility is locally nonsatiated, exact clearing holds, and
the consumer maximizes utility, yet the firm fails to maximize profit and the allocation is not even
weakly Pareto optimal. -/
def nonProfitMaxEcon : ProductionEconomy Unit Unit (Fin 2) where
  consumptionSet _ := {b | ∀ g, 0 ≤ b g}
  utility _ b := b 0 + 2 * b 1
  endowment _ := ![1, 1]
  productionSet _ := {y | ∃ a ∈ Set.Icc (0 : ℝ) 1, y = ![-a, a]}
  share _ _ := 1
  share_nonneg _ _ := zero_le_one
  share_sum _ := by simp

theorem nonProfitMaxEcon_failure_without_profitMax :
    (∀ i, IsLocallyNonsatiatedOn (nonProfitMaxEcon.consumptionSet i) (nonProfitMaxEcon.utility i)) ∧
    (∀ i, (fun _ => ![1, 1]) i ∈ nonProfitMaxEcon.demandSet ![1, 2] (fun _ => ![0, 0]) i) ∧
    (∀ g, nonProfitMaxEcon.excessDemand (fun _ => ![1, 1]) (fun _ => ![0, 0]) g = 0) ∧
    (![0, 0] ∉ nonProfitMaxEcon.supplySet ![1, 2] ()) ∧
    ¬ nonProfitMaxEcon.IsWeaklyParetoOptimal (fun _ => ![1, 1]) (fun _ => ![0, 0]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ b hb ε hε
    refine ⟨![b 0 + ε / 2, b 1], fun g => by fin_cases g <;> dsimp <;> linarith [hb 0, hb 1],
      fun g => by fin_cases g <;> dsimp <;> simp [abs_of_pos (half_pos hε), hε, half_lt_self hε],
      ?_⟩
    dsimp [nonProfitMaxEcon]
    linarith
  · intro _
    rw [ProductionEconomy.mem_demandSet, mem_demandSetOn]
    refine ⟨⟨fun g => by fin_cases g <;> norm_num, ?_⟩, ?_⟩
    · simp [nonProfitMaxEcon, ProductionEconomy.income_eq, expenditure_eq_sum, Fin.sum_univ_two]
    · rintro b ⟨_, hb_exp⟩
      simp only [nonProfitMaxEcon, ProductionEconomy.income_eq, Finset.univ_unique,
        Finset.sum_singleton, expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue] at hb_exp ⊢
      linarith
  · intro g
    fin_cases g <;>
      simp [nonProfitMaxEcon, ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
        ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum]
  · intro hsup
    rw [ProductionEconomy.mem_supplySet] at hsup
    have hy1 : ![-1, 1] ∈ nonProfitMaxEcon.productionSet () :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hle := hsup.2 ![-1, 1] hy1
    simp only [expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue] at hle
    norm_num at hle
  · rintro ⟨_, hnot⟩
    refine hnot ⟨fun _ => ![0, 2], fun _ => ![-1, 1], ?_, ?_⟩
    · refine ⟨fun _ g => by fin_cases g <;> norm_num, fun _ => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
      intro g
      fin_cases g
      · simp [nonProfitMaxEcon, ProductionEconomy.totalSupply_eq,
          ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum]
      · simp [nonProfitMaxEcon, ProductionEconomy.totalSupply_eq,
          ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum]
        norm_num
    · intro _
      dsimp [nonProfitMaxEcon]
      norm_num

end Counterexamples

section BridgeTest

/-- Symmetric 2-trader, 2-good exchange market testing `ExchangeMarket.toProductionEconomy`. -/
def bridgeEx : ExchangeMarket (Fin 2) (Fin 2) where
  endowment i := if i = 0 then ![2, 0] else ![0, 2]
  utility _ b := b 0 + b 1
  endowment_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num

theorem bridgeEx_equilibrium_and_pareto :
    bridgeEx.toProductionEconomy.IsCompetitiveEquilibrium
      (fun _ => ![1, 1]) Empty.elim (fun _ => 1) ∧
    bridgeEx.IsParetoOptimal (fun _ => ![1, 1]) := by
  have heq : bridgeEx.IsCompetitiveEquilibrium (fun _ => ![1, 1]) (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one, ?_, ?_, ?_⟩
    · intro i
      rw [ExchangeMarket.mem_demandSet, Cslib.GameTheory.Market.mem_demandSet]
      refine ⟨⟨fun g => by fin_cases g <;> norm_num, ?_⟩, fun b hb => ?_⟩
      · fin_cases i <;>
          simp [bridgeEx, ExchangeMarket.income_eq, expenditure_eq_sum, Fin.sum_univ_two] <;>
          norm_num
      · have hexp := hb.2
        fin_cases i <;>
          simp [bridgeEx, ExchangeMarket.income_eq, expenditure_eq_sum,
            Fin.sum_univ_two] at hexp ⊢ <;>
          linarith
    · intro g
      fin_cases g <;>
        simp [bridgeEx, ExchangeMarket.excessDemand_eq, ExchangeMarket.totalSupply_eq_sum,
          Fin.sum_univ_two]
    · intro g
      fin_cases g <;>
        simp [bridgeEx, ExchangeMarket.excessDemand_eq, ExchangeMarket.totalSupply_eq_sum,
          Fin.sum_univ_two]
  have hlns : ∀ i, IsLocallyNonsatiated (bridgeEx.utility i) := by
    intro _ b hb ε hε
    refine ⟨![b 0 + ε / 2, b 1], fun g => by fin_cases g <;> dsimp <;> linarith [hb 0, hb 1],
      fun g => by fin_cases g <;> dsimp <;> simp [abs_of_pos (half_pos hε), hε, half_lt_self hε],
      ?_⟩
    dsimp [bridgeEx]
    linarith
  have heqProd :
      bridgeEx.toProductionEconomy.IsCompetitiveEquilibrium
        (fun _ => ![1, 1]) Empty.elim (fun _ => 1) :=
    (bridgeEx.toProductionEconomy_isCompetitiveEquilibrium_iff _ Empty.elim _).mpr heq
  exact ⟨heqProd,
    (bridgeEx.toProductionEconomy_isParetoOptimal_iff _ Empty.elim).mp
      (heqProd.isParetoOptimal fun i => by
        rw [ExchangeMarket.toProductionEconomy_consumptionSet,
          ExchangeMarket.toProductionEconomy_utility]
        exact hlns i)⟩

end BridgeTest

end CslibFrontierTests.GameTheory.Market.Production

/-!
# Constant-returns-to-scale production economies: checked witnesses and boundary tests

This test module imports only the public surface of `CslibFrontier.GameTheory.Market.CRSProduction`
(no `import all`) and exercises every headline theorem of [CodenottiVaradarajan2007], Section 6.6,
pp. 152–155:

1. **Closed-form unit cost functions (`§6.6.2`, p. 155):** verifies `le_unitCost_linearUtility_iff`
   (including both a satisfied and a violated output-price bound), `unitCost_cobbDouglasUtility`
   (at `a = ![1/2, 1/2]`, `π = ![1, 4]`, giving unit cost `4`), and `unitCost_cesUtility` (at
   `a = ![1, 1]`, `ρ = 1/2`, `π = ![1, 3]`, giving unit cost `3/4`).
2. **System `G` `(6.10)`–`(6.14)`, `ProductionEconomy` bridge, and `M ↔ M'` reduction:**
   constructs a 1-consumer, 1-producer, 2-good CRS economy `linearCRSProdEcon` (`f(z) = 2 z_0`
   producing good `1`, consumer endowment `![2, 0]`, utility `linearUtility ![1, 3]`), certifies a
   System `G` feasible solution, recovers `CRSProductionEconomy.IsEquilibrium` via
   `isEquilibrium_of_isSystemGFeasible`, transfers to `ProductionEconomy.IsCompetitiveEquilibrium`
   via `isEquilibrium_iff_toProductionEconomy`, checks `M → M'` and `M' → M` via
   `isEquilibrium_elimConsumerUtilities_of_isEquilibrium` and
   `isEquilibrium_of_elimConsumerUtilities`, and certifies the `π = exp ∘ ψ` solution via
   `isLogPriceFeasible_iff_isSystemGFeasible_exp`.
3. **Log-price convexity across linear, Cobb–Douglas, and CES (`0 < ρ < 1`) technologies:**
   instantiates `convex_setOf_isLogPriceFeasible` on an economy combining a `ρ = 1/2` CES producer
   and a linear consumer (using `convex_logPriceUnitCost_ces` and `convex_logPriceUnitCost_linear`).
-/


namespace CslibFrontierTests.GameTheory.Market.CRSProduction

open Cslib.GameTheory.Market
open Finset

/-! ### 1. Closed-form unit costs for linear, Cobb–Douglas, and CES (`0 < ρ < 1`) -/

theorem linear_unitCost_boundary :
    (2 : ℝ) ≤ unitCost (linearUtility (![2, 1] : Fin 2 → ℝ)) ![4, 3] ∧
    ¬ ((3 : ℝ) ≤ unitCost (linearUtility (![2, 1] : Fin 2 → ℝ)) ![4, 3]) := by
  have hpos : ∃ g : Fin 2, 0 < (![2, 1] : Fin 2 → ℝ) g := ⟨0, by norm_num⟩
  have hπ : ∀ g : Fin 2, 0 ≤ (![4, 3] : Fin 2 → ℝ) g := fun g => by fin_cases g <;> norm_num
  constructor
  · rw [le_unitCost_linearUtility_iff hpos hπ (by norm_num)]
    intro g; fin_cases g <;> norm_num
  · rw [le_unitCost_linearUtility_iff hpos hπ (by norm_num)]
    intro h
    have h0 := h 0
    norm_num at h0

theorem cobbDouglas_unitCost_witness :
    unitCost (cobbDouglasUtility (![1 / 2, 1 / 2] : Fin 2 → ℝ)) ![1, 4] = 4 := by
  rw [unitCost_cobbDouglasUtility
    (fun g => by fin_cases g <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
    (fun g => by fin_cases g <;> norm_num)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  have h1 : ((1 : ℝ) / (1 / 2)) ^ (1 / 2 : ℝ) * ((4 : ℝ) / (1 / 2)) ^ (1 / 2 : ℝ) =
      ((1 / (1 / 2 : ℝ)) * (4 / (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
    (Real.mul_rpow (by norm_num) (by norm_num)).symm
  rw [h1]
  have h16 : (1 / (1 / 2 : ℝ)) * (4 / (1 / 2 : ℝ)) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h16, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem ces_unitCost_witness :
    unitCost (cesUtility (![1, 1] : Fin 2 → ℝ) (1 / 2)) ![1, 3] = 3 / 4 := by
  rw [unitCost_cesUtility
    (fun g => by fin_cases g <;> norm_num)
    (by norm_num) (by norm_num)
    (fun g => by fin_cases g <;> norm_num)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  have hσ : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [hσ]
  have h1 : (1 : ℝ) ^ (2 : ℝ) * (1 : ℝ) ^ ((1 : ℝ) - 2) +
      (1 : ℝ) ^ (2 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) - 2) = 4 / 3 := by
    have hneg1 : (1 : ℝ) - 2 = -1 := by norm_num
    rw [hneg1, Real.one_rpow, Real.rpow_neg_one, Real.rpow_neg_one]
    norm_num
  rw [h1]
  have hexp : (1 : ℝ) / (1 - 2) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]
  norm_num

/-! ### 2. Concrete CRS production economy: System `G`, `ProductionEconomy`, and `M ↔ M'` -/

/-- One-consumer, one-producer, two-good linear CRS production economy:
consumer holds `![2, 0]` with utility `linearUtility ![1, 3]`; producer converts good `0` to good
`1` via `linearUtility ![2, 0]` (two units of good `1` per unit of good `0`). -/
def linearCRSProdEcon : CRSProductionEconomy Unit Unit (Fin 2) where
  endowment _ := ![2, 0]
  utility _ := linearUtility ![1, 3]
  endowment_nonneg _ g := by fin_cases g <;> norm_num
  outputGood _ := 1
  prodFn _ := linearUtility ![2, 0]

theorem linearCRSProdEcon_systemG_and_equilibria :
    let π' : Fin 2 ⊕ Unit → ℝ := Sum.elim ![2, 1] (fun _ => 1 / 3)
    let x' : Unit → ℝ := fun _ => 12
    let z' : Unit ⊕ Unit → Fin 2 → ℝ := Sum.elim (fun _ => ![2, 0]) (fun _ => ![0, 4])
    let q' : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => 4) (fun _ => 12)
    linearCRSProdEcon.IsSystemGFeasible π' x' z' q' ∧
    linearCRSProdEcon.IsEquilibrium (fun _ => ![0, 4]) (fun _ => ![2, 0]) (fun _ => 4) ![2, 1] ∧
    (linearCRSProdEcon.toProductionEconomy (fun _ _ => 1) (fun _ _ => zero_le_one)
      (fun _ => by simp)).IsCompetitiveEquilibrium
        (fun _ => ![0, 4]) (fun _ => (4 : ℝ) • Pi.single (1 : Fin 2) (1 : ℝ) - ![2, 0]) ![2, 1] ∧
    linearCRSProdEcon.IsLogPriceFeasible
      (Sum.elim ![Real.log 2, 0] (fun _ => -Real.log 3)) x' z' q' := by
  intro π' x' z' q'
  have hprod_hom : ∀ k : Unit, IsHomogeneousDegOne (linearCRSProdEcon.prodFn k) := fun _ =>
    isHomogeneousDegOne_linearUtility _
  have hprod_pos : ∀ k : Unit, ∃ z : Fin 2 → ℝ,
      (∀ g, 0 ≤ z g) ∧ 0 < linearCRSProdEcon.prodFn k z :=
    fun _ => ⟨![1, 0], fun g => by fin_cases g <;> norm_num, by
      simp [linearCRSProdEcon, linearUtility_eq_sum, Fin.sum_univ_two]⟩
  have hutil_hom : ∀ i : Unit, IsHomogeneousDegOne (linearCRSProdEcon.utility i) := fun _ =>
    isHomogeneousDegOne_linearUtility _
  have hutil_pos : ∀ i : Unit, ∃ b : Fin 2 → ℝ,
      (∀ g, 0 ≤ b g) ∧ 0 < linearCRSProdEcon.utility i b :=
    fun _ => ⟨![0, 1], fun g => by fin_cases g <;> norm_num, by
      simp [linearCRSProdEcon, linearUtility_eq_sum, Fin.sum_univ_two]⟩
  have hG : linearCRSProdEcon.IsSystemGFeasible π' x' z' q' := by
    refine ⟨fun g => by fin_cases g <;> norm_num [π'],
      fun _ => by norm_num [π'],
      fun _ => by norm_num [x'],
      fun k g => by cases k <;> fin_cases g <;> norm_num [z'],
      fun k => by cases k <;> norm_num [q'],
      fun _ => by
        simp [linearCRSProdEcon, expenditure_eq_sum, Fin.sum_univ_two, π', x']
        norm_num,
      fun _ => by
        simp [linearCRSProdEcon, linearUtility_eq_sum, Fin.sum_univ_two, q', z']
        norm_num,
      fun _ => by
        simp [linearCRSProdEcon, linearUtility_eq_sum, Fin.sum_univ_two, q', z']
        norm_num,
      fun _ => by
        have hcomp : π' ∘ Sum.inl = (![2, 1] : Fin 2 → ℝ) := funext fun _ => rfl
        rw [hcomp]
        change (1 : ℝ) ≤ unitCost (linearUtility ![2, 0]) ![2, 1]
        rw [le_unitCost_linearUtility_iff ⟨0, by norm_num⟩
          (fun g => by fin_cases g <;> norm_num) (by norm_num)]
        intro g; fin_cases g <;> norm_num,
      fun _ => by
        have hcomp : π' ∘ Sum.inl = (![2, 1] : Fin 2 → ℝ) := funext fun _ => rfl
        rw [hcomp]
        change (1 / 3 : ℝ) ≤ unitCost (linearUtility ![1, 3]) ![2, 1]
        rw [le_unitCost_linearUtility_iff ⟨1, by norm_num⟩
          (fun g => by fin_cases g <;> norm_num) (by norm_num)]
        intro g; fin_cases g <;> norm_num,
      fun g => by
        fin_cases g <;>
          simp [linearCRSProdEcon, CRSProductionEconomy.totalEndowment_eq_sum,
            CRSProductionEconomy.totalOutput_eq_sum, z', q'],
      fun _ => by norm_num [x', q']⟩
  have heq : linearCRSProdEcon.IsEquilibrium (fun _ => ![0, 4]) (fun _ => ![2, 0])
      (fun _ => 4) ![2, 1] :=
    linearCRSProdEcon.isEquilibrium_of_isSystemGFeasible hprod_hom hprod_pos hutil_hom hutil_pos hG
  have hprod_eq :
      (linearCRSProdEcon.toProductionEconomy (fun _ _ => 1) (fun _ _ => zero_le_one)
        (fun _ => by simp)).IsCompetitiveEquilibrium
          (fun _ => ![0, 4]) (fun _ => (4 : ℝ) • Pi.single (1 : Fin 2) (1 : ℝ) - ![2, 0])
          ![2, 1] := by
    refine (linearCRSProdEcon.isEquilibrium_iff_toProductionEconomy (fun _ _ => 1)
      (fun _ _ => zero_le_one) (fun _ => by simp) hprod_hom
      (fun _ b hb => by
        simp [linearCRSProdEcon, linearUtility_eq_sum, Fin.sum_univ_two]; linarith [hb 0])
      (fun _ g => by fin_cases g <;> norm_num) (fun _ => by norm_num)
      (fun _ => by simp [linearCRSProdEcon, linearUtility_eq_sum, Fin.sum_univ_two]; norm_num)).1
      heq
  have hlog : linearCRSProdEcon.IsLogPriceFeasible
      (Sum.elim ![Real.log 2, 0] (fun _ => -Real.log 3)) x' z' q' := by
    rw [linearCRSProdEcon.isLogPriceFeasible_iff_isSystemGFeasible_exp]
    have hexp_eq : (fun j : Fin 2 ⊕ Unit =>
        Real.exp (Sum.elim ![Real.log 2, 0] (fun _ => -Real.log 3) j)) = π' := by
      funext j
      cases j with
      | inl g =>
        fin_cases g
        · simp [π', Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        · simp [π']
      | inr _ =>
        simp [π', Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    rwa [hexp_eq]
  exact ⟨hG, heq, hprod_eq, hlog⟩

/-! ### 3. Mixed CES (`0 < ρ < 1`) + Linear log-price convexity witness -/

/-- Mixed CRS production economy: `ρ = 1/2` CES producer and linear consumer. -/
noncomputable def mixedCESCRSProdEcon : CRSProductionEconomy Unit Unit (Fin 2) where
  endowment _ := ![1, 1]
  utility _ := linearUtility ![1, 1]
  endowment_nonneg _ g := by fin_cases g <;> norm_num
  outputGood _ := 1
  prodFn _ := cesUtility ![1, 1] (1 / 2)

theorem mixedCESCRSProdEcon_convex_logPriceFeasible :
    Convex ℝ {v : (Fin 2 ⊕ Unit → ℝ) × (Unit → ℝ) × (Unit ⊕ Unit → Fin 2 → ℝ) × (Unit ⊕ Unit → ℝ) |
      let (ψ, x, z, q) := v; mixedCESCRSProdEcon.IsLogPriceFeasible ψ x z q} := by
  refine mixedCESCRSProdEcon.convex_setOf_isLogPriceFeasible
    (fun _ => concaveOn_cesUtility (fun g => by fin_cases g <;> norm_num)
      (by norm_num) (by norm_num))
    (fun _ => concaveOn_linearUtility _)
    (fun _ => convex_logPriceUnitCost_ces (fun g => by fin_cases g <;> norm_num)
      (by norm_num) (by norm_num) _)
    (fun _ => convex_logPriceUnitCost_linear (fun g => by fin_cases g <;> norm_num)
      ⟨0, by norm_num⟩ _)

end CslibFrontierTests.GameTheory.Market.CRSProduction
