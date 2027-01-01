/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import CslibFrontier.GameTheory.Market.BalancedFlow
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import Mathlib.Tactic.Positivity

/-!
# Simple uniform-price Fisher markets and iterative tight-set market clearing

This module formalizes the bipartite simple market model, Figure 1.4, Lemma 1.15, and Lemma 1.16 of
[TardosVazirani2007], Section 1.8.1 (pp. 23-25), together with a max-flow oracle program
(`uniformFisherProgram`) as a step towards Theorem 1.17 ([TardosVazirani2007], Section 1.8.1,
pp. 25-26), not its polynomial-time running-time claim. In `Cslib.FreeM`, only max-flow oracle
queries are counted: noncomputable real equality (`probeFeasible`), noncomputable residual-cut
extraction (`maxMinCut`), and host arithmetic (including the `O(log D)` Euclidean rational recovery
`recoverRat`) are not charged. A machine-level Word-RAM or Turing-machine polynomial-time theorem
remains open under #7789.

In a **simple bipartite Fisher market** (`UniformFisherMarket I G`), each buyer `i : I` has a
nonnegative money budget `budget i` (`m_i`) and access to a subset of goods `{g | desires i g}`
(`S_i ⊆ A`), while each divisible good `g : G` has nonnegative supply `supply g` (`a_j`). Buyers are
indifferent among the goods they have access to and seek to maximize the total quantity of desired
goods purchased; equivalently, `UniformFisherMarket.toLinearFisherMarket` embeds the market into
`LinearFisherMarket I G` with `{0, 1}` marginal utilities. At positive prices `p`, buyer `i`'s
optimal bundles are the budget-exhausting allocations supported on the cheapest goods in `S_i`
(`UniformFisherMarket.isEquilibrium_iff_cheapest`), and equilibrium prices are unique
(`UniformFisherMarket.price_eq_of_isEquilibrium`).

## Main definitions

* `Cslib.GameTheory.Market.UniformFisherMarket`: bipartite Fisher market with buyer budgets, good
  supplies, and bipartite desire relation `desires`.
* `Cslib.GameTheory.Market.UniformFisherMarket.IsNonDegenerate`: positive budgets and supplies with
  nonzero degree for every buyer and every good ([TardosVazirani2007], Section 1.8.1, p. 23).
* `Cslib.GameTheory.Market.UniformFisherMarket.toLinearFisherMarket`,
  `Cslib.GameTheory.Market.UniformFisherMarket.IsEquilibrium`: embedding into `LinearFisherMarket`
  and market-clearing equilibrium.
* `Cslib.GameTheory.Market.UniformFisherMarket.supplySum`,
  `Cslib.GameTheory.Market.UniformFisherMarket.budgetSum`,
  `Cslib.GameTheory.Market.UniformFisherMarket.nbr`,
  `Cslib.GameTheory.Market.UniformFisherMarket.IsUniformFeasibleOn`,
  `Cslib.GameTheory.Market.UniformFisherMarket.IsUniformFeasible`,
  `Cslib.GameTheory.Market.UniformFisherMarket.IsTightOn`: Hall-type feasibility and tight sets
  ([TardosVazirani2007], Section 1.8.1, pp. 23–24).
* `Cslib.GameTheory.Market.UniformFisherMarket.flowNetwork`,
  `Cslib.GameTheory.Market.UniformFisherMarket.IsFullSaleAllocOn`: the bipartite money-flow network
  `N(x)` of Figure 1.4 and full-sale allocations at uniform price `x`.
* `Cslib.GameTheory.Market.UniformFisherMarket.minPrice`,
  `Cslib.GameTheory.Market.UniformFisherMarket.maxTightSet`: critical uniform price
  `x* = min_{∅ ≠ S ⊆ A} m(Γ(S)) / a(S)` and unique maximal tight set `S*`.
* `Cslib.GameTheory.Market.recoverRat`, `Cslib.GameTheory.Market.recoverRatSteps`: exact
  `O(log D)` Euclidean / Stern-Brocot recovery of a rational with denominator at most `D` from its
  `1 / D²`-width binary-search bracket and its recursive division step count.
* `Cslib.GameTheory.Market.UniformFisherResult`,
  `Cslib.GameTheory.Market.UniformFisherMarket.findCriticalPriceProgram`,
  `Cslib.GameTheory.Market.UniformFisherMarket.uniformFisherProgram`: iterative binary-search and
  max-flow oracle program in `Cslib.FreeM (LinearFisherMarket.MaxFlowQuery I G)` (after
  [TardosVazirani2007], Section 1.8.1, pp. 25-26).

## Main results

* `Cslib.GameTheory.Market.UniformFisherMarket.isEquilibrium_iff_cheapest`,
  `Cslib.GameTheory.Market.UniformFisherMarket.price_eq_of_isEquilibrium`: cheapest-desired-goods
  characterization and uniqueness of equilibrium prices.
* `Cslib.GameTheory.Market.UniformFisherMarket.isUniformFeasibleOn_iff_source_minCut`,
  `Cslib.GameTheory.Market.UniformFisherMarket.isUniformFeasibleOn_iff_maxFlow_eq`,
  `Cslib.GameTheory.Market.UniformFisherMarket.isUniformFeasibleOn_iff_exists_alloc`,
  `Cslib.GameTheory.Market.UniformFisherMarket.isUniformFeasible_iff_exists_alloc`: **Lemma 1.15**
  ([TardosVazirani2007], Section 1.8.1, p. 24): a uniform price `x ≥ 0` is feasible iff `{.source}`
  is a min-cut in `N(x)`, iff max-flow saturates `x · a(A)`, iff all goods can be sold to
  interested buyers within budget.
* `Cslib.GameTheory.Market.UniformFisherMarket.maxTightSet_spec`,
  `Cslib.GameTheory.Market.UniformFisherMarket.cutGoods_maxMinCut_eq_maxTightSet`: uniqueness of
  the maximal tight set `S*` and its residual-graph recovery `S* = A \ W` ([TardosVazirani2007],
  Section 1.8.1, p. 25).
* `Cslib.GameTheory.Market.UniformFisherMarket.isUniformFeasibleOn_sdiff_maxTightSet`,
  `Cslib.GameTheory.Market.UniformFisherMarket.nonzero_degree_sdiff_maxTightSet`,
  `Cslib.GameTheory.Market.UniformFisherMarket.minPrice_lt_minPrice_sdiff`: **Lemma 1.16**
  ([TardosVazirani2007], Section 1.8.1, p. 25): feasibility of `x*` and nonzero vertex degrees on
  the induced subgraph `(A \ S*, B \ Γ(S*))`, plus strict price increase across iterations.
* `Cslib.GameTheory.Market.recoverRat_spec`,
  `Cslib.GameTheory.Market.recoverRat_eq_zero_of_forall_not_mem`,
  `Cslib.GameTheory.Market.recoverRatSteps_le`: exactness, empty-bracket default, and
  `≤ 5 * Nat.log 2 D + 6` recursive Euclidean step bound for `recoverRat`.
* `Cslib.GameTheory.Market.UniformFisherMarket.uniformFisherProgram_spec`: a step towards
  Theorem 1.17 ([TardosVazirani2007], Section 1.8.1, pp. 25-26), not its polynomial-time claim:
  for every non-degenerate simple bipartite Fisher market with integer budgets and supplies,
  `uniformFisherProgram` computes an exact rational equilibrium with denominators at most
  `∑ g, a g` in at most `|G|` iterations and at most
  `|G| * (Nat.log 2 ((∑ g, a g)² * (∑ i, m i) + 1) + 2)` max-flow oracle queries in `Cslib.FreeM`
  (only oracle queries are counted; noncomputable `probeFeasible`/`maxMinCut` and host arithmetic
  including `recoverRat` are uncharged, and the polynomial-time claim remains open under #7789).

## References

* [É. Tardos and V. V. Vazirani, *Basic Solution Concepts and Computational
  Issues*][TardosVazirani2007]
* [V. V. Vazirani, *Combinatorial Algorithms for Market Equilibria*][Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market

open Cslib (FreeM)
open Cslib.Algorithms.Lean (lowerBound lowerBound_spec)
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Query (lowerBoundBy eval_lowerBoundBy countQueries_lowerBoundBy_le)
open Cslib.WeightedCut

/-- A **simple bipartite Fisher market** ([TardosVazirani2007], Section 1.8.1, p. 23): buyers
`i : I` have money budgets `budget i`, divisible goods `g : G` have supplies `supply g`, and each
buyer `i` is interested equally in all goods `g` satisfying `desires i g`. -/
structure UniformFisherMarket (I G : Type*) where
  /-- Money budget `m_i` possessed by buyer `i`. -/
  budget : I → ℝ
  /-- Supply `a_j` of divisible good `j`. -/
  supply : G → ℝ
  /-- Bipartite desire relation: `desires i g` iff good `g ∈ S_i` is accessible to buyer `i`. -/
  desires : I → G → Prop
  /-- Buyer budgets are nonnegative. -/
  budget_nonneg : ∀ i : I, 0 ≤ budget i
  /-- Good supplies are nonnegative. -/
  supply_nonneg : ∀ g : G, 0 ≤ supply g

namespace UniformFisherMarket

/-! ### Basic structure, linear-Fisher embedding, and equilibrium characterization -/

section Basic

variable {I G : Type*}

/-- Non-degeneracy conditions of [TardosVazirani2007], Section 1.8.1, p. 23: strictly positive
budgets and supplies, every buyer desires at least one good, and every good has at least one
interested buyer. -/
structure IsNonDegenerate (M : UniformFisherMarket I G) : Prop where
  /-- Every buyer has a strictly positive budget (`m_i ≠ 0`). -/
  budget_pos : ∀ i : I, 0 < M.budget i
  /-- Every good has strictly positive supply (`a_j ≠ 0`). -/
  supply_pos : ∀ g : G, 0 < M.supply g
  /-- Every buyer has access to at least one good (`S_i ≠ ∅`). -/
  buyer_has_good : ∀ i : I, ∃ g : G, M.desires i g
  /-- Every good is desired by at least one buyer. -/
  good_has_buyer : ∀ g : G, ∃ i : I, M.desires i g

/-- Embed a `UniformFisherMarket` into `LinearFisherMarket` with `{0, 1}` marginal utilities
`u i g = 1` if `desires i g` and `0` otherwise. -/
noncomputable def toLinearFisherMarket (M : UniformFisherMarket I G) :
    LinearFisherMarket I G where
  budget := M.budget
  supply := M.supply
  utility i g := open scoped Classical in if M.desires i g then 1 else 0
  budget_nonneg := M.budget_nonneg
  supply_nonneg := M.supply_nonneg
  utility_nonneg i g := by classical split_ifs <;> norm_num

@[simp]
theorem toLinearFisherMarket_budget (M : UniformFisherMarket I G) :
    M.toLinearFisherMarket.budget = M.budget := by rfl

@[simp]
theorem toLinearFisherMarket_supply (M : UniformFisherMarket I G) :
    M.toLinearFisherMarket.supply = M.supply := by rfl

theorem toLinearFisherMarket_utility_pos_iff (M : UniformFisherMarket I G) (i : I) (g : G) :
    0 < M.toLinearFisherMarket.utility i g ↔ M.desires i g := by
  classical
  simp only [toLinearFisherMarket]
  split_ifs with h <;> simp [h]

theorem toLinearFisherMarket_isNonDegenerate_iff (M : UniformFisherMarket I G) :
    M.toLinearFisherMarket.IsNonDegenerate ↔ M.IsNonDegenerate := by
  constructor
  · rintro ⟨hb, hs, hbg, hgb⟩
    exact ⟨hb, hs,
      fun i => let ⟨g, hg⟩ := hbg i; ⟨g, (M.toLinearFisherMarket_utility_pos_iff i g).1 hg⟩,
      fun g => let ⟨i, hi⟩ := hgb g; ⟨i, (M.toLinearFisherMarket_utility_pos_iff i g).1 hi⟩⟩
  · rintro ⟨hb, hs, hbg, hgb⟩
    exact ⟨hb, hs,
      fun i => let ⟨g, hg⟩ := hbg i; ⟨g, (M.toLinearFisherMarket_utility_pos_iff i g).2 hg⟩,
      fun g => let ⟨i, hi⟩ := hgb g; ⟨i, (M.toLinearFisherMarket_utility_pos_iff i g).2 hi⟩⟩

/-- Market-clearing equilibrium `(x, p)` of `M`, inherited from `M.toLinearFisherMarket`. -/
@[expose] def IsEquilibrium [Fintype I] [Fintype G] (M : UniformFisherMarket I G)
    (x : I → G → ℝ) (p : G → ℝ) : Prop :=
  M.toLinearFisherMarket.IsEquilibrium x p

/-- **Cheapest-desired-goods characterization of equilibrium** ([TardosVazirani2007],
Section 1.8.1, p. 23): when every buyer desires some good and every good has an interested buyer,
`(x, p)` is a market equilibrium iff prices are strictly positive, bundles are nonnegative, every
good clears (`∑ i, x i g = supply g`), every buyer exhausts her budget (`∑ g, p g * x i g =
budget i`), and every buyer only purchases cheapest goods among those she desires. -/
theorem isEquilibrium_iff_cheapest [Fintype I] [Fintype G] {M : UniformFisherMarket I G}
    {x : I → G → ℝ} {p : G → ℝ}
    (hbuyer : ∀ i : I, ∃ g : G, M.desires i g) (hgood : ∀ g : G, ∃ i : I, M.desires i g) :
    M.IsEquilibrium x p ↔
      (∀ g : G, 0 < p g) ∧
      (∀ (i : I) (g : G), 0 ≤ x i g) ∧
      (∀ g : G, ∑ i : I, x i g = M.supply g) ∧
      (∀ i : I, ∑ g : G, p g * x i g = M.budget i) ∧
      ∀ (i : I) (g : G), 0 < x i g → M.desires i g ∧ ∀ g' : G, M.desires i g' → p g ≤ p g' := by
  classical
  have hbuyer' : ∀ i : I, ∃ g : G, 0 < M.toLinearFisherMarket.utility i g := fun i =>
    let ⟨g, hg⟩ := hbuyer i; ⟨g, (M.toLinearFisherMarket_utility_pos_iff i g).2 hg⟩
  have hgood' : ∀ g : G, ∃ i : I, 0 < M.toLinearFisherMarket.utility i g := fun g =>
    let ⟨i, hi⟩ := hgood g; ⟨i, (M.toLinearFisherMarket_utility_pos_iff i g).2 hi⟩
  rw [IsEquilibrium, LinearFisherMarket.isEquilibrium_iff_bangPerBuck hbuyer' hgood']
  simp only [toLinearFisherMarket_supply, toLinearFisherMarket_budget, expenditure_eq_sum]
  refine and_congr_right fun hp => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall₃_congr fun i g _ => ?_
  constructor
  · intro hmax
    have hdes : M.desires i g := by
      obtain ⟨g₀, hg₀⟩ := hbuyer i
      have hle := hmax g₀
      simp only [LinearFisherMarket.bangPerBuck_eq, toLinearFisherMarket, hg₀, ↓reduceIte] at hle
      by_contra hnot
      simp only [hnot, ↓reduceIte, zero_div] at hle
      exact (div_pos one_pos (hp g₀)).not_ge hle
    refine ⟨hdes, fun g' hg' => ?_⟩
    have hle := hmax g'
    simp only [LinearFisherMarket.bangPerBuck_eq, toLinearFisherMarket, hdes, hg',
      ↓reduceIte] at hle
    exact (one_div_le_one_div (hp g') (hp g)).1 hle
  · rintro ⟨hdes, hcheap⟩ g'
    simp only [LinearFisherMarket.bangPerBuck_eq, toLinearFisherMarket, hdes, ↓reduceIte]
    split_ifs with hg'
    · exact (one_div_le_one_div (hp g') (hp g)).2 (hcheap g' hg')
    · rw [zero_div]
      exact (div_pos one_pos (hp g)).le

/-- **Uniqueness of equilibrium prices** ([TardosVazirani2007], Section 1.8.1, p. 23;
[Vazirani2007], Theorem 5.1): in a non-degenerate simple bipartite Fisher market, all market
equilibria have the same price vector. -/
theorem price_eq_of_isEquilibrium [Fintype I] [Fintype G] {M : UniformFisherMarket I G}
    (hnd : M.IsNonDegenerate) {x₁ x₂ : I → G → ℝ} {p₁ p₂ : G → ℝ}
    (h₁ : M.IsEquilibrium x₁ p₁) (h₂ : M.IsEquilibrium x₂ p₂) : p₁ = p₂ :=
  LinearFisherMarket.price_eq_of_isEquilibrium
    (M.toLinearFisherMarket_isNonDegenerate_iff.2 hnd) h₁ h₂

end Basic

/-! ### Bipartite neighborhoods, uniform feasibility, and Lemma 1.15 -/

section FeasibilityAndLemma115

variable {I G : Type*}

/-- Total supply `a(S) = ∑ g ∈ S, supply g` of goods in `S` ([TardosVazirani2007], Section 1.8.1,
p. 23). -/
@[expose] def supplySum (M : UniformFisherMarket I G) (S : Finset G) : ℝ :=
  ∑ g ∈ S, M.supply g

/-- Total money `m(T) = ∑ i ∈ T, budget i` of buyers in `T` ([TardosVazirani2007], Section 1.8.1,
p. 23). -/
@[expose] def budgetSum (M : UniformFisherMarket I G) (T : Finset I) : ℝ :=
  ∑ i ∈ T, M.budget i

/-- Restricted bipartite neighborhood `Γ_B(S) = {i ∈ B | ∃ g ∈ S, desires i g}`
([TardosVazirani2007], Section 1.8.1, pp. 23–25). -/
noncomputable def nbr (M : UniformFisherMarket I G) (B : Finset I) (S : Finset G) : Finset I :=
  LinearFisherMarket.bipNbr B (fun g i => M.desires i g) S

/-- Full-market neighborhood `Γ(S) = {i | ∃ g ∈ S, desires i g}` ([TardosVazirani2007],
Section 1.8.1, p. 23). -/
noncomputable def neighborhood [Fintype I] (M : UniformFisherMarket I G) (S : Finset G) :
    Finset I :=
  M.nbr Finset.univ S

theorem mem_nbr {M : UniformFisherMarket I G} {B : Finset I} {S : Finset G} {i : I} :
    i ∈ M.nbr B S ↔ i ∈ B ∧ ∃ g ∈ S, M.desires i g :=
  LinearFisherMarket.mem_bipNbr

theorem nbr_subset {M : UniformFisherMarket I G} (B : Finset I) (S : Finset G) :
    M.nbr B S ⊆ B := fun _ hi => (mem_nbr.1 hi).1

theorem nbr_empty (M : UniformFisherMarket I G) (B : Finset I) : M.nbr B ∅ = ∅ :=
  LinearFisherMarket.bipNbr_empty B _

/-- Feasibility of a uniform price `x` on active goods `A` and active buyers `B`:
`∀ S ⊆ A, x * a(S) ≤ m(Γ_B(S))` ([TardosVazirani2007], Section 1.8.1, p. 24). -/
@[expose] def IsUniformFeasibleOn (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (x : ℝ) : Prop :=
  ∀ S ⊆ A, x * M.supplySum S ≤ M.budgetSum (M.nbr B S)

/-- Feasibility of a uniform price `x` on the full market ([TardosVazirani2007], Section 1.8.1,
p. 24). -/
@[expose] def IsUniformFeasible [Fintype I] [Fintype G] (M : UniformFisherMarket I G)
    (x : ℝ) : Prop :=
  M.IsUniformFeasibleOn Finset.univ Finset.univ x

/-- Tightness of a subset `S ⊆ A` at uniform price `x` on `(A, B)`:
`x * a(S) = m(Γ_B(S))` ([TardosVazirani2007], Section 1.8.1, p. 24). -/
@[expose] def IsTightOn (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (x : ℝ) (S : Finset G) : Prop :=
  S ⊆ A ∧ x * M.supplySum S = M.budgetSum (M.nbr B S)

/-- The bipartite money-flow network `N(x)` on active goods `A` and buyers `B`
([TardosVazirani2007], Section 1.8.1, Figure 1.4, p. 24): source-to-good capacity `x * supply g`,
buyer-to-sink capacity `budget i`, and non-binding bipartite arc capacity on desired pairs. -/
noncomputable def flowNetwork (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (x : ℝ) :
    LinearFisherMarket.FlowVertex I G → LinearFisherMarket.FlowVertex I G → ℝ :=
  LinearFisherMarket.bipCap A B (fun g => x * M.supply g) M.budget (fun g i => M.desires i g)

theorem flowNetwork_nonneg {M : UniformFisherMarket I G} {A : Finset G} {B : Finset I} {x : ℝ}
    (hx : 0 ≤ x) (u v : LinearFisherMarket.FlowVertex I G) :
    0 ≤ M.flowNetwork A B x u v :=
  LinearFisherMarket.bipCap_nonneg (fun g _ => mul_nonneg hx (M.supply_nonneg g))
    (fun i _ => M.budget_nonneg i) u v

/-- A full-sale allocation at uniform price `x` on active goods `A` and buyers `B`: nonnegative,
supported on desired pairs in `B × A`, completely selling every good in `A`, and respecting every
buyer's budget at uniform price `x` ([TardosVazirani2007], Lemma 1.15, p. 24). -/
@[expose] def IsFullSaleAllocOn (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (x : ℝ) (alloc : I → G → ℝ) : Prop :=
  (∀ i g, 0 ≤ alloc i g) ∧
  (∀ i g, 0 < alloc i g → i ∈ B ∧ g ∈ A ∧ M.desires i g) ∧
  (∀ g ∈ A, ∑ i ∈ B, alloc i g = M.supply g) ∧
  (∀ i ∈ B, ∑ g ∈ A, x * alloc i g ≤ M.budget i)

variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

theorem cutWeight_flowNetwork_source (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (x : ℝ) :
    cutWeight (M.flowNetwork A B x) ({.source} : Finset (LinearFisherMarket.FlowVertex I G)) =
      x * M.supplySum A := by
  rw [flowNetwork, LinearFisherMarket.cutWeight_bipCap_source, supplySum, Finset.mul_sum]

/-- **Lemma 1.15 (min-cut form)** ([TardosVazirani2007], Section 1.8.1, p. 24): for `x ≥ 0`,
uniform price `x` is feasible on `(A, B)` iff `{.source}` is a minimum `s`–`t` cut in `N(x)`. -/
theorem isUniformFeasibleOn_iff_source_minCut {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} {x : ℝ} (hx : 0 ≤ x) :
    M.IsUniformFeasibleOn A B x ↔
      ↑(cutWeight (M.flowNetwork A B x) ({.source} : Finset (LinearFisherMarket.FlowVertex I G))) =
        minRealCutBetween (M.flowNetwork A B x) .source .sink := by
  rw [flowNetwork, LinearFisherMarket.source_minCut_bipCap_iff
    (fun g _ => mul_nonneg hx (M.supply_nonneg g)) (fun i _ => M.budget_nonneg i)]
  simp only [IsUniformFeasibleOn, supplySum, budgetSum, nbr, Finset.mul_sum]

omit [DecidableEq I] [DecidableEq G] in
/-- **Lemma 1.15 (max-flow saturation form)** ([TardosVazirani2007], Section 1.8.1, p. 24): for
`x ≥ 0` and any maximum `s`–`t` flow `F` in `N(x)`, uniform price `x` is feasible on `(A, B)` iff
`F` has value `x * a(A)`. -/
theorem isUniformFeasibleOn_iff_maxFlow_eq {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} {x : ℝ} (hx : 0 ≤ x)
    {F : LinearFisherMarket.FlowVertex I G × LinearFisherMarket.FlowVertex I G → ℝ}
    (hFmax : IsMaxRealFlow (M.flowNetwork A B x) .source .sink (realNetOut F .source)) :
    M.IsUniformFeasibleOn A B x ↔ realNetOut F .source = x * M.supplySum A := by
  classical
  have hval : ↑(realNetOut F .source) = minRealCutBetween (M.flowNetwork A B x) .source .sink :=
    (isMaxRealFlow_minRealCutBetween (M.flowNetwork_nonneg hx) (by simp)).mp hFmax
  rw [isUniformFeasibleOn_iff_source_minCut hx, cutWeight_flowNetwork_source, ← hval,
    WithTop.coe_eq_coe, eq_comm]

omit [DecidableEq I] [DecidableEq G] in
/-- At any feasible uniform price `x ≥ 0`, every maximum `s`–`t` flow in `N(x)` saturates all
source-to-good arcs in `A`. -/
private theorem maxFlow_sat_goods {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} {x : ℝ} (hx : 0 ≤ x) (hfeas : M.IsUniformFeasibleOn A B x)
    {F : LinearFisherMarket.FlowVertex I G × LinearFisherMarket.FlowVertex I G → ℝ}
    (hF : IsFeasibleRealFlow (M.flowNetwork A B x) .source .sink F)
    (hFmax : IsMaxRealFlow (M.flowNetwork A B x) .source .sink (realNetOut F .source)) :
    ∀ g ∈ A, ∑ i ∈ B, LinearFisherMarket.ofRealFlow F g i = x * M.supply g := by
  have hval := (isUniformFeasibleOn_iff_maxFlow_eq hx hFmax).1 hfeas
  obtain ⟨hf_bip, -, -, hFval⟩ := LinearFisherMarket.isBipFlow_ofRealFlow hF
  intro g hg
  have hdiff : ∑ g' ∈ A, (x * M.supply g' - ∑ i ∈ B, LinearFisherMarket.ofRealFlow F g' i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change x * M.supplySum A - ∑ g' ∈ A, ∑ i ∈ B, LinearFisherMarket.ofRealFlow F g' i = 0
    linarith
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun g' hg' =>
    sub_nonneg.2 (hf_bip.2.2.1 g' hg')).1 hdiff g hg
  linarith

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
/-- **Lemma 1.15 (allocation form on `(A, B)`)** ([TardosVazirani2007], Section 1.8.1, p. 24):
assuming every good in `A` has an interested buyer in `B`, a uniform price `x ≥ 0` is feasible iff
all goods in `A` can be completely sold to interested buyers in `B` within their budgets. -/
theorem isUniformFeasibleOn_iff_exists_alloc [Finite I] [Finite G] {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} {x : ℝ} (hx : 0 ≤ x)
    (hgood : ∀ g ∈ A, ∃ i ∈ B, M.desires i g) :
    M.IsUniformFeasibleOn A B x ↔ ∃ alloc : I → G → ℝ, M.IsFullSaleAllocOn A B x alloc := by
  cases nonempty_fintype I
  cases nonempty_fintype G
  classical
  constructor
  · intro hfeas
    rcases hx.eq_or_lt with rfl | hx_pos
    · choose witness hwB hwD using hgood
      refine ⟨fun i g => if h : g ∈ A then if i = witness g h then M.supply g else 0 else 0,
        fun i g => ?_, fun i g hpos => ?_, fun g hg => ?_, fun i _ => ?_⟩
      · dsimp only
        split_ifs
        · exact M.supply_nonneg g
        · exact le_rfl
        · exact le_rfl
      · dsimp only at hpos
        split_ifs at hpos with hg hi
        · subst hi; exact ⟨hwB g hg, hg, hwD g hg⟩
        · exact (lt_irrefl (0 : ℝ) hpos).elim
        · exact (lt_irrefl (0 : ℝ) hpos).elim
      · simp only [hg, ↓reduceDIte, Finset.sum_ite_eq', hwB g hg, ↓reduceIte]
      · simp only [zero_mul, Finset.sum_const_zero, M.budget_nonneg i]
    · obtain ⟨F, hF, hFmax⟩ := exists_isMaxRealFlow (M.flowNetwork_nonneg hx_pos.le) .source .sink
      obtain ⟨hf_bip, -, -, -⟩ := LinearFisherMarket.isBipFlow_ofRealFlow hF
      have hsatG := maxFlow_sat_goods hx_pos.le hfeas hF hFmax
      set f := LinearFisherMarket.ofRealFlow F
      refine ⟨fun i g => f g i / x, fun i g => div_nonneg (hf_bip.1 g i) hx_pos.le,
        fun i g hpos => ?_, fun g hg => ?_, fun i hi => ?_⟩
      · have hfg : 0 < f g i := (div_pos_iff_of_pos_right hx_pos).1 hpos
        obtain ⟨hgA, hiB, hdes⟩ := hf_bip.2.1 g i hfg
        exact ⟨hiB, hgA, hdes⟩
      · rw [← Finset.sum_div, hsatG g hg, mul_div_cancel_left₀ _ hx_pos.ne']
      · calc
          ∑ g ∈ A, x * (f g i / x) = ∑ g ∈ A, f g i :=
            Finset.sum_congr rfl fun g _ => mul_div_cancel₀ _ hx_pos.ne'
          _ ≤ M.budget i := hf_bip.2.2.2 i hi
  · rintro ⟨alloc, hnn, hsupp, hclear, hbud⟩ S hSA
    have hzero : ∀ i ∈ B, ∀ g ∈ S, i ∉ M.nbr B S → alloc i g = 0 := by
      intro i hiB g hgS hnot
      refine le_antisymm (not_lt.1 fun hpos => hnot ?_) (hnn i g)
      exact mem_nbr.2 ⟨hiB, g, hgS, (hsupp i g hpos).2.2⟩
    calc
      x * M.supplySum S = ∑ g ∈ S, ∑ i ∈ B, x * alloc i g := by
        rw [supplySum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [← Finset.mul_sum, hclear g (hSA hg)]
      _ = ∑ i ∈ B, ∑ g ∈ S, x * alloc i g := Finset.sum_comm
      _ = ∑ i ∈ M.nbr B S, ∑ g ∈ S, x * alloc i g := by
        symm
        refine Finset.sum_subset (M.nbr_subset B S) fun i hiB hnot => ?_
        exact Finset.sum_eq_zero fun g hgS => by rw [hzero i hiB g hgS hnot, mul_zero]
      _ ≤ ∑ i ∈ M.nbr B S, ∑ g ∈ A, x * alloc i g :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hSA
          fun g _ _ => mul_nonneg hx (hnn i g)
      _ ≤ M.budgetSum (M.nbr B S) :=
        Finset.sum_le_sum fun i hi => hbud i (M.nbr_subset B S hi)

omit [DecidableEq I] [DecidableEq G] in
/-- **Lemma 1.15 (full-market statement)** ([TardosVazirani2007], Section 1.8.1, p. 24). -/
theorem isUniformFeasible_iff_exists_alloc {M : UniformFisherMarket I G} {x : ℝ} (hx : 0 ≤ x)
    (hgood : ∀ g : G, ∃ i : I, M.desires i g) :
    M.IsUniformFeasible x ↔
      ∃ alloc : I → G → ℝ, M.IsFullSaleAllocOn Finset.univ Finset.univ x alloc :=
  isUniformFeasibleOn_iff_exists_alloc hx fun g _ =>
    let ⟨i, hi⟩ := hgood g; ⟨i, Finset.mem_univ i, hi⟩

end FeasibilityAndLemma115

/-! ### Critical price `x*`, maximal tight set `S*`, residual cut, and Lemma 1.16 -/

section TightSetsAndLemma116

variable {I G : Type*}

/-- Critical uniform price `x* = min_{∅ ≠ S ⊆ A} m(Γ_B(S)) / a(S)`: the largest feasible uniform
price on `(A, B)` ([TardosVazirani2007], Section 1.8.1, pp. 24–25). -/
noncomputable def minPrice (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (hA : A.Nonempty) : ℝ :=
  (A.powerset.filter Finset.Nonempty).inf'
    (⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hA⟩⟩ :
      (A.powerset.filter Finset.Nonempty).Nonempty)
    fun S => M.budgetSum (M.nbr B S) / M.supplySum S

/-- Union of all tight sets `S ⊆ A` at the critical price `x* = M.minPrice A B hA`; this is the
unique maximal tight set `S*` ([TardosVazirani2007], Section 1.8.1, p. 25). -/
noncomputable def maxTightSet [DecidableEq G] (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (hA : A.Nonempty) : Finset G :=
  open scoped Classical in
  (A.powerset.filter fun S => M.IsTightOn A B (M.minPrice A B hA) S).biUnion id

private theorem supplySum_pos {M : UniformFisherMarket I G} {A S : Finset G}
    (hsup : ∀ g ∈ A, 0 < M.supply g) (hSA : S ⊆ A) (hS : S.Nonempty) :
    0 < M.supplySum S := by
  obtain ⟨g₀, hg₀⟩ := hS
  exact (hsup g₀ (hSA hg₀)).trans_le
    (Finset.single_le_sum (fun g hg => (hsup g (hSA hg)).le) hg₀)

theorem minPrice_le {M : UniformFisherMarket I G} {A : Finset G} {B : Finset I}
    (hA : A.Nonempty) {S : Finset G} (hSA : S ⊆ A) (hS : S.Nonempty) :
    M.minPrice A B hA ≤ M.budgetSum (M.nbr B S) / M.supplySum S :=
  Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSA, hS⟩)

theorem minPrice_nonneg {M : UniformFisherMarket I G} {A : Finset G} {B : Finset I}
    (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g) :
    0 ≤ M.minPrice A B hA := by
  refine Finset.le_inf' _ _ fun S hS => ?_
  obtain ⟨hSA, hSne⟩ := Finset.mem_filter.1 hS
  exact div_nonneg (Finset.sum_nonneg fun i _ => M.budget_nonneg i)
    (supplySum_pos hsup (Finset.mem_powerset.1 hSA) hSne).le

theorem minPrice_pos {M : UniformFisherMarket I G} {A : Finset G} {B : Finset I}
    (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g) (hbud : ∀ i ∈ B, 0 < M.budget i)
    (hgood : ∀ g ∈ A, ∃ i ∈ B, M.desires i g) :
    0 < M.minPrice A B hA := by
  refine (Finset.lt_inf'_iff _).2 fun S hS => ?_
  obtain ⟨hSA, hSne⟩ := Finset.mem_filter.1 hS
  have hSA' : S ⊆ A := Finset.mem_powerset.1 hSA
  obtain ⟨g₀, hg₀⟩ := hSne
  obtain ⟨i₀, hi₀B, hi₀D⟩ := hgood g₀ (hSA' hg₀)
  have hi₀_mem : i₀ ∈ M.nbr B S := mem_nbr.2 ⟨hi₀B, g₀, hg₀, hi₀D⟩
  have hbud_pos : 0 < M.budgetSum (M.nbr B S) :=
    (hbud i₀ hi₀B).trans_le
      (Finset.single_le_sum (fun i _ => M.budget_nonneg i) hi₀_mem)
  exact div_pos hbud_pos (supplySum_pos hsup hSA' ⟨g₀, hg₀⟩)

/-- Uniform price `x` is feasible on `(A, B)` if and only if `x ≤ M.minPrice A B hA`
([TardosVazirani2007], Section 1.8.1, pp. 24–25). -/
theorem isUniformFeasibleOn_iff_le_minPrice {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g) (x : ℝ) :
    M.IsUniformFeasibleOn A B x ↔ x ≤ M.minPrice A B hA := by
  constructor
  · intro hfeas
    refine Finset.le_inf' _ _ fun S hS => ?_
    obtain ⟨hSA, hSne⟩ := Finset.mem_filter.1 hS
    have hSA' : S ⊆ A := Finset.mem_powerset.1 hSA
    exact (le_div_iff₀ (supplySum_pos hsup hSA' hSne)).2 (hfeas S hSA')
  · intro hx S hSA
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp [supplySum, budgetSum, nbr_empty]
    · have hle : M.minPrice A B hA ≤ M.budgetSum (M.nbr B S) / M.supplySum S :=
        Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSA, hSne⟩)
      exact (le_div_iff₀ (supplySum_pos hsup hSA hSne)).1 (hx.trans hle)

private theorem budgetSum_nbr_union_add_inter_le [DecidableEq G]
    (M : UniformFisherMarket I G) (B : Finset I) (S₁ S₂ : Finset G) :
    M.budgetSum (M.nbr B (S₁ ∪ S₂)) + M.budgetSum (M.nbr B (S₁ ∩ S₂)) ≤
      M.budgetSum (M.nbr B S₁) + M.budgetSum (M.nbr B S₂) := by
  classical
  have hunion : M.nbr B (S₁ ∪ S₂) = M.nbr B S₁ ∪ M.nbr B S₂ :=
    LinearFisherMarket.bipNbr_union B _ S₁ S₂
  have hinter : M.budgetSum (M.nbr B (S₁ ∩ S₂)) ≤ M.budgetSum (M.nbr B S₁ ∩ M.nbr B S₂) :=
    Finset.sum_le_sum_of_subset_of_nonneg (LinearFisherMarket.bipNbr_inter_subset B _ S₁ S₂)
      fun i _ _ => M.budget_nonneg i
  have hmod : M.budgetSum (M.nbr B S₁ ∪ M.nbr B S₂) + M.budgetSum (M.nbr B S₁ ∩ M.nbr B S₂) =
      M.budgetSum (M.nbr B S₁) + M.budgetSum (M.nbr B S₂) :=
    Finset.sum_union_inter
  rw [hunion]
  linarith

/-- **Unique maximal tight set specification** ([TardosVazirani2007], Section 1.8.1, p. 25):
`S* = M.maxTightSet A B hA` is nonempty, contained in `A`, tight at `x* = M.minPrice A B hA`, and
contains every tight subset of `A` at `x*`. -/
theorem maxTightSet_spec [DecidableEq G] {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g) :
    let xStar := M.minPrice A B hA
    let SStar := M.maxTightSet A B hA
    SStar ⊆ A ∧ SStar.Nonempty ∧ M.IsTightOn A B xStar SStar ∧
      ∀ S : Finset G, M.IsTightOn A B xStar S → S ⊆ SStar := by
  classical
  intro xStar SStar
  have hfeas : M.IsUniformFeasibleOn A B xStar :=
    (isUniformFeasibleOn_iff_le_minPrice hA hsup xStar).2 le_rfl
  have hsubA : SStar ⊆ A := by
    intro g hg
    obtain ⟨S, hS, hgS⟩ := Finset.mem_biUnion.1 hg
    exact Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1 hgS
  have hmax_sub : ∀ S : Finset G, M.IsTightOn A B xStar S → S ⊆ SStar := fun S hS g hg =>
    Finset.mem_biUnion.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hS.1, hS⟩, hg⟩
  have hne : SStar.Nonempty := by
    obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := Finset.exists_mem_eq_inf'
      ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hA⟩⟩
      (fun S => M.budgetSum (M.nbr B S) / M.supplySum S)
    obtain ⟨hS₀A, hS₀ne⟩ := Finset.mem_filter.1 hS₀_mem
    have hS₀A' : S₀ ⊆ A := Finset.mem_powerset.1 hS₀A
    have htight : M.IsTightOn A B xStar S₀ :=
      ⟨hS₀A', (eq_div_iff (supplySum_pos hsup hS₀A' hS₀ne).ne').1 hS₀_eq⟩
    exact hS₀ne.mono (hmax_sub S₀ htight)
  have hunion : ∀ S₁ S₂ : Finset G, M.IsTightOn A B xStar S₁ → M.IsTightOn A B xStar S₂ →
      M.IsTightOn A B xStar (S₁ ∪ S₂) := by
    intro S₁ S₂ h₁ h₂
    refine ⟨Finset.union_subset h₁.1 h₂.1, ?_⟩
    have hval : M.supplySum (S₁ ∪ S₂) + M.supplySum (S₁ ∩ S₂) =
        M.supplySum S₁ + M.supplySum S₂ := Finset.sum_union_inter
    have hvalx : xStar * M.supplySum (S₁ ∪ S₂) + xStar * M.supplySum (S₁ ∩ S₂) =
        xStar * M.supplySum S₁ + xStar * M.supplySum S₂ := by
      rw [← mul_add, ← mul_add, hval]
    have hsub_u := hfeas (S₁ ∪ S₂) (Finset.union_subset h₁.1 h₂.1)
    have hsub_i := hfeas (S₁ ∩ S₂) (Finset.inter_subset_left.trans h₁.1)
    have hnbr := budgetSum_nbr_union_add_inter_le M B S₁ S₂
    linarith [h₁.2, h₂.2]
  have htight_SStar : M.IsTightOn A B xStar SStar := by
    have hbi : ∀ (F : Finset (Finset G)), (∀ S ∈ F, M.IsTightOn A B xStar S) →
        M.IsTightOn A B xStar (F.biUnion id) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨Finset.empty_subset A, by simp [supplySum, budgetSum, nbr_empty]⟩
      | @insert S F _ ih =>
        intro hF
        rw [Finset.biUnion_insert]
        exact hunion S (F.biUnion id) (hF S (Finset.mem_insert_self S F))
          (ih fun T hT => hF T (Finset.mem_insert_of_mem hT))
    exact hbi _ fun S hS => (Finset.mem_filter.1 hS).2
  exact ⟨hsubA, hne, htight_SStar, hmax_sub⟩

variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- **Residual-graph recovery of the maximal tight set `S*`** ([TardosVazirani2007],
Section 1.8.1, p. 25): for any maximum `s`–`t` flow `F` in `N(x*)`, the goods in `A` that cannot
reach `t` in the residual graph of `F` (`A \ W`) equal `M.maxTightSet A B hA`. -/
theorem cutGoods_maxMinCut_eq_maxTightSet {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g)
    {F : LinearFisherMarket.FlowVertex I G × LinearFisherMarket.FlowVertex I G → ℝ}
    (hF : IsFeasibleRealFlow (M.flowNetwork A B (M.minPrice A B hA)) .source .sink F)
    (hFmax : IsMaxRealFlow (M.flowNetwork A B (M.minPrice A B hA)) .source .sink
      (realNetOut F .source)) :
    LinearFisherMarket.cutGoods A (maxMinCut (M.flowNetwork A B (M.minPrice A B hA)) F .sink) =
      M.maxTightSet A B hA := by
  set xStar := M.minPrice A B hA
  set SStar := M.maxTightSet A B hA
  set W := M.flowNetwork A B xStar
  set X := maxMinCut W F .sink
  have hx0 : 0 ≤ xStar := minPrice_nonneg hA hsup
  have hW_nn : ∀ u v, 0 ≤ W u v := M.flowNetwork_nonneg hx0
  have hfeas : M.IsUniformFeasibleOn A B xStar :=
    (isUniformFeasibleOn_iff_le_minPrice hA hsup xStar).2 le_rfl
  have hsrc_min : ↑(cutWeight W ({.source} : Finset (LinearFisherMarket.FlowVertex I G))) =
      minRealCutBetween W .source .sink :=
    (isUniformFeasibleOn_iff_source_minCut hx0).1 hfeas
  have hmin_eq : minRealCutBetween W .source .sink = ↑(xStar * M.supplySum A) := by
    rw [← hsrc_min, cutWeight_flowNetwork_source]
  obtain ⟨hSStar_sub, -, hSStar_tight, hSStar_max⟩ := maxTightSet_spec (B := B) hA hsup
  apply Finset.Subset.antisymm
  · -- `cutGoods A X` is tight at `x*`, hence `⊆ S*`.
    set T := LinearFisherMarket.cutGoods A X
    have hTA : T ⊆ A := Finset.filter_subset _ _
    have hsX := source_mem_maxMinCut hF hFmax (by simp)
    have htX := sink_notMem_maxMinCut W F .sink
    have hX_min : ↑(cutWeight W X) = minRealCutBetween W .source .sink :=
      cutWeight_maxMinCut hW_nn (by simp) hF hFmax
    have hnc := LinearFisherMarket.no_cross_of_minCut
      (fun g _ => mul_nonneg hx0 (M.supply_nonneg g)) (fun i _ => M.budget_nonneg i) hsX htX hX_min
    have hcw : cutWeight W X =
        (∑ g ∈ A \ T, xStar * M.supply g) + ∑ i ∈ LinearFisherMarket.cutBuyers B X, M.budget i :=
      LinearFisherMarket.cutWeight_bipCap_of_no_cross
        (a := fun g => xStar * M.supply g) (b := M.budget) hsX htX hnc
    have hnbr_sub : M.nbr B T ⊆ LinearFisherMarket.cutBuyers B X := by
      intro i hi
      obtain ⟨hiB, g, hgT, hdes⟩ := mem_nbr.1 hi
      by_contra hnot
      exact hnc g hgT i (Finset.mem_sdiff.2 ⟨hiB, hnot⟩) hdes
    have hbud_le : M.budgetSum (M.nbr B T) ≤
        ∑ i ∈ LinearFisherMarket.cutBuyers B X, M.budget i :=
      Finset.sum_le_sum_of_subset_of_nonneg hnbr_sub fun i _ _ => M.budget_nonneg i
    have hsplit : xStar * M.supplySum A =
        (∑ g ∈ A \ T, xStar * M.supply g) + xStar * M.supplySum T := by
      rw [supplySum, supplySum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_union Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset hTA]
    have hX_eq : cutWeight W X = xStar * M.supplySum A :=
      WithTop.coe_injective (hX_min.trans hmin_eq)
    have hT_tight : M.IsTightOn A B xStar T :=
      ⟨hTA, le_antisymm (hfeas T hTA) (by linarith [hX_eq, hcw, hbud_le, hsplit])⟩
    exact hSStar_max T hT_tight
  · -- `mkCut S* (Γ_B(S*))` is a min-cut, hence `⊆ X`, giving `S* ⊆ cutGoods A X`.
    set Y := LinearFisherMarket.mkCut SStar (M.nbr B SStar)
    have hcw_Y : ↑(cutWeight W Y) = minRealCutBetween W .source .sink := by
      have hW_bip : W = LinearFisherMarket.bipCap A B (fun g => xStar * M.supply g) M.budget
          (fun g i => M.desires i g) := rfl
      rw [hmin_eq, WithTop.coe_eq_coe, hW_bip, LinearFisherMarket.cutWeight_bipCap_mkCut hSStar_sub
        (M.nbr_subset B SStar) fun g hg i hi hdes => (Finset.mem_sdiff.1 hi).2
          (mem_nbr.2 ⟨(Finset.mem_sdiff.1 hi).1, g, hg, hdes⟩)]
      have hsplit : xStar * M.supplySum A =
          (∑ g ∈ A \ SStar, xStar * M.supply g) + xStar * M.supplySum SStar := by
        rw [supplySum, supplySum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_union Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset hSStar_sub]
      change (∑ g ∈ A \ SStar, xStar * M.supply g) + M.budgetSum (M.nbr B SStar) = _
      linarith [hSStar_tight.2]
    have hY_sub_X : Y ⊆ X :=
      subset_maxMinCut_of_minCut hW_nn (by simp) hF hFmax
        (LinearFisherMarket.source_mem_mkCut _ _) (LinearFisherMarket.sink_notMem_mkCut _ _) hcw_Y
    intro g hg
    exact Finset.mem_filter.2
      ⟨hSStar_sub hg, hY_sub_X ((LinearFisherMarket.good_mem_mkCut_iff _ _ g).2 hg)⟩

/-- **Tight-set saturation and decoupling of any maximum flow at `x*`** ([TardosVazirani2007],
Section 1.8.1, proof of Lemma 1.16, p. 25): in any maximum `s`–`t` flow `F` of `N(x*)`,
every good in `A` is saturated, every buyer in `Γ_B(S*)` exhausts her budget entirely on `S*`,
no flow crosses from `A \ S*` to `Γ_B(S*)`, and consequently all flow from `A \ S*` enters
`B \ Γ_B(S*)`. -/
theorem maxFlow_tightSet_spec {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g)
    {F : LinearFisherMarket.FlowVertex I G × LinearFisherMarket.FlowVertex I G → ℝ}
    (hF : IsFeasibleRealFlow (M.flowNetwork A B (M.minPrice A B hA)) .source .sink F)
    (hFmax : IsMaxRealFlow (M.flowNetwork A B (M.minPrice A B hA)) .source .sink
      (realNetOut F .source)) :
    let xStar := M.minPrice A B hA
    let SStar := M.maxTightSet A B hA
    let TStar := M.nbr B SStar
    let f := LinearFisherMarket.ofRealFlow F
    (∀ g ∈ A, ∑ i ∈ B, f g i = xStar * M.supply g) ∧
    (∀ i ∈ TStar, ∑ g ∈ SStar, f g i = M.budget i) ∧
    (∀ g ∈ A \ SStar, ∀ i ∈ TStar, f g i = 0) ∧
    (∀ g ∈ A \ SStar, ∑ i ∈ B \ TStar, f g i = xStar * M.supply g) := by
  intro xStar SStar TStar f
  have hx0 : 0 ≤ xStar := minPrice_nonneg hA hsup
  have hfeas : M.IsUniformFeasibleOn A B xStar :=
    (isUniformFeasibleOn_iff_le_minPrice hA hsup xStar).2 le_rfl
  obtain ⟨hf_bip, -, -, -⟩ := LinearFisherMarket.isBipFlow_ofRealFlow hF
  obtain ⟨hSStar_sub, -, hSStar_tight, -⟩ := maxTightSet_spec hA hsup
  have hTStar_sub : TStar ⊆ B := M.nbr_subset B SStar
  have hsatG : ∀ g ∈ A, ∑ i ∈ B, f g i = xStar * M.supply g :=
    maxFlow_sat_goods hx0 hfeas hF hFmax
  have hsum_ST : ∑ i ∈ TStar, ∑ g ∈ SStar, f g i = M.budgetSum TStar := by
    calc
      ∑ i ∈ TStar, ∑ g ∈ SStar, f g i = ∑ g ∈ SStar, ∑ i ∈ TStar, f g i := Finset.sum_comm
      _ = ∑ g ∈ SStar, ∑ i ∈ B, f g i :=
        Finset.sum_congr rfl fun g hgS =>
          Finset.sum_subset hTStar_sub fun i hiB hiNot =>
            hf_bip.eq_zero_of_not_support fun h => hiNot (mem_nbr.2 ⟨hiB, g, hgS, h.2.2⟩)
      _ = xStar * M.supplySum SStar := by
        rw [supplySum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g hgS => hsatG g (hSStar_sub hgS)
      _ = M.budgetSum TStar := hSStar_tight.2
  have hsum_AT_le : ∑ i ∈ TStar, ∑ g ∈ A, f g i ≤ M.budgetSum TStar :=
    Finset.sum_le_sum fun i hi => hf_bip.2.2.2 i (hTStar_sub hi)
  have hsum_S_le_A : ∀ i ∈ TStar, ∑ g ∈ SStar, f g i ≤ ∑ g ∈ A, f g i := fun i _ =>
    Finset.sum_le_sum_of_subset_of_nonneg hSStar_sub fun g _ _ => hf_bip.1 g i
  have hsatT : ∀ i ∈ TStar, ∑ g ∈ SStar, f g i = M.budget i := by
    intro i hi
    have hle : ∀ i' ∈ TStar, ∑ g ∈ SStar, f g i' ≤ M.budget i' := fun i' hi' =>
      (hsum_S_le_A i' hi').trans (hf_bip.2.2.2 i' (hTStar_sub hi'))
    have hdiff : ∑ i' ∈ TStar, (M.budget i' - ∑ g ∈ SStar, f g i') = 0 := by
      rw [Finset.sum_sub_distrib]
      change M.budgetSum TStar - ∑ i' ∈ TStar, ∑ g ∈ SStar, f g i' = 0
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' hi' => sub_nonneg.2 (hle i' hi')).1
      hdiff i hi
    linarith
  have hzero_cross : ∀ g ∈ A \ SStar, ∀ i ∈ TStar, f g i = 0 := by
    intro g hg i hi
    have hsum_rem : ∑ g' ∈ A \ SStar, f g' i = 0 := by
      have hsplit : ∑ g' ∈ A, f g' i = (∑ g' ∈ A \ SStar, f g' i) + ∑ g' ∈ SStar, f g' i :=
        (Finset.sum_sdiff hSStar_sub).symm
      have hnn_rem : 0 ≤ ∑ g' ∈ A \ SStar, f g' i := Finset.sum_nonneg fun g' _ => hf_bip.1 g' i
      linarith [hf_bip.2.2.2 i (hTStar_sub hi), hsatT i hi]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun g' _ => hf_bip.1 g' i).1 hsum_rem g hg
  have hsat_rem : ∀ g ∈ A \ SStar, ∑ i ∈ B \ TStar, f g i = xStar * M.supply g := by
    intro g hg
    have hsplit : ∑ i ∈ B, f g i = (∑ i ∈ B \ TStar, f g i) + ∑ i ∈ TStar, f g i :=
      (Finset.sum_sdiff hTStar_sub).symm
    have hT0 : ∑ i ∈ TStar, f g i = 0 := Finset.sum_eq_zero fun i hi => hzero_cross g hg i hi
    linarith [hsatG g (Finset.mem_sdiff.1 hg).1]
  exact ⟨hsatG, hsatT, hzero_cross, hsat_rem⟩

omit [Fintype I] [Fintype G] in
/-- **Lemma 1.16 (part 1)** ([TardosVazirani2007], Section 1.8.1, p. 25): the critical price `x*`
remains feasible for the subproblem restricted to goods `A \ S*` and buyers `B \ Γ_B(S*)`. -/
theorem isUniformFeasibleOn_sdiff_maxTightSet [Finite I] [Finite G] {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g) :
    M.IsUniformFeasibleOn (A \ M.maxTightSet A B hA) (B \ M.nbr B (M.maxTightSet A B hA))
      (M.minPrice A B hA) := by
  cases nonempty_fintype I
  cases nonempty_fintype G
  set xStar := M.minPrice A B hA
  set SStar := M.maxTightSet A B hA
  set TStar := M.nbr B SStar
  have hx0 : 0 ≤ xStar := minPrice_nonneg hA hsup
  obtain ⟨F, hF, hFmax⟩ := exists_isMaxRealFlow (M.flowNetwork_nonneg hx0) .source .sink
  obtain ⟨hf_bip, -, -, -⟩ := LinearFisherMarket.isBipFlow_ofRealFlow hF
  obtain ⟨-, -, -, hsat_rem⟩ := maxFlow_tightSet_spec hA hsup hF hFmax
  set f := LinearFisherMarket.ofRealFlow F
  -- Restrict `f` to `(A \ S*, B \ T*)` and apply Lemma 1.15.
  let fRem : G → I → ℝ := fun g i => if g ∈ A \ SStar ∧ i ∈ B \ TStar then f g i else 0
  have hfRem : LinearFisherMarket.IsBipFlow (A \ SStar) (B \ TStar)
      (fun g => xStar * M.supply g) M.budget (fun g i => M.desires i g) fRem := by
    refine ⟨fun g i => by dsimp only [fRem]; split_ifs <;> [exact hf_bip.1 g i; exact le_rfl],
      fun g i hpos => ?_, fun g hg => ?_, fun i hi => ?_⟩
    · dsimp only [fRem] at hpos
      split_ifs at hpos with hgi
      · exact ⟨hgi.1, hgi.2, (hf_bip.2.1 g i hpos).2.2⟩
      · exact (lt_irrefl (0 : ℝ) hpos).elim
    · have heq : ∑ i ∈ B \ TStar, fRem g i = ∑ i ∈ B \ TStar, f g i :=
        Finset.sum_congr rfl fun i hi => by simp only [fRem, hg, hi, and_self, ↓reduceIte]
      rw [heq, hsat_rem g hg]
    · calc
        ∑ g ∈ A \ SStar, fRem g i = ∑ g ∈ A \ SStar, f g i :=
          Finset.sum_congr rfl fun g hg => by simp only [fRem, hg, hi, and_self, ↓reduceIte]
        _ ≤ ∑ g ∈ A, f g i := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun g _ _ => hf_bip.1 g i
        _ ≤ M.budget i := hf_bip.2.2.2 i (Finset.mem_sdiff.1 hi).1
  have hFRem := LinearFisherMarket.isFeasibleRealFlow_toRealFlow
    (fun g _ => mul_nonneg hx0 (M.supply_nonneg g)) (fun i _ => M.budget_nonneg i) hfRem
  have hval : realNetOut (LinearFisherMarket.toRealFlow fRem) .source =
      xStar * M.supplySum (A \ SStar) := by
    rw [LinearFisherMarket.realNetOut_toRealFlow]
    have hsum1 : ∑ g : G, ∑ i : I, fRem g i = ∑ g ∈ A \ SStar, ∑ i ∈ B \ TStar, f g i := by
      calc
        ∑ g : G, ∑ i : I, fRem g i = ∑ g ∈ A \ SStar, ∑ i : I, fRem g i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg =>
            Finset.sum_eq_zero fun i _ => by simp only [fRem, hg, false_and, ↓reduceIte]
        _ = ∑ g ∈ A \ SStar, ∑ i ∈ B \ TStar, f g i :=
          Finset.sum_congr rfl fun g hg => by
            calc
              ∑ i : I, fRem g i = ∑ i ∈ B \ TStar, fRem g i := by
                symm
                exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                  simp only [fRem, hi, and_false, ↓reduceIte]
              _ = ∑ i ∈ B \ TStar, f g i :=
                Finset.sum_congr rfl fun i hi => by simp only [fRem, hg, hi, and_self, ↓reduceIte]
    rw [hsum1, supplySum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg => hsat_rem g hg
  rw [isUniformFeasibleOn_iff_source_minCut hx0]
  have hle_min : ↑(realNetOut (LinearFisherMarket.toRealFlow fRem) .source) ≤
      minRealCutBetween (M.flowNetwork (A \ SStar) (B \ TStar) xStar) .source .sink :=
    (le_minRealCutBetween_iff _ _).mpr fun X hs ht =>
      WithTop.coe_le_coe.mpr (hFRem.realNetOut_le_cutWeight hs ht)
  rw [hval, ← cutWeight_flowNetwork_source M (A \ SStar) (B \ TStar) xStar] at hle_min
  exact le_antisymm hle_min
    (minRealCutBetween_le_cutWeight _ (Finset.mem_singleton_self _) (by simp))

omit [Fintype I] [Fintype G] in
/-- **Lemma 1.16 (part 2)** ([TardosVazirani2007], Section 1.8.1, p. 25): in the subgraph induced
on `(A \ S*, B \ Γ_B(S*))`, every remaining good has an interested remaining buyer and every
remaining buyer desires at least one remaining good. -/
theorem nonzero_degree_sdiff_maxTightSet [Finite I] [Finite G] {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty)
    (hsup : ∀ g ∈ A, 0 < M.supply g) (hbud : ∀ i ∈ B, 0 < M.budget i)
    (hgood : ∀ g ∈ A, ∃ i ∈ B, M.desires i g) (hbuyer : ∀ i ∈ B, ∃ g ∈ A, M.desires i g) :
    let SStar := M.maxTightSet A B hA
    let TStar := M.nbr B SStar
    (∀ g ∈ A \ SStar, ∃ i ∈ B \ TStar, M.desires i g) ∧
    (∀ i ∈ B \ TStar, ∃ g ∈ A \ SStar, M.desires i g) := by
  cases nonempty_fintype I
  cases nonempty_fintype G
  intro SStar TStar
  set xStar := M.minPrice A B hA
  have hx_pos : 0 < xStar := minPrice_pos hA hsup hbud hgood
  obtain ⟨F, hF, hFmax⟩ := exists_isMaxRealFlow (M.flowNetwork_nonneg hx_pos.le) .source .sink
  obtain ⟨hf_bip, -, -, -⟩ := LinearFisherMarket.isBipFlow_ofRealFlow hF
  obtain ⟨-, -, -, hsat_rem⟩ := maxFlow_tightSet_spec hA hsup hF hFmax
  constructor
  · intro g hg
    have hgA : g ∈ A := (Finset.mem_sdiff.1 hg).1
    have hpos : (0 : ℝ) < ∑ i ∈ B \ TStar, LinearFisherMarket.ofRealFlow F g i := by
      rw [hsat_rem g hg]
      exact mul_pos hx_pos (hsup g hgA)
    obtain ⟨i, hi, hfi⟩ := Finset.exists_pos_of_sum_pos hpos
    exact ⟨i, hi, (hf_bip.2.1 g i hfi).2.2⟩
  · intro i hi
    obtain ⟨hiB, hiNot⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨g, hgA, hdes⟩ := hbuyer i hiB
    refine ⟨g, Finset.mem_sdiff.2 ⟨hgA, fun hgS => hiNot (mem_nbr.2 ⟨hiB, g, hgS, hdes⟩)⟩, hdes⟩

omit [Fintype I] [Fintype G] in
/-- **Strict price increase across iterations** ([TardosVazirani2007], Section 1.8.1, proof of
Theorem 1.17, p. 25): if `A \ S*` is nonempty, its critical price strictly exceeds `x*`. -/
theorem minPrice_lt_minPrice_sdiff [Finite I] [Finite G] {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g)
    (hA' : (A \ M.maxTightSet A B hA).Nonempty) :
    M.minPrice A B hA <
      M.minPrice (A \ M.maxTightSet A B hA) (B \ M.nbr B (M.maxTightSet A B hA)) hA' := by
  set xStar := M.minPrice A B hA
  set SStar := M.maxTightSet A B hA
  set TStar := M.nbr B SStar
  set A' := A \ SStar
  set B' := B \ TStar
  have hsup' : ∀ g ∈ A', 0 < M.supply g := fun g hg => hsup g (Finset.mem_sdiff.1 hg).1
  have hfeas' := isUniformFeasibleOn_sdiff_maxTightSet (B := B) hA hsup
  have hle : xStar ≤ M.minPrice A' B' hA' :=
    (isUniformFeasibleOn_iff_le_minPrice hA' hsup' xStar).1 hfeas'
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨hSStar_sub, -, hSStar_tight, hSStar_max⟩ := maxTightSet_spec hA hsup
  obtain ⟨hT_sub, hT_ne, hT_tight, -⟩ := maxTightSet_spec hA' hsup'
  set T := M.maxTightSet A' B' hA'
  have hT_disj : Disjoint SStar T := Finset.disjoint_sdiff.mono_right hT_sub
  have hnbr_disj : Disjoint TStar (M.nbr B' T) :=
    Finset.disjoint_sdiff.mono_right (M.nbr_subset B' T)
  have hnbr_union : M.nbr B (SStar ∪ T) = TStar ∪ M.nbr B' T := by
    ext i
    simp only [mem_nbr, Finset.mem_union, TStar, B', Finset.mem_sdiff]
    constructor
    · rintro ⟨hiB, g, hgS | hgT, hdes⟩
      · exact Or.inl ⟨hiB, g, hgS, hdes⟩
      · by_cases hiT : ∃ g' ∈ SStar, M.desires i g'
        · exact Or.inl ⟨hiB, hiT⟩
        · exact Or.inr ⟨⟨hiB, fun h => hiT h.2⟩, g, hgT, hdes⟩
    · rintro (⟨hiB, g, hgS, hdes⟩ | ⟨⟨hiB, _⟩, g, hgT, hdes⟩)
      · exact ⟨hiB, g, Or.inl hgS, hdes⟩
      · exact ⟨hiB, g, Or.inr hgT, hdes⟩
  have hunion_tight : M.IsTightOn A B xStar (SStar ∪ T) := by
    refine ⟨Finset.union_subset hSStar_sub (hT_sub.trans Finset.sdiff_subset), ?_⟩
    rw [supplySum, Finset.sum_union hT_disj, mul_add, hnbr_union, budgetSum,
      Finset.sum_union hnbr_disj]
    have hT_eq : xStar * M.supplySum T = M.budgetSum (M.nbr B' T) := by
      rw [heq]; exact hT_tight.2
    change xStar * M.supplySum SStar + xStar * M.supplySum T =
      M.budgetSum TStar + M.budgetSum (M.nbr B' T)
    linarith [hSStar_tight.2]
  have hsub_SStar : T ⊆ SStar :=
    Finset.subset_union_right.trans (hSStar_max (SStar ∪ T) hunion_tight)
  obtain ⟨g, hgT⟩ := hT_ne
  exact Finset.disjoint_left.1 hT_disj (hsub_SStar hgT) hgT

end TightSetsAndLemma116

end UniformFisherMarket

/-! ### Exact rational recovery from a `1 / D²` binary-search bracket -/

section RationalRecovery

/-- Output of Euclidean / Stern-Brocot open-interval rational recovery: numerator `num`,
denominator `den`, and recursive division step count `steps`. -/
private structure OpenRatResult where
  num : ℕ
  den : ℕ
  steps : ℕ

/-- Euclidean / Stern-Brocot search for the smallest-denominator rational `p / q` strictly inside
the open interval `(a / b, c / d)` (valid for `0 < b`, `0 < d`, `a * d < c * b`). At each
recursive call, `a' = d`, `b' = c - (a / b) * d ≤ d`, and `d' = a % b < b`, so from the second
call onward `2 * (a' * d') < a * d` and the recursion takes `O(log (b * d))` steps. -/
private def simplestInOpen (a b c d : ℕ) : OpenRatResult :=
  if hb : b = 0 then ⟨0, 0, 0⟩
  else if hd : d = 0 then ⟨0, 0, 0⟩
  else
    let m := a / b
    let r := a % b
    if (m + 1) * d < c then ⟨m + 1, 1, 1⟩
    else
      let c' := c - m * d
      if hr : r = 0 then
        let q := d / c' + 1
        ⟨m * q + 1, q, 1⟩
      else if hc' : c' = 0 then ⟨0, 0, 1⟩
      else
        let res := simplestInOpen d c' b r
        ⟨m * res.num + res.den, res.num, res.steps + 1⟩
termination_by b + d
decreasing_by
  have hr_lt : r < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  have hc'_le : c' ≤ d := Nat.sub_le_of_le_add (by linarith [Nat.add_mul m 1 d])
  exact (Nat.add_lt_add_of_le_of_lt hc'_le hr_lt).trans_eq (Nat.add_comm d b)

private theorem simplestInOpen_spec :
    ∀ n a b c d : ℕ, b + d = n → 0 < b → 0 < d → a * d < c * b →
      let res := simplestInOpen a b c d
      1 ≤ res.den ∧ a * res.den < b * res.num ∧ d * res.num < c * res.den ∧
      (∀ p₀ q₀ : ℕ, 1 ≤ q₀ → a * q₀ < b * p₀ → d * p₀ < c * q₀ →
        res.num ≤ p₀ ∧ res.den ≤ q₀) ∧
      res.steps ≤ Nat.log 2 (b * d) + 2 ∧
      (b ≤ a → res.steps ≤ Nat.log 2 (a * d) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c d hbd hb hd hlt
    rw [simplestInOpen]
    simp only [hb.ne', hd.ne', ↓reduceDIte]
    set m := a / b
    set r := a % b
    have hdiv : b * m + r = a := Nat.div_add_mod a b
    have hr_lt : r < b := Nat.mod_lt a hb
    split_ifs with h1 hr hc' <;> dsimp only
    · refine ⟨le_rfl, by nlinarith, by linarith, fun p₀ q₀ hq₀ ha _ => ⟨?_, hq₀⟩, by omega,
        fun _ => by omega⟩
      have : m * q₀ < p₀ := by nlinarith
      nlinarith
    · have hmc : m * d < c := by nlinarith
      set c' := c - m * d
      have hc'_eq : m * d + c' = c := by omega
      have hc'_pos : 0 < c' := by omega
      have hdiv_d : d < c' * (d / c' + 1) := Nat.lt_mul_div_succ d hc'_pos
      refine ⟨Nat.succ_pos _, by nlinarith, by nlinarith, fun p₀ q₀ hq₀ ha hc0 => ?_,
        by omega, fun _ => by omega⟩
      have hmp : m * q₀ + 1 ≤ p₀ := by
        have : m * q₀ < p₀ := by nlinarith
        omega
      have := Nat.div_lt_of_lt_mul (by nlinarith : d < c' * q₀)
      exact ⟨by nlinarith, by omega⟩
    · exfalso
      have : m * d < c := by nlinarith
      omega
    · have hmc : m * d < c := by nlinarith only [hlt, hdiv, hb]
      set c' := c - m * d
      have hc'_eq : m * d + c' = c := by omega
      have hc'_pos : 0 < c' := Nat.pos_of_ne_zero hc'
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
      have hc'_le : c' ≤ d := by
        have : c ≤ m * d + d := by linarith [Nat.add_mul m 1 d]
        omega
      obtain ⟨hden, hlo', hhi', hmin', _, hst'⟩ :=
        ih (c' + r) (by omega) d c' b r rfl hc'_pos hr_pos (by nlinarith only [hlt, hdiv, hc'_eq])
      generalize simplestInOpen d c' b r = res at hden hlo' hhi' hmin' hst' ⊢
      have hnum_pos : 1 ≤ res.num := by nlinarith only [hd, hden, hlo']
      have hst_dr : res.steps ≤ Nat.log 2 (d * r) + 1 := hst' hc'_le
      have hlog_bd : Nat.log 2 (d * r) ≤ Nat.log 2 (b * d) :=
        Nat.log_mono_right (by nlinarith only [hr_lt])
      refine ⟨hnum_pos, by nlinarith only [hdiv, hhi'], by nlinarith only [hc'_eq, hlo'],
        fun p₀ q₀ hq₀ ha hc0 => ?_, by omega, fun hba => ?_⟩
      · have hmp : m * q₀ < p₀ := by nlinarith only [ha, hdiv, hb]
        set p₀' := p₀ - m * q₀
        have hp₀' : m * q₀ + p₀' = p₀ := by omega
        obtain ⟨hq_le, hp_le⟩ := hmin' q₀ p₀' (by omega)
          (by nlinarith only [hc0, hp₀', hc'_eq]) (by nlinarith only [ha, hdiv, hp₀'])
        exact ⟨by nlinarith only [hq_le, hp_le, hp₀'], hq_le⟩
      · have hm_pos : 1 ≤ m := Nat.div_pos hba hb
        have h2r : r * 2 ≤ a := by nlinarith only [hm_pos, hdiv, hr_lt]
        have hmul := Nat.log_mul_base one_lt_two (Nat.mul_pos hd hr_pos).ne'
        have hmono := Nat.log_mono_right (b := 2) (by nlinarith only [h2r] : d * r * 2 ≤ a * d)
        omega

/-- On denominators `1 ≤ q ≤ D` with `1 ≤ k`, membership in the half-open bracket
`[k / D², (k + 1) / D²)` is equivalent to membership in the open interval
`((k * (D + 1) - 1) / (D² * (D + 1)), (k + 1) / D²)`. -/
private theorem open_bracket_iff {D k p q : ℕ} (hk : 1 ≤ k) (hq_pos : 1 ≤ q) (hq_le : q ≤ D) :
    (k * (D + 1) - 1) * q < D ^ 2 * (D + 1) * p ∧ D ^ 2 * p < (k + 1) * q ↔
      k * q ≤ p * D ^ 2 ∧ p * D ^ 2 < (k + 1) * q := by
  have hkD : 1 ≤ k * (D + 1) := Nat.mul_pos hk (Nat.succ_pos D)
  have hsub : (k * (D + 1) - 1) * q + q = k * (D + 1) * q := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left q hkD
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, by linarith⟩
  · by_contra hlt
    push Not at hlt
    have : (p * D ^ 2 + 1) * (D + 1) ≤ k * q * (D + 1) := Nat.mul_le_mul_right (D + 1) hlt
    nlinarith
  · nlinarith

private theorem open_bracket_lt (D k : ℕ) (hD : 0 < D) :
    (k * (D + 1) - 1) * D ^ 2 < (k + 1) * (D ^ 2 * (D + 1)) := by
  have hsub : k * (D + 1) - 1 ≤ k * (D + 1) := Nat.sub_le _ 1
  have hD2 : 0 < D ^ 2 := by positivity
  nlinarith

/-- Exact `O(log D)` recovery of a nonnegative rational `p / q` with denominator `1 ≤ q ≤ D` from
the integer bracket `[k / D², (k + 1) / D²)`: maps the half-open bracket to the equivalent open
interval `((k * (D + 1) - 1) / (D² * (D + 1)), (k + 1) / D²)` and runs Euclidean / Stern-Brocot
open-interval reduction (`simplestInOpen`), returning `0` if no rational with denominator at most
`D` lies in the bracket. -/
def recoverRat (D k : ℕ) : ℚ :=
  if D = 0 ∨ k = 0 then 0
  else
    let D2 := D ^ 2
    let res := simplestInOpen (k * (D + 1) - 1) (D2 * (D + 1)) (k + 1) D2
    if res.den ≤ D then (res.num : ℚ) / (res.den : ℚ) else 0

/-- Number of recursive Euclidean / Stern-Brocot open-interval division steps executed by
`recoverRat D k`. -/
def recoverRatSteps (D k : ℕ) : ℕ :=
  if D = 0 ∨ k = 0 then 0
  else
    let D2 := D ^ 2
    (simplestInOpen (k * (D + 1) - 1) (D2 * (D + 1)) (k + 1) D2).steps

/-- Logarithmic step bound for `recoverRat`: Euclidean / Stern-Brocot rational recovery executes at
most `5 * Nat.log 2 D + 6` recursive division steps for every `D` and `k`. -/
theorem recoverRatSteps_le (D k : ℕ) :
    recoverRatSteps D k ≤ 5 * Nat.log 2 D + 6 := by
  by_cases h0 : D = 0 ∨ k = 0
  · simp [recoverRatSteps, h0]
  · simp only [recoverRatSteps, h0, ↓reduceIte]
    push Not at h0
    have hD_pos : 0 < D := Nat.pos_of_ne_zero h0.1
    have hD2_pos : 0 < D ^ 2 := by positivity
    obtain ⟨-, -, -, -, hst, -⟩ := simplestInOpen_spec _ _ _ _ _ rfl
      (Nat.mul_pos hD2_pos (Nat.add_one_pos D)) hD2_pos (open_bracket_lt D k hD_pos)
    have hlt_pow : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self one_lt_two D
    set P := 2 ^ (Nat.log 2 D + 1)
    have hD1 : D + 1 ≤ P := hlt_pow
    have hsq : D ^ 2 < P ^ 2 := Nat.pow_lt_pow_left hlt_pow two_ne_zero
    have hpow_bd : D ^ 2 * (D + 1) * D ^ 2 < 2 ^ (5 * Nat.log 2 D + 5) := by
      have h1 : D ^ 2 * (D + 1) < P ^ 2 * P :=
        Nat.mul_lt_mul_of_lt_of_le hsq hD1 (by positivity)
      have h2 : D ^ 2 * (D + 1) * D ^ 2 < P ^ 2 * P * P ^ 2 :=
        Nat.mul_lt_mul_of_lt_of_le h1 hsq.le (by positivity)
      have h3 : P ^ 2 * P * P ^ 2 = 2 ^ (5 * Nat.log 2 D + 5) := by
        simp only [P]
        ring
      omega
    have hlog_lt : Nat.log 2 (D ^ 2 * (D + 1) * D ^ 2) < 5 * Nat.log 2 D + 5 :=
      Nat.log_lt_of_lt_pow (by positivity) hpow_bd
    omega

/-- Empty-bracket behavior of `recoverRat`: if no rational `p / q` with `1 ≤ q ≤ D` lies in
`[k / D², (k + 1) / D²)`, then `recoverRat D k = 0`. -/
theorem recoverRat_eq_zero_of_forall_not_mem {D k : ℕ}
    (h : ∀ p q : ℕ, 1 ≤ q → q ≤ D → ¬ (k * q ≤ p * D ^ 2 ∧ p * D ^ 2 < (k + 1) * q)) :
    recoverRat D k = 0 := by
  by_cases h0 : D = 0 ∨ k = 0
  · simp [recoverRat, h0]
  · simp only [recoverRat, h0, ↓reduceIte]
    split_ifs with hle
    · exfalso
      push Not at h0
      have hD_pos : 0 < D := Nat.pos_of_ne_zero h0.1
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero h0.2
      have hD2_pos : 0 < D ^ 2 := by positivity
      obtain ⟨hden, hlo, hhi, -, -⟩ := simplestInOpen_spec _ _ _ _ _ rfl
        (Nat.mul_pos hD2_pos (Nat.add_one_pos D)) hD2_pos (open_bracket_lt D k hD_pos)
      exact h _ _ hden hle ((open_bracket_iff hk_pos hden hle).1 ⟨hlo, hhi⟩)
    · rfl

/-- **Uniqueness and exact recovery of rationals with denominator `≤ D`**: if `1 ≤ q₀ ≤ D` and
`k / D² ≤ p₀ / q₀ < (k + 1) / D²`, then `recoverRat D k` equals `p₀ / q₀` and has reduced
denominator at most `D`. -/
theorem recoverRat_spec {D k p₀ q₀ : ℕ} (hq₀_pos : 1 ≤ q₀) (hq₀_le : q₀ ≤ D)
    (hlo : (k : ℝ) / ((D ^ 2 : ℕ) : ℝ) ≤ (p₀ : ℝ) / (q₀ : ℝ))
    (hhi : (p₀ : ℝ) / (q₀ : ℝ) < ((k + 1 : ℕ) : ℝ) / ((D ^ 2 : ℕ) : ℝ)) :
    (recoverRat D k : ℝ) = (p₀ : ℝ) / (q₀ : ℝ) ∧ (recoverRat D k).den ≤ D := by
  have hD_pos : 1 ≤ D := hq₀_pos.trans hq₀_le
  set D2 := D ^ 2
  have hD2_pos : 0 < D2 := by positivity
  have hD2_real : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast hD2_pos
  have hq₀_real : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
  have hlo_nat : k * q₀ ≤ p₀ * D2 := by
    exact_mod_cast (div_le_div_iff₀ hD2_real hq₀_real).1 hlo
  have hhi_nat : p₀ * D2 < (k + 1) * q₀ := by
    exact_mod_cast (div_lt_div_iff₀ hq₀_real hD2_real).1 hhi
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hq₀_le_D2 : q₀ ≤ D2 := by
      calc q₀ ≤ D := hq₀_le
        _ ≤ D * D := Nat.le_mul_self D
        _ = D2 := (sq D).symm
    have hp₀ : p₀ = 0 := by nlinarith
    simp [recoverRat, hp₀, hD_pos]
  · obtain ⟨hden, hlo', hhi', hmin', -⟩ := simplestInOpen_spec _ _ _ _ _ rfl
      (Nat.mul_pos hD2_pos (Nat.add_one_pos D)) hD2_pos (open_bracket_lt D k hD_pos)
    set res := simplestInOpen (k * (D + 1) - 1) (D2 * (D + 1)) (k + 1) D2
    obtain ⟨hlo₀, hhi₀⟩ := (open_bracket_iff hk_pos hq₀_pos hq₀_le).2 ⟨hlo_nat, hhi_nat⟩
    have hq_le : res.den ≤ D := (hmin' p₀ q₀ hq₀_pos hlo₀ hhi₀).2.trans hq₀_le
    obtain ⟨hp_lo, hp_hi⟩ := (open_bracket_iff hk_pos hden hq_le).1 ⟨hlo', hhi'⟩
    have hqq₀_le : res.den * q₀ ≤ D2 := by
      calc res.den * q₀ ≤ D * D := Nat.mul_le_mul hq_le hq₀_le
        _ = D2 := (sq D).symm
    have hcross : res.num * q₀ = p₀ * res.den := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have : (res.num * q₀ + 1) * D2 ≤ p₀ * res.den * D2 := Nat.mul_le_mul_right D2 hlt'
        nlinarith
      · have : (p₀ * res.den + 1) * D2 ≤ res.num * q₀ * D2 := Nat.mul_le_mul_right D2 hgt'
        nlinarith
    have hrec_eq : recoverRat D k = (res.num : ℚ) / (res.den : ℚ) := by
      have hne : ¬ (D = 0 ∨ k = 0) := by omega
      simp only [recoverRat, hne, ↓reduceIte, hq_le, res, D2]
    have hq'_real : (0 : ℝ) < (res.den : ℝ) := by exact_mod_cast hden
    refine ⟨?_, ?_⟩
    · rw [hrec_eq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
        div_eq_div_iff hq'_real.ne' hq₀_real.ne']
      exact_mod_cast hcross
    · rw [hrec_eq]
      have hdvd : ((res.num : ℚ) / (res.den : ℚ)).den ∣ res.den := by
        rw [show ((res.num : ℚ) / (res.den : ℚ)) = Rat.divInt (res.num : ℤ) (res.den : ℤ) by
          rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]]
        exact Int.natCast_dvd_natCast.1 (Rat.den_dvd (res.num : ℤ) res.den)
      exact (Nat.le_of_dvd hden hdvd).trans hq_le

end RationalRecovery

/-! ### Step towards Theorem 1.17: Binary-search and max-flow oracle program -/

/-- Output of the iterative simple-market clearing oracle program (after [TardosVazirani2007],
Section 1.8.1, Theorem 1.17, pp. 25-26): goods allocation, exact rational clearing prices, and
number of tight-set iterations executed. -/
structure UniformFisherResult (I G : Type*) where
  /-- Allocation `alloc i g` of good `g` assigned to buyer `i`. -/
  alloc : I → G → ℝ
  /-- Exact rational equilibrium prices `priceQ g`. -/
  priceQ : G → ℚ
  /-- Number of tight-set iterations executed. -/
  iterations : ℕ

namespace UniformFisherMarket

section Algorithm

variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- Single feasibility probe at rational uniform price `k / denom` using one max-flow oracle call
([TardosVazirani2007], Section 1.8.1, pp. 24–25). -/
noncomputable def probeFeasible (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (denom k : ℕ) :
    FreeM (LinearFisherMarket.MaxFlowQuery I G) Bool := do
  let x : ℝ := (k : ℝ) / (denom : ℝ)
  let F ← FreeM.lift (.maxFlow (M.flowNetwork A B x))
  pure (open scoped Classical in decide (realNetOut F .source = x * M.supplySum A))

/-- Binary search for the critical uniform price `x*` (after [TardosVazirani2007], Section 1.8.1,
pp. 25-26): bisects `[0, aTot² * mTot + 1)` via `Cslib.Query.lowerBoundBy` using at most
`Nat.log 2 (aTot² * mTot + 1) + 1` max-flow oracle calls and recovers the exact rational `x*` via
the `O(log aTot)` Euclidean procedure `recoverRat`. Only max-flow oracle calls are counted in
`FreeM`; noncomputable classical real equality in `probeFeasible` and `recoverRat` are uncharged. -/
noncomputable def findCriticalPriceProgram (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (aTot mTot : ℕ) :
    FreeM (LinearFisherMarket.MaxFlowQuery I G) ℚ := do
  let kHi ← lowerBoundBy (M.probeFeasible A B (aTot ^ 2)) 0 (aTot ^ 2 * mTot + 1)
  pure (recoverRat aTot (kHi - 1))

omit [DecidableEq I] [DecidableEq G] in
private theorem exists_nat_ratio_minPrice {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty)
    {m : I → ℕ} {a : G → ℕ}
    (hm : ∀ i, M.budget i = (m i : ℝ)) (ha : ∀ g, M.supply g = (a g : ℝ))
    (ha_pos : ∀ g, 0 < a g) :
    ∃ (p₀ q₀ : ℕ), 1 ≤ q₀ ∧ q₀ ≤ ∑ g : G, a g ∧ p₀ ≤ ∑ i : I, m i ∧
      M.minPrice A B hA = (p₀ : ℝ) / (q₀ : ℝ) := by
  obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := Finset.exists_mem_eq_inf'
    ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hA⟩⟩
    (fun S => M.budgetSum (M.nbr B S) / M.supplySum S)
  obtain ⟨hS₀A, hS₀ne⟩ := Finset.mem_filter.1 hS₀_mem
  refine ⟨∑ i ∈ M.nbr B S₀, m i, ∑ g ∈ S₀, a g, ?_, ?_, ?_, ?_⟩
  · obtain ⟨g₀, hg₀⟩ := hS₀ne
    exact (ha_pos g₀).trans_le (Finset.single_le_sum (fun g _ => Nat.zero_le (a g)) hg₀)
  · exact Finset.sum_le_sum_of_subset (Finset.subset_univ S₀)
  · exact Finset.sum_le_sum_of_subset (Finset.subset_univ (M.nbr B S₀))
  · unfold minPrice
    rw [hS₀_eq, budgetSum, supplySum]
    simp only [hm, ha, Nat.cast_sum]

omit [DecidableEq I] [DecidableEq G] in
/-- Specification of `findCriticalPriceProgram`: recovers the exact rational critical price `x*`
with denominator at most `aTot = ∑ g, a g` in at most `Nat.log 2 (aTot² * mTot + 1) + 1` max-flow
oracle calls. -/
theorem findCriticalPriceProgram_spec {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty)
    {m : I → ℕ} {a : G → ℕ}
    (hm : ∀ i, M.budget i = (m i : ℝ)) (ha : ∀ g, M.supply g = (a g : ℝ))
    (ha_pos : ∀ g, 0 < a g)
    {oracle : {ι : Type} → LinearFisherMarket.MaxFlowQuery I G ι → ι}
    (horacle : LinearFisherMarket.IsValidMaxFlowOracle oracle) :
    let aTot := ∑ g : G, a g
    let mTot := ∑ i : I, m i
    let xQ := (M.findCriticalPriceProgram A B aTot mTot).eval oracle
    (xQ : ℝ) = M.minPrice A B hA ∧
      xQ.den ≤ aTot ∧
      (M.findCriticalPriceProgram A B aTot mTot).countQueries oracle ≤
        Nat.log 2 (aTot ^ 2 * mTot + 1) + 1 := by
  classical
  intro aTot mTot xQ
  have hsup : ∀ g ∈ A, 0 < M.supply g := fun g _ => by rw [ha g]; exact_mod_cast ha_pos g
  obtain ⟨p₀, q₀, hq₀_pos, hq₀_le, hp₀_le, hmin_eq⟩ := exists_nat_ratio_minPrice hA hm ha ha_pos
  have haTot_pos : 1 ≤ aTot := hq₀_pos.trans hq₀_le
  set D2 := aTot ^ 2
  have hD2_pos : 0 < D2 := by positivity
  have hD2_real : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast hD2_pos
  have hprobe_eval (k : ℕ) :
      (M.probeFeasible A B D2 k).eval oracle =
        decide ((k : ℝ) / (D2 : ℝ) ≤ M.minPrice A B hA) := by
    have hx0 : 0 ≤ (k : ℝ) / (D2 : ℝ) := div_nonneg (Nat.cast_nonneg k) hD2_real.le
    change (FreeM.lift (.maxFlow _) >>= fun _ => pure _).eval oracle = _
    rw [FreeM.eval_liftBind, FreeM.eval_pure, decide_eq_decide,
      ← isUniformFeasibleOn_iff_maxFlow_eq hx0 (horacle _ (M.flowNetwork_nonneg hx0)).2,
      isUniformFeasibleOn_iff_le_minPrice hA hsup]
  have hprobe_count (k : ℕ) : (M.probeFeasible A B D2 k).countQueries oracle ≤ 1 := by
    simp [probeFeasible, FreeM.countQueries_lift]
  set hi := D2 * mTot + 1
  set t : ℕ → Bool := fun k => (M.probeFeasible A B D2 k).eval oracle
  have hmono : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ < hi → t k₂ = true → t k₁ = true := by
    intro k₁ k₂ _ hk₁₂ _ hk₂
    simp only [t, hprobe_eval, decide_eq_true_eq] at hk₂ ⊢
    exact (div_le_div_of_nonneg_right (Nat.cast_le.2 hk₁₂) hD2_real.le).trans hk₂
  obtain ⟨_, hkHi_le, hk_true, hk_false⟩ := lowerBound_spec t hmono
  set kHi := lowerBound t 0 hi
  have ht0 : t 0 = true := by
    simp only [t, hprobe_eval, Nat.cast_zero, zero_div, decide_eq_true_eq]
    exact minPrice_nonneg hA hsup
  have hkHi_pos : 1 ≤ kHi := Nat.one_le_iff_ne_zero.2 fun h0 => by
    simpa [ht0] using hk_false 0 h0.le (by omega)
  have hlo_bracket : ((kHi - 1 : ℕ) : ℝ) / (D2 : ℝ) ≤ (p₀ : ℝ) / (q₀ : ℝ) := by
    have htr := hk_true (kHi - 1) (Nat.zero_le _) (by omega)
    simp only [t, hprobe_eval, decide_eq_true_eq] at htr
    rwa [← hmin_eq]
  have hhi_bracket : (p₀ : ℝ) / (q₀ : ℝ) < (((kHi - 1) + 1 : ℕ) : ℝ) / (D2 : ℝ) := by
    rcases lt_or_eq_of_le (show kHi ≤ hi by simpa [Nat.max_eq_right (Nat.zero_le hi)] using hkHi_le)
      with hlt | heq
    · have hfl := hk_false kHi le_rfl hlt
      simp only [t, hprobe_eval, decide_eq_false_iff_not, not_le] at hfl
      rwa [Nat.sub_add_cancel hkHi_pos, ← hmin_eq]
    · rw [Nat.sub_add_cancel hkHi_pos, heq]
      calc (p₀ : ℝ) / q₀ ≤ p₀ := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hq₀_pos)
        _ ≤ mTot := by exact_mod_cast hp₀_le
        _ < hi / D2 := by
          rw [lt_div_iff₀ hD2_real, show hi = D2 * mTot + 1 from rfl]
          cast_linarith
  obtain ⟨hrec_val, hrec_den⟩ := recoverRat_spec hq₀_pos hq₀_le hlo_bracket hhi_bracket
  have heval_eq : xQ = recoverRat aTot (kHi - 1) := by
    simp only [xQ, findCriticalPriceProgram, FreeM.eval_bind, eval_lowerBoundBy, FreeM.eval_pure]
    rfl
  have hcount_le : (M.findCriticalPriceProgram A B aTot mTot).countQueries oracle ≤
      Nat.log 2 (aTot ^ 2 * mTot + 1) + 1 := by
    simp only [findCriticalPriceProgram, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    simpa using countQueries_lowerBoundBy_le oracle (M.probeFeasible A B D2) (c := 1)
      (lo := 0) (hi := hi) fun k _ _ => hprobe_count k
  exact ⟨by rw [heval_eq, hrec_val, hmin_eq], by rw [heval_eq]; exact hrec_den, hcount_le⟩

/-- Iterative tight-set peeling loop in `FreeM (LinearFisherMarket.MaxFlowQuery I G)`
([TardosVazirani2007], Section 1.8.1, pp. 25–26): at each step finds the critical uniform price
`x*` via binary search, computes a max-flow `F` in `N(x*)`, extracts the maximal tight set
`S* = A \ W` from the residual graph of `F`, settles prices and allocations on `(S*, Γ_B(S*))`, and
recurses on `(A \ S*, B \ Γ_B(S*))`. -/
private noncomputable def uniformFisherLoop (M : UniformFisherMarket I G) (aTot mTot : ℕ) :
    ℕ → Finset G → Finset I → (I → G → ℝ) → (G → ℚ) → ℕ →
    FreeM (LinearFisherMarket.MaxFlowQuery I G) (UniformFisherResult I G)
  | 0, _, _, alloc, priceQ, iters => pure ⟨alloc, priceQ, iters⟩
  | fuel + 1, A, B, alloc, priceQ, iters =>
    if A = ∅ then pure ⟨alloc, priceQ, iters⟩
    else do
      let xQ ← M.findCriticalPriceProgram A B aTot mTot
      let x : ℝ := (xQ : ℝ)
      let W := M.flowNetwork A B x
      let F ← FreeM.lift (.maxFlow W)
      let SStar := LinearFisherMarket.cutGoods A (maxMinCut W F .sink)
      let TStar := M.nbr B SStar
      let alloc' : I → G → ℝ := fun i g =>
        if g ∈ SStar ∧ i ∈ TStar then LinearFisherMarket.ofRealFlow F g i / x else alloc i g
      let priceQ' : G → ℚ := fun g => if g ∈ SStar then xQ else priceQ g
      M.uniformFisherLoop aTot mTot fuel (A \ SStar) (B \ TStar) alloc' priceQ' (iters + 1)

/-- Iterative market-clearing max-flow oracle program (step towards [TardosVazirani2007],
Section 1.8.1, Theorem 1.17, pp. 25-26, not its polynomial-time claim) for a simple bipartite
Fisher market with total supply `aTot` and total budget `mTot`. -/
noncomputable def uniformFisherProgram (M : UniformFisherMarket I G) (aTot mTot : ℕ) :
    FreeM (LinearFisherMarket.MaxFlowQuery I G) (UniformFisherResult I G) :=
  M.uniformFisherLoop aTot mTot (Fintype.card G) Finset.univ Finset.univ 0 0 0

/-- Loop invariant for `uniformFisherLoop` tracking settled goods/buyers and active subproblem
`(A, B)`. -/
private structure LoopInv (M : UniformFisherMarket I G) (aTot : ℕ)
    (A : Finset G) (B : Finset I) (alloc : I → G → ℝ) (priceQ : G → ℚ) (prevPrice : ℝ) : Prop where
  good_deg : ∀ g ∈ A, ∃ i ∈ B, M.desires i g
  buyer_deg : ∀ i ∈ B, ∃ g ∈ A, M.desires i g
  buyer_no_old : ∀ i ∈ B, ∀ g ∉ A, ¬ M.desires i g
  prev_lt : ∀ hA : A.Nonempty, prevPrice < M.minPrice A B hA
  alloc_nn : ∀ i g, 0 ≤ alloc i g
  alloc_zero_A : ∀ i, ∀ g ∈ A, alloc i g = 0
  alloc_zero_B : ∀ i ∈ B, ∀ g, alloc i g = 0
  settled_price : ∀ g ∉ A, 0 < (priceQ g : ℝ) ∧ (priceQ g : ℝ) ≤ prevPrice ∧ (priceQ g).den ≤ aTot
  settled_good : ∀ g ∉ A, ∑ i : I, alloc i g = M.supply g
  settled_buyer_exp : ∀ i ∉ B, ∑ g : G, (priceQ g : ℝ) * alloc i g = M.budget i
  settled_buyer_opt : ∀ i ∉ B, ∀ g : G, 0 < alloc i g →
    M.desires i g ∧ ∀ g' ∉ A, M.desires i g' → (priceQ g : ℝ) ≤ (priceQ g' : ℝ)

omit [DecidableEq I] [DecidableEq G] in
/-- With no active goods, `LoopInv` forces `B = ∅` and certifies that `(alloc, priceQ)` is a
rational market equilibrium. -/
private theorem loopInv_empty_spec {M : UniformFisherMarket I G} {aTot : ℕ} {B : Finset I}
    {alloc : I → G → ℝ} {priceQ : G → ℚ} {prevPrice : ℝ}
    (hnd_buyer : ∀ i : I, ∃ g : G, M.desires i g)
    (hnd_good : ∀ g : G, ∃ i : I, M.desires i g)
    (hinv : LoopInv M aTot ∅ B alloc priceQ prevPrice) :
    M.IsEquilibrium alloc (fun g => (priceQ g : ℝ)) ∧
      ∀ g : G, 0 < priceQ g ∧ (priceQ g).den ≤ aTot := by
  have hnotA : ∀ g : G, g ∉ (∅ : Finset G) := Finset.notMem_empty
  have hnotB : ∀ i : I, i ∉ B := fun i hi => by simpa using hinv.buyer_deg i hi
  exact ⟨(isEquilibrium_iff_cheapest hnd_buyer hnd_good).2
    ⟨fun g => (hinv.settled_price g (hnotA g)).1, hinv.alloc_nn,
      fun g => hinv.settled_good g (hnotA g),
      fun i => hinv.settled_buyer_exp i (hnotB i),
      fun i g hpos =>
        let ⟨hd, hc⟩ := hinv.settled_buyer_opt i (hnotB i) g hpos
        ⟨hd, fun g' hg' => hc g' (hnotA g') hg'⟩⟩,
    fun g => ⟨by exact_mod_cast (hinv.settled_price g (hnotA g)).1,
      (hinv.settled_price g (hnotA g)).2.2⟩⟩

/-- With no active goods the loop returns its state without querying the oracle. -/
private theorem uniformFisherLoop_empty (M : UniformFisherMarket I G) (aTot mTot fuel : ℕ)
    (B : Finset I) (alloc : I → G → ℝ) (priceQ : G → ℚ) (iters : ℕ) :
    M.uniformFisherLoop aTot mTot fuel ∅ B alloc priceQ iters = pure ⟨alloc, priceQ, iters⟩ := by
  cases fuel <;> simp [uniformFisherLoop]

private theorem uniformFisherLoop_spec {M : UniformFisherMarket I G}
    {m : I → ℕ} {a : G → ℕ}
    (hm : ∀ i, M.budget i = (m i : ℝ)) (ha : ∀ g, M.supply g = (a g : ℝ))
    (hm_pos : ∀ i, 0 < m i) (ha_pos : ∀ g, 0 < a g)
    {oracle : {ι : Type} → LinearFisherMarket.MaxFlowQuery I G ι → ι}
    (horacle : LinearFisherMarket.IsValidMaxFlowOracle oracle)
    (hnd_buyer : ∀ i : I, ∃ g : G, M.desires i g)
    (hnd_good : ∀ g : G, ∃ i : I, M.desires i g) :
    let aTot := ∑ g : G, a g
    let mTot := ∑ i : I, m i
    ∀ (fuel : ℕ) (A : Finset G) (B : Finset I) (alloc : I → G → ℝ) (priceQ : G → ℚ)
      (iters : ℕ) (prevPrice : ℝ),
      A.card ≤ fuel →
      LoopInv M aTot A B alloc priceQ prevPrice →
      let prog := M.uniformFisherLoop aTot mTot fuel A B alloc priceQ iters
      let res := prog.eval oracle
      M.IsEquilibrium res.alloc (fun g => (res.priceQ g : ℝ)) ∧
        (∀ g : G, 0 < res.priceQ g ∧ (res.priceQ g).den ≤ aTot) ∧
        res.iterations ≤ iters + A.card ∧
        prog.countQueries oracle ≤ A.card * (Nat.log 2 (aTot ^ 2 * mTot + 1) + 2) := by
  intro aTot mTot fuel
  have hsup {A : Finset G} : ∀ g ∈ A, 0 < M.supply g := fun g _ => by
    rw [ha g]; exact_mod_cast ha_pos g
  have hbud {B : Finset I} : ∀ i ∈ B, 0 < M.budget i := fun i _ => by
    rw [hm i]; exact_mod_cast hm_pos i
  induction fuel with
  | zero =>
    intro A B alloc priceQ iters prevPrice hcard hinv
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    obtain ⟨heq, hrat⟩ := loopInv_empty_spec hnd_buyer hnd_good hinv
    simp only [uniformFisherLoop_empty, FreeM.eval_pure, FreeM.countQueries_pure]
    exact ⟨heq, hrat, by omega, Nat.zero_le _⟩
  | succ k ih =>
    intro A B alloc priceQ iters prevPrice hcard hinv
    rcases A.eq_empty_or_nonempty with rfl | hA_ne
    · obtain ⟨heq, hrat⟩ := loopInv_empty_spec hnd_buyer hnd_good hinv
      simp only [uniformFisherLoop_empty, FreeM.eval_pure, FreeM.countQueries_pure]
      exact ⟨heq, hrat, by omega, Nat.zero_le _⟩
    obtain ⟨hxQ_eq, hxQ_den, hq_bs⟩ := findCriticalPriceProgram_spec hA_ne hm ha ha_pos horacle
    have hxStar_pos : 0 < M.minPrice A B hA_ne := minPrice_pos hA_ne hsup hbud hinv.good_deg
    obtain ⟨hF, hFmax⟩ := horacle _ (M.flowNetwork_nonneg hxStar_pos.le)
    beta_reduce at hF hFmax
    obtain ⟨hSStar_sub, hSStar_ne, -, -⟩ := maxTightSet_spec hA_ne hsup
    obtain ⟨hf_bip, -, -, -⟩ := LinearFisherMarket.isBipFlow_ofRealFlow hF
    obtain ⟨hsatG, hsatT, hcross, -⟩ := maxFlow_tightSet_spec hA_ne hsup hF hFmax
    have hdeg' := nonzero_degree_sdiff_maxTightSet hA_ne hsup hbud hinv.good_deg hinv.buyer_deg
    simp only [uniformFisherLoop, ite_eq_right hA_ne.ne_empty, FreeM.eval_bind,
      FreeM.countQueries_bind, FreeM.eval_lift, FreeM.countQueries_lift]
    set xQ := (M.findCriticalPriceProgram A B aTot mTot).eval oracle
    simp only [hxQ_eq, cutGoods_maxMinCut_eq_maxTightSet hA_ne hsup hF hFmax]
    set xStar := M.minPrice A B hA_ne
    set f := LinearFisherMarket.ofRealFlow (oracle (.maxFlow (M.flowNetwork A B xStar)))
    set SStar := M.maxTightSet A B hA_ne
    set TStar := M.nbr B SStar
    set alloc' : I → G → ℝ := fun i g => if g ∈ SStar ∧ i ∈ TStar then f g i / xStar else alloc i g
    set priceQ' : G → ℚ := fun g => if g ∈ SStar then xQ else priceQ g
    have hTStar_sub : TStar ⊆ B := M.nbr_subset B SStar
    have hnotA' : ∀ g ∉ A \ SStar, g ∉ SStar → g ∉ A := fun g h hS hA =>
      h (Finset.mem_sdiff.2 ⟨hA, hS⟩)
    have hnotB' : ∀ i ∉ B \ TStar, i ∉ TStar → i ∉ B := fun i h hT hB =>
      h (Finset.mem_sdiff.2 ⟨hB, hT⟩)
    -- the flow vanishes off its support, so it stays inside `S* × T*` on `S*` and on `T*`
    have hfS : ∀ g ∈ SStar, ∀ i ∉ TStar, f g i = 0 := fun g hg i hi =>
      hf_bip.eq_zero_of_not_support fun ⟨_, hiB, hd⟩ => hi (mem_nbr.2 ⟨hiB, g, hg, hd⟩)
    have hfT : ∀ i ∈ TStar, ∀ g ∉ SStar, f g i = 0 := fun i hi g hg => by
      by_cases hgA : g ∈ A
      · exact hcross g (Finset.mem_sdiff.2 ⟨hgA, hg⟩) i hi
      · exact hf_bip.eq_zero_of_not_support fun h => hgA h.1
    have hold : ∀ i g, ¬(g ∈ SStar ∧ i ∈ TStar) → alloc' i g = alloc i g :=
      fun _ _ h => ite_eq_right h
    have hnew : ∀ i g, g ∈ SStar ∨ i ∈ TStar → alloc' i g = f g i / xStar := by
      intro i g h
      by_cases h' : g ∈ SStar ∧ i ∈ TStar
      · exact ite_eq_left h'
      rw [hold i g h']
      rcases h with hg | hi
      · rw [hfS g hg i (h' ⟨hg, ·⟩), hinv.alloc_zero_A i g (hSStar_sub hg), zero_div]
      · rw [hfT i hi g (h' ⟨·, hi⟩), hinv.alloc_zero_B i (hTStar_sub hi) g, zero_div]
    have hpS : ∀ g ∈ SStar, priceQ' g = xQ := fun _ h => ite_eq_left h
    have hpO : ∀ g ∉ SStar, priceQ' g = priceQ g := fun _ h => ite_eq_right h
    have hinv' : LoopInv M aTot (A \ SStar) (B \ TStar) alloc' priceQ' xStar := by
      refine ⟨hdeg'.1, hdeg'.2, ?_, minPrice_lt_minPrice_sdiff hA_ne hsup, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_⟩
      · intro i hiB' g hg hdes
        obtain ⟨hiB, hiT⟩ := Finset.mem_sdiff.1 hiB'
        by_cases hgS : g ∈ SStar
        · exact hiT (mem_nbr.2 ⟨hiB, g, hgS, hdes⟩)
        · exact hinv.buyer_no_old i hiB g (hnotA' g hg hgS) hdes
      · intro i g
        by_cases h : g ∈ SStar ∧ i ∈ TStar
        · rw [hnew i g (.inl h.1)]
          exact div_nonneg (hf_bip.1 g i) hxStar_pos.le
        · rw [hold i g h]
          exact hinv.alloc_nn i g
      · intro i g hg
        rw [hold i g fun h => (Finset.mem_sdiff.1 hg).2 h.1]
        exact hinv.alloc_zero_A i g (Finset.mem_sdiff.1 hg).1
      · intro i hi g
        rw [hold i g fun h => (Finset.mem_sdiff.1 hi).2 h.2]
        exact hinv.alloc_zero_B i (Finset.mem_sdiff.1 hi).1 g
      · intro g hg
        by_cases hgS : g ∈ SStar
        · rw [hpS g hgS, hxQ_eq]
          exact ⟨hxStar_pos, le_rfl, hxQ_den⟩
        · rw [hpO g hgS]
          obtain ⟨hpos, hle, hden⟩ := hinv.settled_price g (hnotA' g hg hgS)
          exact ⟨hpos, hle.trans (hinv.prev_lt hA_ne).le, hden⟩
      · intro g hg
        by_cases hgS : g ∈ SStar
        · simp_rw [hnew _ g (.inl hgS)]
          rw [← Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ B)
            fun i _ hi => hf_bip.eq_zero_of_not_support fun h => hi h.2.1,
            hsatG g (hSStar_sub hgS), mul_div_cancel_left₀ _ hxStar_pos.ne']
        · simp_rw [hold _ g fun h => hgS h.1]
          exact hinv.settled_good g (hnotA' g hg hgS)
      · intro i hi
        by_cases hiT : i ∈ TStar
        · have hterm (g : G) : (priceQ' g : ℝ) * alloc' i g = if g ∈ SStar then f g i else 0 := by
            rw [hnew i g (.inr hiT)]
            split_ifs with hgS
            · rw [hpS g hgS, hxQ_eq, mul_div_cancel₀ _ hxStar_pos.ne']
            · rw [hfT i hiT g hgS, zero_div, mul_zero]
          simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
          exact hsatT i hiT
        · have hterm (g : G) : (priceQ' g : ℝ) * alloc' i g = (priceQ g : ℝ) * alloc i g := by
            rw [hold i g fun h => hiT h.2]
            by_cases hgS : g ∈ SStar
            · rw [hinv.alloc_zero_A i g (hSStar_sub hgS), mul_zero, mul_zero]
            · rw [hpO g hgS]
          simp_rw [hterm]
          exact hinv.settled_buyer_exp i (hnotB' i hi hiT)
      · intro i hi g hpos
        by_cases hiT : i ∈ TStar
        · rw [hnew i g (.inr hiT)] at hpos
          have hfpos := (div_pos_iff_of_pos_right hxStar_pos).1 hpos
          have hgS : g ∈ SStar := by_contra fun hgS => hfpos.ne' (hfT i hiT g hgS)
          refine ⟨(hf_bip.2.1 g i hfpos).2.2, fun g' hg' hdes => ?_⟩
          have hg'S : g' ∈ SStar := by_contra fun hg'S =>
            hinv.buyer_no_old i (hTStar_sub hiT) g' (hnotA' g' hg' hg'S) hdes
          rw [hpS g hgS, hpS g' hg'S]
        · rw [hold i g fun h => hiT h.2] at hpos
          have hgA : g ∉ A := fun hgA => hpos.ne' (hinv.alloc_zero_A i g hgA)
          obtain ⟨hdes, hcheap⟩ := hinv.settled_buyer_opt i (hnotB' i hi hiT) g hpos
          refine ⟨hdes, fun g' hg' hdes' => ?_⟩
          rw [hpO g fun hgS => hgA (hSStar_sub hgS)]
          by_cases hg'S : g' ∈ SStar
          · rw [hpS g' hg'S, hxQ_eq]
            exact (hinv.settled_price g hgA).2.1.trans (hinv.prev_lt hA_ne).le
          · rw [hpO g' hg'S]
            exact hcheap g' (hnotA' g' hg' hg'S) hdes'
    have hcard' := Finset.card_sdiff_add_card_eq_card hSStar_sub
    have hS_pos := Finset.card_pos.2 hSStar_ne
    obtain ⟨hih_eq, hih_rat, hih_iter, hih_q⟩ :=
      ih (A \ SStar) (B \ TStar) alloc' priceQ' (iters + 1) xStar (by omega) hinv'
    refine ⟨hih_eq, hih_rat, by omega, ?_⟩
    have hle : (A \ SStar).card + 1 ≤ A.card := by omega
    nlinarith [Nat.mul_le_mul_right (Nat.log 2 (aTot ^ 2 * mTot + 1) + 2) hle]

/-- Step towards Theorem 1.17 of [TardosVazirani2007] (Section 1.8.1, pp. 25-26), not its
polynomial-time claim: a bound on equilibrium correctness, price rationality, iteration count, and
max-flow oracle queries of one `Cslib.FreeM` program. For every non-degenerate simple bipartite
Fisher market with integer budgets `m : I → ℕ` and integer supplies `a : G → ℕ` (total supply
`aTot = ∑ g, a g` and total budget `mTot = ∑ i, m i`), evaluating `M.uniformFisherProgram aTot mTot`
against any valid max-flow oracle computes:
1. an exact market equilibrium `(res.alloc, fun g => (res.priceQ g : ℝ))`,
2. positive rational equilibrium prices with denominator at most `aTot`,
3. in at most `Fintype.card G` tight-set iterations, and
4. using at most `Fintype.card G * (Nat.log 2 (aTot² * mTot + 1) + 2)` max-flow oracle queries.

Only max-flow oracle queries are counted in `Cslib.FreeM`: noncomputable real equality in
`probeFeasible`, noncomputable residual-cut extraction via `maxMinCut`, and host arithmetic
(including the `O(log aTot)` Euclidean rational recovery `recoverRat`) are uncharged. A
machine-level Word-RAM or Turing-machine polynomial-time theorem remains open under #7789. -/
theorem uniformFisherProgram_spec {M : UniformFisherMarket I G}
    (hnd : M.IsNonDegenerate)
    {m : I → ℕ} {a : G → ℕ}
    (hm : ∀ i, M.budget i = (m i : ℝ)) (ha : ∀ g, M.supply g = (a g : ℝ))
    {oracle : {ι : Type} → LinearFisherMarket.MaxFlowQuery I G ι → ι}
    (horacle : LinearFisherMarket.IsValidMaxFlowOracle oracle) :
    let aTot := ∑ g : G, a g
    let mTot := ∑ i : I, m i
    let prog := M.uniformFisherProgram aTot mTot
    let res := prog.eval oracle
    M.IsEquilibrium res.alloc (fun g => (res.priceQ g : ℝ)) ∧
      (∀ g : G, 0 < res.priceQ g ∧ (res.priceQ g).den ≤ aTot) ∧
      res.iterations ≤ Fintype.card G ∧
      prog.countQueries oracle ≤ Fintype.card G * (Nat.log 2 (aTot ^ 2 * mTot + 1) + 2) := by
  intro aTot mTot prog res
  have hm_pos : ∀ i, 0 < m i := fun i => by exact_mod_cast hm i ▸ hnd.budget_pos i
  have ha_pos : ∀ g, 0 < a g := fun g => by exact_mod_cast ha g ▸ hnd.supply_pos g
  have hinv0 : LoopInv M aTot Finset.univ Finset.univ 0 0 0 := by
    refine ⟨fun g _ => let ⟨i, hi⟩ := hnd.good_has_buyer g; ⟨i, Finset.mem_univ i, hi⟩,
      fun i _ => let ⟨g, hg⟩ := hnd.buyer_has_good i; ⟨g, Finset.mem_univ g, hg⟩,
      fun _ _ g hg => absurd (Finset.mem_univ g) hg,
      fun hA => minPrice_pos hA (fun g _ => hnd.supply_pos g) (fun i _ => hnd.budget_pos i)
        (fun g _ => let ⟨i, hi⟩ := hnd.good_has_buyer g; ⟨i, Finset.mem_univ i, hi⟩),
      fun _ _ => le_rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun g hg => absurd (Finset.mem_univ g) hg,
      fun g hg => absurd (Finset.mem_univ g) hg,
      fun i hi => absurd (Finset.mem_univ i) hi,
      fun i hi => absurd (Finset.mem_univ i) hi⟩
  have hspec := uniformFisherLoop_spec hm ha hm_pos ha_pos horacle
    hnd.buyer_has_good hnd.good_has_buyer (Fintype.card G) Finset.univ Finset.univ 0 0 0 0
    (by simp) hinv0
  simpa [prog, res, uniformFisherProgram, Finset.card_univ, zero_add] using hspec

end Algorithm

end UniformFisherMarket

end Cslib.GameTheory.Market
