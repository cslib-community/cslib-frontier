/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth market-clearing mechanisms and optimality of proportional sharing

In Section 21.3 of [Johari2007] (see also [JohariTsitsiklis2009]), a **smooth
market-clearing mechanism** is parameterized by a differentiable demand function
`D : (0, ∞) × [0, ∞) → [0, ∞)` such that for every capacity `C > 0`, user count `R ≥ 2`, and
nonzero bid profile `θ ∈ [0, ∞)^R`, there is a unique market-clearing price `p = p_D(θ) > 0`
satisfying `∑_r D(p, θ_r) = C`. Each user `r` receives `D(p, θ_r)` and pays `p · D(p, θ_r)`.

The class `𝒟` (`IsRegularMarketClearing`, [Johari2007], Definition 21.8) consists of smooth
market-clearing mechanisms whose price-anticipating payoffs are concave for all admissible
utilities (`IsAdmissibleUtility`) and whose demand functions cover `[0, ∞)` at every positive
price. Without assuming proportional sharing in advance, the Johari–Tsitsiklis characterization
theorem ([Johari2007], Theorem 21.10; [JohariTsitsiklis2009]) proves:

1. Every mechanism `D ∈ 𝒟` admits a price-taking competitive equilibrium, and every competitive
   equilibrium solves `SYSTEM` (`IsMarketCompetitiveEquilibrium.isSocialOptimum`,
   `IsRegularMarketClearing.exists_isMarketCompetitiveEquilibrium`).
2. Every mechanism `D ∈ 𝒟` has the separable form `D(p, θ) = θ / B(p)` for a concave, strictly
   increasing, differentiable bijection `B : (0, ∞) → (0, ∞)`
   (`IsRegularMarketClearing.exists_priceScale`), so at market clearing every mechanism in `𝒟`
   allocates proportionally to bids (`IsRegularMarketClearing.marketAllocation_eq_kellyAllocation`).
3. Every mechanism `D ∈ 𝒟` has a unique price-anticipating Nash equilibrium on every admissible
   utility instance with `|ι| ≥ 2` (`IsRegularMarketClearing.existsUnique_isMarketNashEquilibrium`),
   its worst-case Nash efficiency ratio satisfies `efficiencyRatio D ≤ 3 / 4`
   (`IsRegularMarketClearing.efficiencyRatio_le_three_fourths`), and equality
   `efficiencyRatio D = 3 / 4` holds if and only if `D(p, θ) = Δ * θ / p` for some `Δ > 0`, i.e.,
   Kelly's proportional sharing mechanism up to positive scalar rescaling
   (`IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_iff`).

For the power-elasticity family `D_c(p, θ) = θ * p ^ (-1 / c)` (`c ≥ 1`, [Johari2007],
Example 21.9 and Exercises 21.1–21.2), we prove `D_c ∈ 𝒟`
(`isRegularMarketClearing_powerElasticity`) and show that its exact worst-case efficiency ratio is
`elasticityEfficiencyBound c = (2 * √c + 1) / (√c + 1) ^ 2` (`efficiencyRatio_powerElasticity`),
which is strictly decreasing on `[1, ∞)` from `3 / 4` at `c = 1`.

## Main definitions

* `Cslib.GameTheory.IsSmoothMarketClearing`: smooth market-clearing demand function `D(p, θ)`
  ([Johari2007], Definition 21.5).
* `Cslib.GameTheory.clearingPrice`, `Cslib.GameTheory.marketAllocation`,
  `Cslib.GameTheory.marketPayoff`: unique market-clearing price `p_D(θ)`, resulting allocation,
  and quasilinear payoff.
* `Cslib.GameTheory.IsMarketCompetitiveEquilibrium`: price-taking competitive equilibrium under `D`
  ([Johari2007], Definition 21.6).
* `Cslib.GameTheory.IsMarketNashEquilibrium`: price-anticipating Nash equilibrium under `D`
  ([Johari2007], Definition 21.7).
* `Cslib.GameTheory.IsRegularMarketClearing`: the mechanism class `𝒟` ([Johari2007],
  Definition 21.8).
* `Cslib.GameTheory.efficiencyRatio`: worst-case Nash-to-optimum aggregate welfare ratio `ρ(D)`
  ([Johari2007], §21.3, p. 554).
* `Cslib.GameTheory.powerElasticityMechanism`: power-elasticity demand family `θ * p ^ (-1 / c)`
  ([Johari2007], Example 21.9).
* `Cslib.GameTheory.elasticityEfficiencyBound`: worst-case efficiency function
  `G(c) = (2 * √c + 1) / (√c + 1) ^ 2` ([Johari2007], Eq. (21.38) and Figure 21.1).

## Main results

* `Cslib.GameTheory.IsMarketCompetitiveEquilibrium.isSocialOptimum`: every competitive equilibrium
  of a surjective smooth market-clearing mechanism solves `SYSTEM` ([Johari2007], Theorem 21.10(i)).
* `Cslib.GameTheory.IsRegularMarketClearing.exists_isMarketCompetitiveEquilibrium`: existence and
  welfare optimality of a competitive equilibrium for every `D ∈ 𝒟` ([Johari2007],
  Theorem 21.10(i)).
* `Cslib.GameTheory.IsRegularMarketClearing.exists_priceScale`: characterization
  `D(p, θ) = θ / B(p)` with `B : (0, ∞) → (0, ∞)` concave, strictly increasing, differentiable,
  and bijective ([Johari2007], Theorem 21.10(ii); [JohariTsitsiklis2009]).
* `Cslib.GameTheory.IsRegularMarketClearing.marketAllocation_eq_kellyAllocation`: every mechanism
  in `𝒟` allocates proportionally to bids at market clearing ([Johari2007], Eq. (21.29)).
* `Cslib.GameTheory.IsRegularMarketClearing.existsUnique_isMarketNashEquilibrium`: existence and
  uniqueness of the price-anticipating Nash equilibrium for every `D ∈ 𝒟` ([Johari2007],
  Theorem 21.10, Step 6).
* `Cslib.GameTheory.IsRegularMarketClearing.efficiencyRatio_le_three_fourths`: every `D ∈ 𝒟` has
  worst-case efficiency ratio at most `3 / 4` ([Johari2007], Theorem 21.10(iii)).
* `Cslib.GameTheory.IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_iff`: equality
  `efficiencyRatio D = 3 / 4` holds iff `D(p, θ) = Δ * θ / p` for some `Δ > 0` ([Johari2007],
  Theorem 21.10(iii); [JohariTsitsiklis2009]).
* `Cslib.GameTheory.IsRegularMarketClearing.le_efficiencyRatio`,
  `Cslib.GameTheory.IsRegularMarketClearing.exists_nash_welfare_ratio_lt`: lower-bound and
  upper-witness interface for `efficiencyRatio`.
* `Cslib.GameTheory.isSmoothMarketClearing_powerElasticity`,
  `Cslib.GameTheory.isRegularMarketClearing_powerElasticity`,
  `Cslib.GameTheory.clearingPrice_powerElasticity`: smoothness for `c > 0`, membership in `𝒟` for
  `c ≥ 1`, and clearing price of `θ * p ^ (-1 / c)` ([Johari2007], Example 21.9, pp. 553–554).
* `Cslib.GameTheory.isMarketNashEquilibrium_powerElasticity_iff_kkt`: explicit first-order Nash
  equilibrium conditions (21.31)–(21.32) for `powerElasticityMechanism c` ([Johari2007],
  Exercise 21.1(a), p. 567).
* `Cslib.GameTheory.elasticityEfficiencyBound_strictAntiOn`,
  `Cslib.GameTheory.elasticityEfficiencyBound_eq_of_one_lt`: strict decrease and Eq. (21.38) form
  of `G(c)` on `[1, ∞)` ([Johari2007], p. 558).
* `Cslib.GameTheory.pointwise_powerElasticity_bound`,
  `Cslib.GameTheory.IsMarketNashEquilibrium.elasticityEfficiencyBound_mul_welfare_le`,
  `Cslib.GameTheory.efficiencyRatio_powerElasticity`: pointwise efficiency inequality and exact
  worst-case efficiency `ρ(D_c) = G(c)` of `D_c(p, θ) = θ * p ^ (-1 / c)` for `c ≥ 1`
  ([Johari2007], Exercises 21.1–21.2, pp. 567–568).

## References

* [Johari2007]
* [JohariTsitsiklis2009]
-/

public section

open Filter Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Smooth market-clearing mechanisms and equilibria (Definitions 21.5–21.8) -/

/-- A **smooth market-clearing mechanism** ([Johari2007], §21.3, Definition 21.5) is a nonnegative
demand function `D : ℝ → ℝ → ℝ`, differentiable on `(0, ∞) × [0, ∞)`, such that for every user
count `R ≥ 2`, positive capacity `C > 0`, and nonzero nonnegative bid vector `θ : Fin R → ℝ`,
there exists a unique price `p > 0` clearing the market `∑ r, D p (θ r) = C`. -/
structure IsSmoothMarketClearing (D : ℝ → ℝ → ℝ) : Prop where
  /-- Joint differentiability of `(p, θ) ↦ D p θ` on `(0, ∞) × [0, ∞)`. -/
  differentiableOn : DifferentiableOn ℝ (Function.uncurry D) (Ioi 0 ×ˢ Ici 0)
  /-- Nonnegativity of demand on `(0, ∞) × [0, ∞)`. -/
  nonneg : ∀ p, 0 < p → ∀ θ, 0 ≤ θ → 0 ≤ D p θ
  /-- Existence and uniqueness of a positive market-clearing price for every `R ≥ 2`, `C > 0`, and
  nonzero `θ ≥ 0`. -/
  existsUnique_clearingPrice : ∀ (R : ℕ), 2 ≤ R → ∀ C, 0 < C → ∀ θ : Fin R → ℝ,
    (∀ r, 0 ≤ θ r) → (∃ r, θ r ≠ 0) → ∃! p, 0 < p ∧ ∑ r, D p (θ r) = C

open scoped Classical in
/-- The market-clearing price `p_D(θ)` solving `∑ i, D p (θ i) = C` with `p > 0` when such a price
exists, and `0` otherwise ([Johari2007], §21.3, Definition 21.5). -/
noncomputable def clearingPrice {ι : Type*} [Fintype ι] (D : ℝ → ℝ → ℝ) (C : ℝ) (θ : ι → ℝ) : ℝ :=
  if h : ∃ p, 0 < p ∧ ∑ i, D p (θ i) = C then Classical.choose h else 0

/-- Resource allocation `D(p_D(θ), θ_i)` assigned to user `i` at the market-clearing price
`clearingPrice D C θ` ([Johari2007], §21.3). -/
noncomputable def marketAllocation {ι : Type*} [Fintype ι] (D : ℝ → ℝ → ℝ) (C : ℝ)
    (θ : ι → ℝ) (i : ι) : ℝ :=
  D (clearingPrice D C θ) (θ i)

@[simp]
theorem marketAllocation_apply {ι : Type*} [Fintype ι] (D : ℝ → ℝ → ℝ) (C : ℝ)
    (θ : ι → ℝ) (i : ι) :
    marketAllocation D C θ i = D (clearingPrice D C θ) (θ i) := by
  unfold marketAllocation; rfl

/-- Finite quasilinear payoff `U_i(D(p_D(θ), θ_i)) - p_D(θ) D(p_D(θ), θ_i)` of user `i` at a
nonzero strategy profile `θ` ([Johari2007], §21.3, Eq. (21.27)). -/
noncomputable def marketPayoff {ι : Type*} [Fintype ι] (D : ℝ → ℝ → ℝ) (G : KellyGame ι)
    (θ : ι → ℝ) (i : ι) : ℝ :=
  G.utility i (marketAllocation D G.capacity θ i) -
    clearingPrice D G.capacity θ * marketAllocation D G.capacity θ i

@[simp]
theorem marketPayoff_apply {ι : Type*} [Fintype ι] (D : ℝ → ℝ → ℝ) (G : KellyGame ι)
    (θ : ι → ℝ) (i : ι) :
    marketPayoff D G θ i =
      G.utility i (marketAllocation D G.capacity θ i) -
        clearingPrice D G.capacity θ * marketAllocation D G.capacity θ i := by
  unfold marketPayoff; rfl

/-- A **competitive equilibrium** of a smooth market-clearing mechanism `D` on `G` ([Johari2007],
§21.3, Definition 21.6) is a nonzero nonnegative bid vector `θ` such that, taking the clearing
price `μ = clearingPrice D G.capacity θ` as fixed, each user `i` maximizes
`U_i(D(μ, t)) - μ D(μ, t)` over `t ≥ 0` at `t = θ_i`. -/
structure IsMarketCompetitiveEquilibrium {ι : Type*} [Fintype ι] (D : ℝ → ℝ → ℝ)
    (G : KellyGame ι) (θ : ι → ℝ) : Prop where
  /-- Bids are nonnegative. -/
  nonneg : ∀ i, 0 ≤ θ i
  /-- At least one bid is nonzero, so the market-clearing price is defined. -/
  exists_ne_zero : ∃ i, θ i ≠ 0
  /-- Each user maximizes its price-taking payoff given `μ = clearingPrice D G.capacity θ`. -/
  best_response : ∀ i (t : ℝ), 0 ≤ t →
    G.utility i (D (clearingPrice D G.capacity θ) t) -
      clearingPrice D G.capacity θ * D (clearingPrice D G.capacity θ) t ≤
    G.utility i (D (clearingPrice D G.capacity θ) (θ i)) -
      clearingPrice D G.capacity θ * D (clearingPrice D G.capacity θ) (θ i)

/-- A **price-anticipating Nash equilibrium** of a smooth market-clearing mechanism `D` on `G`
([Johari2007], §21.3, Definition 21.7) is a nonzero nonnegative bid vector `θ` such that no user
`i` can strictly increase its payoff by deviating to any `t ≥ 0`. Under Eq. (21.27) of
[Johari2007], a deviation that yields the composite zero vector `Function.update θ i t = 0` gives
payoff `-∞`, which never improves on the finite equilibrium payoff `marketPayoff D G θ i`. -/
structure IsMarketNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ℝ → ℝ → ℝ)
    (G : KellyGame ι) (θ : ι → ℝ) : Prop where
  /-- Bids are nonnegative. -/
  nonneg : ∀ i, 0 ≤ θ i
  /-- At least one bid is nonzero. -/
  exists_ne_zero : ∃ i, θ i ≠ 0
  /-- No unilateral deviation yielding a nonzero composite profile increases user `i`'s payoff
  (deviations to the composite zero profile have payoff `-∞` in Eq. (21.27)). -/
  best_response : ∀ i (t : ℝ), 0 ≤ t → (∃ j, Function.update θ i t j ≠ 0) →
    marketPayoff D G (Function.update θ i t) i ≤ marketPayoff D G θ i

/-- Equivalence of `IsMarketNashEquilibrium`'s `best_response` condition with the `WithBot ℝ`
formulation assigning `⊥` (`-∞`) to the composite zero profile ([Johari2007], Eq. (21.27)). -/
theorem isMarketNashEquilibrium_iff_withBot {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidablePred fun f : ι → ℝ => ∀ j, f j = 0]
    {D : ℝ → ℝ → ℝ} {G : KellyGame ι} {θ : ι → ℝ} :
    IsMarketNashEquilibrium D G θ ↔
      (∀ i, 0 ≤ θ i) ∧ (∃ i, θ i ≠ 0) ∧
        ∀ i (t : ℝ), 0 ≤ t →
          (if ∀ j, Function.update θ i t j = 0 then (⊥ : WithBot ℝ)
            else ↑(marketPayoff D G (Function.update θ i t) i)) ≤ ↑(marketPayoff D G θ i) := by
  refine ⟨fun h => ⟨h.nonneg, h.exists_ne_zero, fun i t ht => ?_⟩,
    fun ⟨h0, hne, hbr⟩ => ⟨h0, hne, fun i t ht hnz => ?_⟩⟩
  · split_ifs with hall
    · exact bot_le
    · push Not at hall
      exact WithBot.coe_le_coe.mpr (h.best_response i t ht hall)
  · have h := hbr i t ht
    obtain ⟨j, hj⟩ := hnz
    have hnot : ¬ ∀ k, Function.update θ i t k = 0 := fun hall => hj (hall j)
    split_ifs at h
    exact WithBot.coe_le_coe.mp h

/-- The class `𝒟` of **regular smooth market-clearing mechanisms** ([Johari2007], §21.3,
Definition 21.8; [JohariTsitsiklis2009]):
1. `D` is a smooth market-clearing mechanism (`IsSmoothMarketClearing D`, which includes
   nonnegativity `D(p, θ) ≥ 0`, Condition (iv)).
2. For every `R ≥ 2`, `C > 0`, admissible utility `u`, user `r`, and nonnegative `θ`, user `r`'s
   price-anticipating payoff is concave on `(0, ∞)` when `θ_{-r} = 0` and on `[0, ∞)` when
   `θ_{-r} ≠ 0`.
3. For every `p > 0` and desired allocation `d ≥ 0`, there exists a strategy `θ ≥ 0` achieving
   `D(p, θ) = d` (correcting the printed `θ > 0` typo at `d = 0` in [Johari2007], p. 553, which
   would exclude `D(p, θ) = θ p^{-1/c}` of Example 21.9 and `D(p, θ) = θ / B(p)` of
   Theorem 21.10(ii) and render `𝒟` empty). -/
structure IsRegularMarketClearing (D : ℝ → ℝ → ℝ) : Prop where
  /-- Condition (i) and (iv): `D` is a nonnegative smooth market-clearing mechanism. -/
  smooth : IsSmoothMarketClearing D
  /-- Condition (ii) when `θ_{-r} = 0`: price-anticipating payoff is concave on `(0, ∞)`. -/
  concaveOn_payoff_pos : ∀ (R : ℕ), 2 ≤ R → ∀ C, 0 < C → ∀ u, IsAdmissibleUtility u →
    ∀ (r : Fin R) (θ : Fin R → ℝ), (∀ s, s ≠ r → θ s = 0) →
      ConcaveOn ℝ (Ioi 0)
        (fun t => marketPayoff D ⟨C, fun _ => u⟩ (Function.update θ r t) r)
  /-- Condition (ii) when `θ_{-r} ≠ 0`: price-anticipating payoff is concave on `[0, ∞)`. -/
  concaveOn_payoff_nonneg : ∀ (R : ℕ), 2 ≤ R → ∀ C, 0 < C → ∀ u, IsAdmissibleUtility u →
    ∀ (r : Fin R) (θ : Fin R → ℝ), (∀ s, 0 ≤ θ s) → (∃ s, s ≠ r ∧ θ s ≠ 0) →
      ConcaveOn ℝ (Ici 0)
        (fun t => marketPayoff D ⟨C, fun _ => u⟩ (Function.update θ r t) r)
  /-- Condition (iii): at every positive price `p > 0`, every nonnegative demand `d ≥ 0` is
  attained by some strategy `θ ≥ 0`. -/
  surjective_demand : ∀ p, 0 < p → ∀ d, 0 ≤ d → ∃ θ, 0 ≤ θ ∧ D p θ = d

/-- Worst-case Nash-to-optimum aggregate welfare ratio `ρ(D)` of a market-clearing mechanism `D`
over all finite instances with `R ≥ 2` users, positive capacity `C > 0`, and nonnegative
admissible utilities (`IsAdmissibleUtility` with `U_r(0) ≥ 0`, [Johari2007], §21.3, p. 554). On
`IsRegularMarketClearing`, every such instance admits a unique Nash equilibrium, so the source's
`-∞` convention when an instance lacks a Nash equilibrium never triggers. -/
noncomputable def efficiencyRatio (D : ℝ → ℝ → ℝ) : ℝ :=
  sInf { ρ : ℝ | ∃ (R : ℕ) (_ : 2 ≤ R) (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
    0 < G.capacity ∧
    (∀ r, IsAdmissibleUtility (G.utility r)) ∧
    (∀ r, 0 ≤ G.utility r 0) ∧
    G.IsSocialOptimum d ∧
    IsMarketNashEquilibrium D G θ ∧
    ρ = G.welfare (marketAllocation D G.capacity θ) / G.welfare d }

/-- The power-elasticity market-clearing mechanism `D(p, θ) = θ * p ^ (-1 / c)` ([Johari2007],
§21.3, Example 21.9). At `c = 1` this recovers Kelly's proportional sharing demand `θ / p`. -/
noncomputable def powerElasticityMechanism (c p θ : ℝ) : ℝ :=
  θ * p ^ (-1 / c)

@[simp]
theorem powerElasticityMechanism_apply (c p θ : ℝ) :
    powerElasticityMechanism c p θ = θ * p ^ (-1 / c) := by
  unfold powerElasticityMechanism; rfl

/-- The Johari–Tsitsiklis worst-case efficiency function `G(c) = (2 * √c + 1) / (√c + 1) ^ 2` for
inverse demand elasticity `c ≥ 1` ([Johari2007], §21.3, Eq. (21.38) and Figure 21.1). -/
noncomputable def elasticityEfficiencyBound (c : ℝ) : ℝ :=
  (2 * Real.sqrt c + 1) / (Real.sqrt c + 1) ^ 2

theorem elasticityEfficiencyBound_def (c : ℝ) :
    elasticityEfficiencyBound c = (2 * Real.sqrt c + 1) / (Real.sqrt c + 1) ^ 2 := by
  unfold elasticityEfficiencyBound; rfl

/-! ### Basic properties of `IsSmoothMarketClearing` and `clearingPrice` -/

namespace IsSmoothMarketClearing

variable {D : ℝ → ℝ → ℝ}

/-- Transport of unique market-clearing price existence from `Fin R` to any `[Fintype ι]` with
`2 ≤ Fintype.card ι`. -/
theorem existsUnique_clearingPrice_fintype {ι : Type*} [Fintype ι] (hD : IsSmoothMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    ∃! p, 0 < p ∧ ∑ i, D p (θ i) = C := by
  set e := Fintype.equivFin ι
  obtain ⟨i₀, hi₀⟩ := hne
  have hfin := hD.existsUnique_clearingPrice (Fintype.card ι) hcard C hC (θ ∘ e.symm)
    (fun r => hθ (e.symm r)) ⟨e i₀, by simp [hi₀]⟩
  have hsum_eq : ∀ p, (∑ r, D p ((θ ∘ e.symm) r)) = ∑ i, D p (θ i) := fun p =>
    e.symm.sum_comp (fun i => D p (θ i))
  simpa only [hsum_eq] using hfin

theorem clearingPrice_spec {ι : Type*} [Fintype ι] (hD : IsSmoothMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    0 < clearingPrice D C θ ∧ ∑ i, D (clearingPrice D C θ) (θ i) = C := by
  obtain ⟨p, hp, _⟩ := hD.existsUnique_clearingPrice_fintype hcard hC hθ hne
  have hex : ∃ q, 0 < q ∧ ∑ i, D q (θ i) = C := ⟨p, hp⟩
  unfold clearingPrice
  split_ifs
  exact Classical.choose_spec hex

theorem clearingPrice_pos {ι : Type*} [Fintype ι] (hD : IsSmoothMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    0 < clearingPrice D C θ :=
  (hD.clearingPrice_spec hcard hC hθ hne).1

theorem sum_marketAllocation_eq {ι : Type*} [Fintype ι] (hD : IsSmoothMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    ∑ i, marketAllocation D C θ i = C := by
  simpa only [marketAllocation_apply] using (hD.clearingPrice_spec hcard hC hθ hne).2

theorem clearingPrice_eq_iff {ι : Type*} [Fintype ι] (hD : IsSmoothMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) {p : ℝ} :
    clearingPrice D C θ = p ↔ 0 < p ∧ ∑ i, D p (θ i) = C := by
  obtain ⟨q, _, huniq⟩ := hD.existsUnique_clearingPrice_fintype hcard hC hθ hne
  have hspec := hD.clearingPrice_spec hcard hC hθ hne
  constructor
  · rintro rfl; exact hspec
  · intro hp; exact (huniq _ hspec).trans (huniq _ hp).symm

theorem isFeasibleAllocation_marketAllocation {ι : Type*} [Fintype ι]
    (hD : IsSmoothMarketClearing D) (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι}
    (hC : 0 < G.capacity) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    G.IsFeasibleAllocation (marketAllocation D G.capacity θ) :=
  ⟨fun i => by
      rw [marketAllocation_apply]
      exact hD.nonneg _ (hD.clearingPrice_pos hcard hC hθ hne) _ (hθ i),
    (hD.sum_marketAllocation_eq hcard hC hθ hne).le⟩

theorem continuousOn_price (hD : IsSmoothMarketClearing D) {θ : ℝ} (hθ : 0 ≤ θ) :
    ContinuousOn (fun p => D p θ) (Ioi 0) := by
  have hmaps : MapsTo (fun p : ℝ => (p, θ)) (Ioi 0) (Ioi 0 ×ˢ Ici 0) :=
    fun p hp => ⟨hp, hθ⟩
  exact hD.differentiableOn.continuousOn.comp (Continuous.prodMk_left θ).continuousOn hmaps

theorem differentiableAt_price_of_pos (hD : IsSmoothMarketClearing D) {p θ : ℝ}
    (hp : 0 < p) (hθ : 0 < θ) :
    DifferentiableAt ℝ (fun q => D q θ) p := by
  have hmem : Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ) ∈ 𝓝 (p, θ) :=
    prod_mem_nhds (Ioi_mem_nhds hp) (Ici_mem_nhds hθ)
  have hdiff : DifferentiableAt ℝ (Function.uncurry D) (p, θ) :=
    (hD.differentiableOn (p, θ) ⟨hp, hθ.le⟩).differentiableAt hmem
  have hpair : DifferentiableAt ℝ (fun q : ℝ => (q, θ)) p :=
    differentiableAt_id.prodMk (differentiableAt_const θ)
  exact hdiff.comp p hpair

end IsSmoothMarketClearing

/-! ### Competitive equilibrium optimality (Theorem 21.10(i), first half) -/

/-- **First Welfare Theorem for smooth market-clearing mechanisms** ([Johari2007], §21.3,
Theorem 21.10(i)): for any smooth market-clearing mechanism `D` whose demand covers `[0, ∞)` at
every positive price, every competitive equilibrium `θ` induces an optimal solution to `SYSTEM`. -/
theorem IsMarketCompetitiveEquilibrium.isSocialOptimum {ι : Type*} [Fintype ι]
    {D : ℝ → ℝ → ℝ} {G : KellyGame ι} {θ : ι → ℝ}
    (hce : IsMarketCompetitiveEquilibrium D G θ) (hD : IsSmoothMarketClearing D)
    (hsurj : ∀ p, 0 < p → ∀ d, 0 ≤ d → ∃ t, 0 ≤ t ∧ D p t = d)
    (hcard : 2 ≤ Fintype.card ι) (hC : 0 < G.capacity) :
    G.IsSocialOptimum (marketAllocation D G.capacity θ) := by
  set μ := clearingPrice D G.capacity θ
  have hμ : 0 < μ := hD.clearingPrice_pos hcard hC hce.nonneg hce.exists_ne_zero
  have hsum_d : ∑ i, marketAllocation D G.capacity θ i = G.capacity :=
    hD.sum_marketAllocation_eq hcard hC hce.nonneg hce.exists_ne_zero
  refine ⟨hD.isFeasibleAllocation_marketAllocation hcard hC hce.nonneg hce.exists_ne_zero,
    fun x hx => ?_⟩
  have hterm : ∀ i, G.utility i (x i) - μ * x i ≤
      G.utility i (marketAllocation D G.capacity θ i) -
        μ * marketAllocation D G.capacity θ i := fun i => by
    obtain ⟨t, ht0, hdt⟩ := hsurj μ hμ (x i) (hx.1 i)
    simpa only [marketAllocation_apply, hdt, μ] using hce.best_response i t ht0
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_d] at hsum
  have hcap : μ * ∑ i, x i ≤ μ * G.capacity := mul_le_mul_of_nonneg_left hx.2 hμ.le
  change ∑ i, G.utility i (x i) ≤ ∑ i, G.utility i (marketAllocation D G.capacity θ i)
  linarith

/-! ### Steps 1–5 of Theorem 21.10: functional form `D(p, θ) = θ / B(p)` -/

section FunctionalForm

private theorem sum_pos_of_nonneg_exists_ne_zero {ι : Type*} [Fintype ι] {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) : 0 < ∑ i, θ i := by
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ => hθ i) ⟨i₀, Finset.mem_univ _, (hθ i₀).lt_of_ne' hi₀⟩

private theorem update_nonneg_and_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {θ : ι → ℝ} (hθ : ∀ j, 0 ≤ θ j) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    (∀ j, 0 ≤ Function.update θ i t j) ∧
      ∑ j, Function.update θ i t j = t + ∑ j ∈ Finset.univ.erase i, θ j := by
  refine ⟨fun j => by by_cases hj : j = i <;> simp [hj, ht, hθ], ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg (t + ·) (Finset.sum_congr rfl fun j hj =>
    Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)

private theorem concaveOn_of_tendsto {s : Set ℝ} (hs : Convex ℝ s) {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hconc : ∀ n, ConcaveOn ℝ s (F n)) (hlim : ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ConcaveOn ℝ s f :=
  ⟨hs, fun x hx y hy a b ha hb hab =>
    le_of_tendsto_of_tendsto
      (((hlim x hx).const_smul a).add ((hlim y hy).const_smul b))
      (hlim _ (hs hx hy ha hb hab))
      (Eventually.of_forall fun n => (hconc n).2 hx hy ha hb hab)⟩

/-- Step 1 of Theorem 21.10 ([Johari2007], p. 555): every mechanism `D ∈ 𝒟` yields concave
price-taking payoffs `t ↦ u (D μ t) - μ * D μ t` on `[0, ∞)`. -/
private theorem IsRegularMarketClearing.concaveOn_priceTaking {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {μ : ℝ} (hμ : 0 < μ) {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility u) :
    ConcaveOn ℝ (Ici 0) (fun t => u (D μ t) - μ * D μ t) := by
  have ha_pos : 0 < D μ 0 + 1 := by linarith [hD.smooth.nonneg μ hμ 0 le_rfl]
  obtain ⟨θStar, hθStar0, hDStar⟩ := hD.surjective_demand μ hμ (D μ 0 + 1) ha_pos.le
  have hθStar_pos : 0 < θStar := hθStar0.lt_of_ne fun h0 => by rw [← h0] at hDStar; linarith
  set g : ℝ → ℝ := fun p => D p θStar
  have hgμ_pos : 0 < g μ := by dsimp only [g]; rw [hDStar]; exact ha_pos
  have hg_cont : ContinuousOn g (Ioi 0) := hD.smooth.continuousOn_price hθStar0
  have hnhds : {p : ℝ | 0 < p ∧ 0 < g p} ∈ 𝓝 μ :=
    Filter.inter_mem (Ioi_mem_nhds hμ)
      ((hg_cont.continuousAt (Ioi_mem_nhds hμ)).preimage_mem_nhds (Ioi_mem_nhds hgμ_pos))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  set δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hIcc_pos : ∀ p ∈ Icc (μ - δ) (μ + δ), 0 < p ∧ 0 < g p := fun p hp =>
    hr_ball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [δ] at hp; constructor <;> linarith [hp.1, hp.2])
  have hg_inj : InjOn g (Icc (μ - δ) (μ + δ)) := fun p₁ hp₁ p₂ hp₂ heq =>
    (hD.smooth.existsUnique_clearingPrice 2 le_rfl (2 * g p₁) (by linarith [(hIcc_pos p₁ hp₁).2])
      (fun _ => θStar) (fun _ => hθStar0) ⟨0, hθStar_pos.ne'⟩).unique
      ⟨(hIcc_pos p₁ hp₁).1, by simp only [Fin.sum_univ_two, g]; ring⟩
      ⟨(hIcc_pos p₂ hp₂).1, by
        simp only [Fin.sum_univ_two]; change g p₂ + g p₂ = 2 * g p₁; linarith⟩
  have hg_mono : StrictMonoOn g (Icc (μ - δ) (μ + δ)) ∨ StrictAntiOn g (Icc (μ - δ) (μ + δ)) :=
    (hg_cont.mono fun p hp => (hIcc_pos p hp).1).strictMonoOn_of_injOn_Icc' (by linarith) hg_inj
  set bg : ∀ n : ℕ, Fin (n + 2) → ℝ := fun _ _ => θStar
  set Cseq : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) * g μ
  have hCseq_pos : ∀ n, 0 < Cseq n := fun n => mul_pos (by positivity) hgμ_pos
  have hconc_n : ∀ n : ℕ, ConcaveOn ℝ (Ici 0)
      (fun t => marketPayoff D ⟨Cseq n, fun _ => u⟩ (Function.update (bg n) 0 t) 0) := fun n =>
    hD.concaveOn_payoff_nonneg (n + 2) (by omega) (Cseq n) (hCseq_pos n) u hu 0 (bg n)
      (fun _ => hθStar0) ⟨Fin.succ 0, Fin.succ_ne_zero 0, hθStar_pos.ne'⟩
  refine concaveOn_of_tendsto (convex_Ici 0) hconc_n fun t (ht0 : 0 ≤ t) => ?_
  set pseq : ℕ → ℝ := fun n => clearingPrice D (Cseq n) (Function.update (bg n) 0 t)
  have hupd0 : ∀ n i, 0 ≤ Function.update (bg n) 0 t i := fun n =>
    (update_nonneg_and_sum (fun _ => hθStar0) 0 ht0).1
  have hupd_ne : ∀ n, ∃ i, Function.update (bg n) 0 t i ≠ 0 := fun n =>
    ⟨Fin.succ 0, by simp [bg, hθStar_pos.ne']⟩
  have hsum_upd : ∀ n p, ∑ r : Fin (n + 2), D p (Function.update (bg n) 0 t r) =
      D p t + ((n + 1 : ℕ) : ℝ) * g p := fun n p => by
    rw [Fin.sum_univ_succ]
    simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), bg,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, g]
  have hp_tendsto : Tendsto pseq atTop (𝓝 μ) := by
    rw [Metric.tendsto_atTop]
    intro ε₀ hε₀
    set ε := min (ε₀ / 2) δ
    have hε_pos : 0 < ε := lt_min (half_pos hε₀) hδ_pos
    have hsub_δ : Icc (μ - ε) (μ + ε) ⊆ Icc (μ - δ) (μ + δ) :=
      Icc_subset_Icc (by linarith [min_le_right (ε₀ / 2) δ]) (by linarith [min_le_right (ε₀ / 2) δ])
    have hsub_Ioi : Icc (μ - ε) (μ + ε) ⊆ Ioi 0 := fun p hp => (hIcc_pos p (hsub_δ hp)).1
    have hL_mem : μ - ε ∈ Icc (μ - δ) (μ + δ) := hsub_δ ⟨le_rfl, by linarith⟩
    have hM_mem : μ ∈ Icc (μ - δ) (μ + δ) := hsub_δ ⟨by linarith, by linarith⟩
    have hR_mem : μ + ε ∈ Icc (μ - δ) (μ + δ) := hsub_δ ⟨by linarith, le_rfl⟩
    obtain ⟨L, H, hLH, hL_lt, hH_gt⟩ :
        ∃ L H, uIcc L H = Icc (μ - ε) (μ + ε) ∧ g L < g μ ∧ g μ < g H := by
      rcases hg_mono with hm | ha
      · exact ⟨μ - ε, μ + ε, uIcc_of_le (by linarith),
          hm hL_mem hM_mem (by linarith), hm hM_mem hR_mem (by linarith)⟩
      · exact ⟨μ + ε, μ - ε, uIcc_of_ge (by linarith),
          ha hM_mem hR_mem (by linarith), ha hL_mem hM_mem (by linarith)⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (D L t / (g μ - g L))
    refine ⟨N, fun n hn => ?_⟩
    have hlow : D L t + ((n + 1 : ℕ) : ℝ) * g L ≤ Cseq n := by
      have hn_gt : D L t / (g μ - g L) < ((n + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        push_cast; linarith
      have := (div_lt_iff₀ (sub_pos.2 hL_lt)).1 hn_gt
      dsimp only [Cseq]; nlinarith
    have hhigh : Cseq n ≤ D H t + ((n + 1 : ℕ) : ℝ) * g H := by
      have hDt : 0 ≤ D H t := hD.smooth.nonneg _ (hsub_Ioi (hLH ▸ right_mem_uIcc)) t ht0
      dsimp only [Cseq]; nlinarith
    have hH_cont : ContinuousOn (fun p => D p t + ((n + 1 : ℕ) : ℝ) * g p) (uIcc L H) :=
      hLH.symm ▸ (((hD.smooth.continuousOn_price ht0).mono hsub_Ioi).add
        (continuousOn_const.mul (hg_cont.mono hsub_Ioi)))
    obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_uIcc hH_cont (mem_uIcc_of_le hlow hhigh)
    rw [hLH] at hq_mem
    have hp_eq : pseq n = q :=
      (hD.smooth.clearingPrice_eq_iff (by simp) (hCseq_pos n) (hupd0 n) (hupd_ne n)).2
        ⟨hsub_Ioi hq_mem, (hsum_upd n q).trans hq_eq⟩
    rw [hp_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hq_mem.1, min_le_left (ε₀ / 2) δ],
      by linarith [hq_mem.2, min_le_left (ε₀ / 2) δ]⟩
  have hD_tendsto : Tendsto (fun n => D (pseq n) t) atTop (𝓝 (D μ t)) :=
    ((hD.smooth.continuousOn_price ht0).continuousAt (Ioi_mem_nhds hμ)).tendsto.comp hp_tendsto
  have hu_tendsto : Tendsto (fun n => u (D (pseq n) t)) atTop (𝓝 (u (D μ t))) :=
    (hu.continuousOn (D μ t) (hD.smooth.nonneg μ hμ t ht0)).tendsto.comp <|
      tendsto_nhdsWithin_iff.2 ⟨hD_tendsto,
        (hp_tendsto.eventually (Ioi_mem_nhds hμ)).mono fun n hn =>
          hD.smooth.nonneg (pseq n) hn t ht0⟩
  have hpay_eq : (fun n => marketPayoff D ⟨Cseq n, fun _ => u⟩
      (Function.update (bg n) 0 t) 0) = fun n => u (D (pseq n) t) - pseq n * D (pseq n) t := by
    funext n; simp only [marketPayoff_apply, marketAllocation_apply, Function.update_self, pseq]
  rw [hpay_eq]
  exact hu_tendsto.sub (hp_tendsto.mul hD_tendsto)

/-- A function on `[0, ∞)` that is both concave and convex is affine:
`f θ = (f 1 - f 0) * θ + f 0`. -/
private theorem eq_affine_of_concaveOn_convexOn_Ici {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ici 0) f) (hconv : ConvexOn ℝ (Ici 0) f) {θ : ℝ} (hθ : 0 ≤ θ) :
    f θ = (f 1 - f 0) * θ + f 0 := by
  have heq : ∀ {z a : ℝ}, 0 ≤ z → 0 ≤ a → a ≤ 1 →
      f (a * z) = (1 - a) * f 0 + a * f z := fun {z a} hz ha ha1 => by
    have h1 := hconc.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hz (sub_nonneg.2 ha1) ha (by ring)
    have h2 := hconv.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hz (sub_nonneg.2 ha1) ha (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at h1 h2
    linarith
  rcases le_or_gt θ 1 with hle1 | hgt1
  · linarith [show f θ = (1 - θ) * f 0 + θ * f 1 by
      simpa only [mul_one] using heq zero_le_one hθ hle1]
  · have hθ_pos : 0 < θ := zero_lt_one.trans hgt1
    have h1 := heq hθ (by positivity : 0 ≤ 1 / θ) ((div_le_one hθ_pos).2 hgt1.le)
    rw [one_div, inv_mul_cancel₀ hθ_pos.ne'] at h1
    have hmul := congrArg (θ * ·) h1
    field_simp [hθ_pos.ne'] at hmul
    linarith

/-- Step 2 of Theorem 21.10 ([Johari2007], p. 555): for every `p > 0` and `θ ≥ 0`,
`D p θ = θ * D p 1` with `0 < D p 1`. -/
private theorem IsRegularMarketClearing.demand_eq_mul_unit {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {p : ℝ} (hp : 0 < p) :
    0 < D p 1 ∧ ∀ θ, 0 ≤ θ → D p θ = θ * D p 1 := by
  have hconc1 : ConcaveOn ℝ (Ici 0) (D p) :=
    (hD.concaveOn_priceTaking hp
      (KellyGame.isAdmissibleUtility_linear (by linarith : 0 < p + 1))).congr fun t _ => by ring
  have hconv1 : ConvexOn ℝ (Ici 0) (D p) :=
    ((hD.concaveOn_priceTaking hp (KellyGame.isAdmissibleUtility_linear (half_pos hp))).neg.smul
      (by positivity : 0 ≤ 2 / p)).congr fun t _ => by
        simp only [smul_eq_mul, Pi.neg_apply]; field_simp [hp.ne']; ring
  have haff : ∀ θ, 0 ≤ θ → D p θ = (D p 1 - D p 0) * θ + D p 0 :=
    fun θ hθ => eq_affine_of_concaveOn_convexOn_Ici hconc1 hconv1 hθ
  set a := D p 1 - D p 0
  set b := D p 0
  have hb0 : 0 ≤ b := hD.smooth.nonneg p hp 0 le_rfl
  have ha0 : 0 ≤ a := by
    by_contra hlt
    push Not at hlt
    have ht : 0 ≤ (b + 1) / (-a) := div_nonneg (by linarith) (by linarith)
    have hnn := hD.smooth.nonneg p hp _ ht
    rw [haff _ ht] at hnn
    have : a * ((b + 1) / (-a)) + b = -1 := by field_simp [hlt.ne]; ring
    linarith
  obtain ⟨θ₀, hθ₀, hd0⟩ := hD.surjective_demand p hp 0 le_rfl
  rw [haff θ₀ hθ₀] at hd0
  have hb_eq : b = 0 := by linarith [mul_nonneg ha0 hθ₀]
  have ha_eq : a = D p 1 := by dsimp only [a, b] at hb_eq ⊢; linarith
  obtain ⟨θ₁, hθ₁, hd1⟩ := hD.surjective_demand p hp 1 zero_le_one
  rw [haff θ₁ hθ₁, hb_eq, add_zero, ha_eq] at hd1
  have hDp1_pos : 0 < D p 1 := (hD.smooth.nonneg p hp 1 zero_le_one).lt_of_ne fun h0 => by
    simp [← h0] at hd1
  exact ⟨hDp1_pos, fun θ hθ => by rw [haff θ hθ, hb_eq, ha_eq]; ring⟩

private theorem convexOn_payment_of_payoff {s : Set ℝ} (hs : Convex ℝ s) {a w : ℝ → ℝ}
    (hconc : ∀ n : ℕ, ConcaveOn ℝ s (fun t => 1 / ((n : ℝ) + 1) * a t - w t)) :
    ConvexOn ℝ s w :=
  (concaveOn_of_tendsto hs hconc fun t _ => by
    simpa only [zero_mul, zero_sub] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (a t)).sub_const (w t)).neg.congr
    fun t _ => neg_neg (w t)

/-- Step 4 of Theorem 21.10 ([Johari2007], p. 556): user `r`'s equilibrium payment
`p_D(θ) D(p_D(θ), θ_r)` is convex in `θ_r`. -/
private theorem IsRegularMarketClearing.convexOn_payment_pos {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {R : ℕ} (hR : 2 ≤ R) {C : ℝ} (hC : 0 < C)
    (r : Fin R) {θ : Fin R → ℝ} (hzero : ∀ s, s ≠ r → θ s = 0) :
    ConvexOn ℝ (Ioi 0)
      (fun t => clearingPrice D C (Function.update θ r t) *
        marketAllocation D C (Function.update θ r t) r) :=
  convexOn_payment_of_payoff (convex_Ioi 0)
    (a := fun t => marketAllocation D C (Function.update θ r t) r) fun n =>
      (hD.concaveOn_payoff_pos R hR C hC _
        (KellyGame.isAdmissibleUtility_linear (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
        r θ hzero).congr fun t _ => by simp only [marketPayoff_apply]

private theorem IsRegularMarketClearing.convexOn_payment_nonneg {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {R : ℕ} (hR : 2 ≤ R) {C : ℝ} (hC : 0 < C)
    (r : Fin R) {θ : Fin R → ℝ} (hθ : ∀ s, 0 ≤ θ s) (hnz : ∃ s, s ≠ r ∧ θ s ≠ 0) :
    ConvexOn ℝ (Ici 0)
      (fun t => clearingPrice D C (Function.update θ r t) *
        marketAllocation D C (Function.update θ r t) r) :=
  convexOn_payment_of_payoff (convex_Ici 0)
    (a := fun t => marketAllocation D C (Function.update θ r t) r) fun n =>
      (hD.concaveOn_payoff_nonneg R hR C hC _
        (KellyGame.isAdmissibleUtility_linear (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
        r θ hθ hnz).congr fun t _ => by simp only [marketPayoff_apply]

/-- The inverse price scale `B(p) = (D p 1)⁻¹` and its inverse `Λ(μ) = clearingPrice D 1 ![μ, 0]`
for `D ∈ 𝒟` (Step 5 of Theorem 21.10, [Johari2007], p. 556). -/
private noncomputable def priceScale (D : ℝ → ℝ → ℝ) (p : ℝ) : ℝ :=
  (D p 1)⁻¹

private noncomputable def invPriceScale (D : ℝ → ℝ → ℝ) (μ : ℝ) : ℝ :=
  clearingPrice D 1 ![μ, 0]

private theorem IsRegularMarketClearing.priceScale_pos {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {p : ℝ} (hp : 0 < p) : 0 < priceScale D p :=
  inv_pos.mpr (hD.demand_eq_mul_unit hp).1

private theorem IsRegularMarketClearing.demand_eq_div_priceScale {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {p : ℝ} (hp : 0 < p) {θ : ℝ} (hθ : 0 ≤ θ) :
    D p θ = θ / priceScale D p := by
  rw [(hD.demand_eq_mul_unit hp).2 θ hθ, div_eq_mul_inv, priceScale, inv_inv]

private theorem IsRegularMarketClearing.clearingPrice_eq_iff_priceScale {ι : Type*} [Fintype ι]
    {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) (hcard : 2 ≤ Fintype.card ι)
    {C : ℝ} (hC : 0 < C) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) {p : ℝ} :
    clearingPrice D C θ = p ↔ 0 < p ∧ priceScale D p = (∑ i, θ i) / C := by
  have hW_pos := sum_pos_of_nonneg_exists_ne_zero hθ hne
  rw [hD.smooth.clearingPrice_eq_iff hcard hC hθ hne]
  refine and_congr_right fun hp => ?_
  have hsum_eq : ∑ i, D p (θ i) = (∑ i, θ i) / priceScale D p := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => hD.demand_eq_div_priceScale hp (hθ i)
  rw [hsum_eq, div_eq_iff (hD.priceScale_pos hp).ne', eq_div_iff hC.ne', mul_comm C]
  exact eq_comm

private theorem vec2_zero_nonneg_and_ne {x : ℝ} (hx : 0 < x) :
    (∀ i : Fin 2, 0 ≤ (![x, 0] : Fin 2 → ℝ) i) ∧ ∃ i : Fin 2, (![x, 0] : Fin 2 → ℝ) i ≠ 0 :=
  ⟨fun i => by fin_cases i <;> simp [hx.le], ⟨0, by simp [hx.ne']⟩⟩

private theorem IsRegularMarketClearing.invPriceScale_spec {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {μ : ℝ} (hμ : 0 < μ) :
    0 < invPriceScale D μ ∧ priceScale D (invPriceScale D μ) = μ := by
  obtain ⟨hθ0, hne⟩ := vec2_zero_nonneg_and_ne hμ
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, div_one]
    using (hD.clearingPrice_eq_iff_priceScale le_rfl zero_lt_one hθ0 hne
      (p := invPriceScale D μ)).1 rfl

private theorem IsRegularMarketClearing.invPriceScale_priceScale {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {p : ℝ} (hp : 0 < p) :
    invPriceScale D (priceScale D p) = p := by
  obtain ⟨hθ0, hne⟩ := vec2_zero_nonneg_and_ne (hD.priceScale_pos hp)
  exact (hD.clearingPrice_eq_iff_priceScale le_rfl zero_lt_one hθ0 hne).2 ⟨hp, by simp⟩

private theorem IsRegularMarketClearing.clearingPrice_eq_invPriceScale {ι : Type*} [Fintype ι]
    {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) (hcard : 2 ≤ Fintype.card ι)
    {C : ℝ} (hC : 0 < C) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    clearingPrice D C θ = invPriceScale D ((∑ i, θ i) / C) :=
  (hD.clearingPrice_eq_iff_priceScale hcard hC hθ hne).2 <|
    hD.invPriceScale_spec (div_pos (sum_pos_of_nonneg_exists_ne_zero hθ hne) hC)

/-- **Proportional market-clearing allocation** ([Johari2007], §21.3, Eq. (21.29)): every
mechanism `D ∈ 𝒟` allocates the resource in exact proportion to the bids `θ` at market clearing,
matching `KellyGame.allocation`. -/
theorem IsRegularMarketClearing.marketAllocation_eq_kellyAllocation {ι : Type*} [Fintype ι]
    {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) (hcard : 2 ≤ Fintype.card ι)
    {G : KellyGame ι} (hC : 0 < G.capacity) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    marketAllocation D G.capacity θ = G.allocation θ := by
  have hp_pos := hD.smooth.clearingPrice_pos hcard hC hθ hne
  have hBp_eq := ((hD.clearingPrice_eq_iff_priceScale hcard hC hθ hne).1 rfl).2
  have hW_pos := sum_pos_of_nonneg_exists_ne_zero hθ hne
  funext i
  rw [marketAllocation_apply, hD.demand_eq_div_priceScale hp_pos (hθ i), hBp_eq,
    KellyGame.allocation]
  field_simp [hC.ne', hW_pos.ne']

private theorem IsRegularMarketClearing.priceScale_props {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) :
    ConcaveOn ℝ (Ioi 0) (priceScale D) ∧
    StrictMonoOn (priceScale D) (Ioi 0) ∧
    DifferentiableOn ℝ (priceScale D) (Ioi 0) ∧
    ConvexOn ℝ (Ioi 0) (invPriceScale D) ∧
    StrictMonoOn (invPriceScale D) (Ioi 0) ∧
    DifferentiableOn ℝ (invPriceScale D) (Ioi 0) ∧
    (∀ μ, 0 < μ → invPriceScale D μ ≤ μ * deriv (invPriceScale D) μ) := by
  set B := priceScale D
  set Λ := invPriceScale D
  have hB_diff_at : ∀ p, 0 < p → DifferentiableAt ℝ B p := fun p hp =>
    (hD.smooth.differentiableAt_price_of_pos hp zero_lt_one).inv (hD.demand_eq_mul_unit hp).1.ne'
  have hpay (S t : ℝ) (hS : 0 ≤ S) (ht : 0 ≤ t) (htS : 0 < t + S) :
      clearingPrice D 1 (Function.update (![0, S] : Fin 2 → ℝ) 0 t) *
        marketAllocation D 1 (Function.update (![0, S] : Fin 2 → ℝ) 0 t) 0 =
        t / (t + S) * Λ (t + S) := by
    have h0 : ∀ i : Fin 2, 0 ≤ Function.update (![0, S] : Fin 2 → ℝ) 0 t i := fun i => by
      fin_cases i <;> simp [ht, hS]
    have hsum : ∑ i : Fin 2, Function.update (![0, S] : Fin 2 → ℝ) 0 t i = t + S := by
      simp [Fin.sum_univ_two]
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ htS.ne')
    rw [hD.clearingPrice_eq_invPriceScale le_rfl zero_lt_one h0 ⟨i₀, hi₀⟩,
      congrFun (hD.marketAllocation_eq_kellyAllocation (G := ⟨1, fun _ => id⟩)
        le_rfl zero_lt_one h0 ⟨i₀, hi₀⟩) 0]
    simp only [KellyGame.allocation, Function.update_self, hsum, one_mul, div_one, Λ]
    ring
  have hΛ_conv : ConvexOn ℝ (Ioi 0) Λ :=
    (hD.convexOn_payment_pos le_rfl zero_lt_one 0 (θ := ![0, 0]) fun s hs => by
      fin_cases s
      · exact absurd rfl hs
      · rfl).congr fun t (ht : 0 < t) => by
        simpa only [add_zero, div_self ht.ne', one_mul] using hpay 0 t le_rfl ht.le (by linarith)
  have hsecant_mono : MonotoneOn (fun y => Λ y / y) (Ioi 0) := by
    intro μ₁ (hμ₁ : 0 < μ₁) μ₂ _ hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    set S := μ₁ / 2
    have hS : 0 < S := half_pos hμ₁
    have hconv_w := hD.convexOn_payment_nonneg le_rfl zero_lt_one 0 (θ := ![0, S])
      (fun s => by fin_cases s <;> simp [hS.le]) ⟨1, by decide, by simp [hS.ne']⟩
    have hsec := hconv_w.secant_mono_aux2 (le_rfl : (0 : ℝ) ∈ Ici 0)
      (show (0 : ℝ) ≤ μ₂ - S by dsimp only [S]; linarith) hS (by dsimp only [S]; linarith)
    have hw (t : ℝ) (ht : 0 ≤ t) := hpay S t hS.le ht (by linarith)
    rw [hw 0 le_rfl, hw S hS.le, hw (μ₂ - S) (by dsimp only [S]; linarith)] at hsec
    have h1 : S + S = μ₁ := add_halves μ₁
    have h2 : μ₂ - S + S = μ₂ := sub_add_cancel μ₂ S
    simp only [zero_div, zero_mul, sub_zero, h1, h2] at hsec
    have hl : S / μ₁ * Λ μ₁ / S = Λ μ₁ / μ₁ := by field_simp [hS.ne', hμ₁.ne']
    have hr : (μ₂ - S) / μ₂ * Λ μ₂ / (μ₂ - S) = Λ μ₂ / μ₂ := by
      field_simp [(by dsimp only [S]; linarith : μ₂ - S ≠ 0), (hμ₁.trans hlt).ne']
    rwa [hl, hr] at hsec
  have hΛ_mono : StrictMonoOn Λ (Ioi 0) := fun μ₁ hμ₁ μ₂ hμ₂ hlt => by
    calc Λ μ₁ = μ₁ * (Λ μ₁ / μ₁) := (mul_div_cancel₀ _ hμ₁.ne').symm
      _ < μ₂ * (Λ μ₁ / μ₁) :=
        mul_lt_mul_of_pos_right hlt (div_pos (hD.invPriceScale_spec hμ₁).1 hμ₁)
      _ ≤ μ₂ * (Λ μ₂ / μ₂) := mul_le_mul_of_nonneg_left (hsecant_mono hμ₁ hμ₂ hlt.le) hμ₂.le
      _ = Λ μ₂ := mul_div_cancel₀ _ hμ₂.ne'
  have hB_mono : StrictMonoOn B (Ioi 0) := fun p₁ hp₁ p₂ hp₂ hlt => not_le.1 fun hle => by
    have h := hΛ_mono.monotoneOn (hD.priceScale_pos hp₂) (hD.priceScale_pos hp₁) hle
    dsimp only [Λ] at h
    rw [hD.invPriceScale_priceScale hp₁, hD.invPriceScale_priceScale hp₂] at h
    linarith
  have hB_conc : ConcaveOn ℝ (Ioi 0) B := ⟨convex_Ioi 0, fun p₁ hp₁ p₂ hp₂ a b ha hb hab => by
    have hμ : a • B p₁ + b • B p₂ ∈ Ioi (0 : ℝ) :=
      (convex_Ioi 0) (hD.priceScale_pos hp₁) (hD.priceScale_pos hp₂) ha hb hab
    have hΛ_le := hΛ_conv.2 (hD.priceScale_pos hp₁) (hD.priceScale_pos hp₂) ha hb hab
    dsimp only [Λ] at hΛ_le
    rw [hD.invPriceScale_priceScale hp₁, hD.invPriceScale_priceScale hp₂] at hΛ_le
    simpa only [B, (hD.invPriceScale_spec hμ).2] using
      hB_mono.monotoneOn (hD.invPriceScale_spec hμ).1 ((convex_Ioi 0) hp₁ hp₂ ha hb hab) hΛ_le⟩
  have hB'_pos : ∀ p, 0 < p → 0 < deriv B p := fun p hp => by
    have htan := hB_conc.le_add_mul_of_hasDerivWithinAt hp (mem_Ioi.2 (by linarith : 0 < p + 1))
      (hB_diff_at p hp).hasDerivAt.hasDerivWithinAt
    linarith [hB_mono hp (by linarith : 0 < p + 1) (by linarith)]
  have hΛ_hasDerivAt : ∀ μ, 0 < μ → HasDerivAt Λ (deriv B (Λ μ))⁻¹ μ := fun μ hμ =>
    HasDerivAt.of_local_left_inverse
      ((hΛ_conv.continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds hμ))
      (hB_diff_at (Λ μ) (hD.invPriceScale_spec hμ).1).hasDerivAt
      (hB'_pos (Λ μ) (hD.invPriceScale_spec hμ).1).ne'
      (Filter.eventually_of_mem (Ioi_mem_nhds hμ) fun y hy => (hD.invPriceScale_spec hy).2)
  have hΛ_elast : ∀ μ, 0 < μ → Λ μ ≤ μ * deriv Λ μ := fun μ hμ => by
    have hdq : HasDerivAt (fun y => Λ y / y) ((deriv Λ μ * μ - Λ μ * 1) / μ ^ 2) μ :=
      ((hΛ_hasDerivAt μ hμ).deriv ▸ hΛ_hasDerivAt μ hμ).div (hasDerivAt_id' μ) hμ.ne'
    have hnn : 0 ≤ derivWithin (fun y => Λ y / y) (Ioi 0) μ := hsecant_mono.derivWithin_nonneg
    rw [hdq.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 μ hμ)] at hnn
    linarith [(le_div_iff₀ (sq_pos_of_pos hμ)).1 hnn]
  exact ⟨hB_conc, hB_mono, fun p hp => (hB_diff_at p hp).differentiableWithinAt,
    hΛ_conv, hΛ_mono, fun μ hμ => (hΛ_hasDerivAt μ hμ).differentiableAt.differentiableWithinAt,
    hΛ_elast⟩

/-- **Functional form of mechanisms in `𝒟`** ([Johari2007], §21.3, Theorem 21.10(ii);
[JohariTsitsiklis2009]): for every mechanism `D ∈ 𝒟`, there exists a concave, strictly
increasing, differentiable bijection `B : (0, ∞) → (0, ∞)` such that `D(p, θ) = θ / B(p)` for all
`p > 0` and `θ ≥ 0`. -/
theorem IsRegularMarketClearing.exists_priceScale {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) :
    ∃ B : ℝ → ℝ,
      BijOn B (Ioi 0) (Ioi 0) ∧
      ConcaveOn ℝ (Ioi 0) B ∧
      StrictMonoOn B (Ioi 0) ∧
      DifferentiableOn ℝ B (Ioi 0) ∧
      ∀ p, 0 < p → ∀ θ, 0 ≤ θ → D p θ = θ / B p := by
  obtain ⟨hconc, hmono, hdiff, _⟩ := hD.priceScale_props
  exact ⟨priceScale D,
    ⟨fun p hp => hD.priceScale_pos hp,
      fun p₁ hp₁ p₂ hp₂ heq => by
        rw [← hD.invPriceScale_priceScale hp₁, ← hD.invPriceScale_priceScale hp₂, heq],
      fun μ hμ => ⟨invPriceScale D μ, (hD.invPriceScale_spec hμ).1,
        (hD.invPriceScale_spec hμ).2⟩⟩,
    hconc, hmono, hdiff, fun p hp θ hθ => hD.demand_eq_div_priceScale hp hθ⟩

/-- **Existence and `SYSTEM` optimality of competitive equilibrium in `𝒟`** ([Johari2007], §21.3,
Theorem 21.10(i)): for every `D ∈ 𝒟`, `2 ≤ Fintype.card ι`, positive capacity, and admissible
utilities, there exists a competitive equilibrium `θ`, and its allocation solves `SYSTEM`. -/
theorem IsRegularMarketClearing.exists_isMarketCompetitiveEquilibrium {ι : Type*} [Fintype ι]
    {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) (hcard : 2 ≤ Fintype.card ι)
    {G : KellyGame ι} (hC : 0 < G.capacity) (hU : ∀ i, IsAdmissibleUtility (G.utility i)) :
    ∃ θ, IsMarketCompetitiveEquilibrium D G θ ∧
      G.IsSocialOptimum (marketAllocation D G.capacity θ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w, μ, ⟨hw, hμ_pos, hμ_price, hbr_kelly⟩, _⟩ :=
    KellyGame.exists_isCompetitiveEquilibrium (G := G) hC hU
  have hBμ_pos : 0 < priceScale D μ := hD.priceScale_pos hμ_pos
  set θ : ι → ℝ := fun i => priceScale D μ * (w i / μ)
  have hθ_nonneg : ∀ i, 0 ≤ θ i := fun i => mul_nonneg hBμ_pos.le (div_nonneg (hw i) hμ_pos.le)
  have hsum_θ : ∑ i, θ i = priceScale D μ * G.capacity := by
    have hsum_w : ∑ i, w i = μ * G.capacity := by
      rw [hμ_price, KellyGame.price, div_mul_cancel₀ _ hC.ne']
    simp only [θ, ← Finset.mul_sum, ← Finset.sum_div, hsum_w, mul_div_cancel_left₀ _ hμ_pos.ne']
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (hsum_θ.symm ▸ (mul_pos hBμ_pos hC).ne')
  have hp_eq : clearingPrice D G.capacity θ = μ :=
    (hD.clearingPrice_eq_iff_priceScale hcard hC hθ_nonneg ⟨i₀, hi₀⟩).2
      ⟨hμ_pos, by rw [hsum_θ, mul_div_cancel_right₀ _ hC.ne']⟩
  have hce : IsMarketCompetitiveEquilibrium D G θ := ⟨hθ_nonneg, ⟨i₀, hi₀⟩, fun i t ht0 => by
    rw [hp_eq, hD.demand_eq_div_priceScale hμ_pos (hθ_nonneg i)]
    dsimp only [θ]
    rw [mul_div_cancel_left₀ _ hBμ_pos.ne']
    simpa only [mul_div_cancel_left₀ _ hμ_pos.ne', mul_div_cancel₀ (w i) hμ_pos.ne'] using
      hbr_kelly i (μ * D μ t) (mul_nonneg hμ_pos.le (hD.smooth.nonneg μ hμ_pos t ht0))⟩
  exact ⟨θ, hce, hce.isSocialOptimum hD.smooth hD.surjective_demand hcard hC⟩

end FunctionalForm

/-! ### Step 6 of Theorem 21.10: Nash KKT conditions, existence, and uniqueness -/

section NashEquilibrium

/-- Every convex differentiable function on `(0, ∞)` has a nondecreasing, continuous derivative
on `(0, ∞)`: near `x`, `f'` is squeezed between secant slopes through a fixed point `z ≠ x`. -/
private theorem monotoneOn_and_continuousOn_deriv_of_convexOn_Ioi {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ioi 0) f) (hdiff : DifferentiableOn ℝ f (Ioi 0)) :
    MonotoneOn (deriv f) (Ioi 0) ∧ ContinuousOn (deriv f) (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f x := fun x hx =>
    hdiff.differentiableAt (Ioi_mem_nhds hx)
  refine ⟨hconv.monotoneOn_deriv hd, fun x (hx : 0 < x) => ContinuousAt.continuousWithinAt ?_⟩
  have hsl : Tendsto (slope f x) (𝓝[≠] x) (𝓝 (deriv f x)) :=
    hasDerivAt_iff_tendsto_slope.mp (hd x hx).hasDerivAt
  have hcont : ∀ z, z ≠ x → ContinuousAt (slope f z) x := fun z hz => by
    rw [slope_fun_def_field]
    exact ((hd x hx).continuousAt.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hz.symm)
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨z, hzb, hz0, hzx⟩ := (((hsl.mono_left (nhdsLT_le_nhdsNE x)).eventually
      (Ioi_mem_nhds hb)).and (Ioo_mem_nhdsLT hx)).exists
    rw [slope_comm] at hzb
    filter_upwards [(hcont z hzx.ne).eventually (Ioi_mem_nhds hzb), Ioi_mem_nhds hzx]
      with y hy (hzy : z < y)
    exact hy.trans_le (hconv.slope_le_deriv hz0 (hz0.trans hzy) hzy (hd y (hz0.trans hzy)))
  · obtain ⟨z, hzb, hxz : x < z⟩ := (((hsl.mono_left (nhdsGT_le_nhdsNE x)).eventually
      (Iio_mem_nhds hb)).and self_mem_nhdsWithin).exists
    rw [slope_comm] at hzb
    filter_upwards [(hcont z hxz.ne').eventually (Iio_mem_nhds hzb), Iio_mem_nhds hxz,
      Ioi_mem_nhds hx] with y hy (hyz : y < z) (hy0 : 0 < y)
    rw [slope_comm] at hy
    exact (hconv.deriv_le_slope hy0 (hy0.trans hyz) hyz (hd y hy0)).trans_lt hy

/-- Transport of `concaveOn_payoff_nonneg` from `Fin R` to any `[Fintype ι] [DecidableEq ι]`. -/
private theorem IsRegularMarketClearing.concaveOn_payoff_nonneg_fintype
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι} (hC : 0 < G.capacity)
    {i : ι} (hu : IsAdmissibleUtility (G.utility i)) {θ : ι → ℝ}
    (hθ : ∀ j, 0 ≤ θ j) (hnz : ∃ j, j ≠ i ∧ θ j ≠ 0) :
    ConcaveOn ℝ (Ici 0) (fun t => marketPayoff D G (Function.update θ i t) i) := by
  set e := Fintype.equivFin ι
  obtain ⟨j₀, hj₀_ne, hj₀_nz⟩ := hnz
  refine (hD.concaveOn_payoff_nonneg (Fintype.card ι) hcard G.capacity hC
    (G.utility i) hu (e i) (θ ∘ e.symm) (fun r => hθ (e.symm r))
    ⟨e j₀, fun heq => hj₀_ne (e.injective heq), by simp [hj₀_nz]⟩).congr fun t (ht0 : 0 ≤ t) => ?_
  have hupd_eq : Function.update (θ ∘ e.symm) (e i) t = Function.update θ i t ∘ e.symm := by
    funext r
    by_cases hr : r = e i
    · subst hr; simp
    · have hne : e.symm r ≠ i := fun h => hr (h ▸ (e.apply_symm_apply r).symm)
      simp [Function.update_of_ne hr, Function.update_of_ne hne]
  have h1 := (update_nonneg_and_sum hθ i ht0).1
  have h2 : ∃ j, Function.update θ i t j ≠ 0 :=
    ⟨j₀, by simp [Function.update_of_ne hj₀_ne, hj₀_nz]⟩
  have hp_eq : clearingPrice D G.capacity (Function.update (θ ∘ e.symm) (e i) t) =
      clearingPrice D G.capacity (Function.update θ i t) := by
    rw [hupd_eq, hD.clearingPrice_eq_invPriceScale (θ := Function.update θ i t ∘ e.symm)
      (by simpa using hcard) hC (fun r => h1 (e.symm r))
      ⟨e j₀, by simp [Function.update_of_ne hj₀_ne, hj₀_nz]⟩,
      hD.clearingPrice_eq_invPriceScale hcard hC h1 h2]
    simp only [Function.comp_apply, e.symm.sum_comp]
  simp only [marketPayoff_apply, marketAllocation_apply, hp_eq, Function.update_self]

/-- At any Nash equilibrium of `D ∈ 𝒟`, every user faces a strictly positive sum of competing bids
(so at least two users bid strictly positively). -/
private theorem IsMarketNashEquilibrium.sum_erase_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℝ → ℝ → ℝ} {G : KellyGame ι} {θ : ι → ℝ} (hne : IsMarketNashEquilibrium D G θ)
    (hD : IsRegularMarketClearing D) (hcard : 2 ≤ Fintype.card ι) (hC : 0 < G.capacity)
    (i : ι) : 0 < ∑ j ∈ Finset.univ.erase i, θ j := by
  refine (Finset.sum_nonneg fun j _ => hne.nonneg j).lt_of_ne (Ne.symm fun hzero => ?_)
  obtain ⟨_, _, _, _, hΛ_mono, _, _⟩ := hD.priceScale_props
  have hsum_eq : ∑ j, θ j = θ i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero, add_zero]
  have hθi_pos : 0 < θ i := hsum_eq ▸ sum_pos_of_nonneg_exists_ne_zero hne.nonneg hne.exists_ne_zero
  set θ' := Function.update θ i (θ i / 2)
  obtain ⟨hθ'_nonneg, hsum_θ'⟩ := update_nonneg_and_sum hne.nonneg i (half_pos hθi_pos).le
  rw [hzero, add_zero] at hsum_θ'
  have hθ'_ne : ∃ j, θ' j ≠ 0 := ⟨i, by simp [θ', (half_pos hθi_pos).ne']⟩
  have halloc_θ : marketAllocation D G.capacity θ i = G.capacity := by
    rw [hD.marketAllocation_eq_kellyAllocation hcard hC hne.nonneg hne.exists_ne_zero]
    simp only [KellyGame.allocation, hsum_eq, mul_div_cancel_right₀ _ hθi_pos.ne']
  have halloc_θ' : marketAllocation D G.capacity θ' i = G.capacity := by
    rw [hD.marketAllocation_eq_kellyAllocation hcard hC hθ'_nonneg hθ'_ne]
    simp only [KellyGame.allocation, hsum_θ', Function.update_self,
      mul_div_cancel_right₀ _ (half_pos hθi_pos).ne']
  have hp_lt : clearingPrice D G.capacity θ' < clearingPrice D G.capacity θ := by
    rw [hD.clearingPrice_eq_invPriceScale hcard hC hθ'_nonneg hθ'_ne,
      hD.clearingPrice_eq_invPriceScale hcard hC hne.nonneg hne.exists_ne_zero, hsum_θ', hsum_eq]
    exact hΛ_mono (div_pos (half_pos hθi_pos) hC) (div_pos hθi_pos hC)
      (div_lt_div_of_pos_right (half_lt_self hθi_pos) hC)
  have hbr := hne.best_response i (θ i / 2) (half_pos hθi_pos).le hθ'_ne
  change marketPayoff D G θ' i ≤ marketPayoff D G θ i at hbr
  simp only [marketPayoff_apply, halloc_θ, halloc_θ'] at hbr
  nlinarith

/-- If every user faces positive competing bids, the total bid is positive. -/
private theorem sum_pos_of_sum_erase_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (h : ∀ i, 0 < ∑ j ∈ Finset.univ.erase i, θ j) :
    0 < ∑ j, θ j :=
  (h (Classical.arbitrary ι)).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hθ j)

/-- Step 6 KKT characterization of Nash equilibria for `D ∈ 𝒟` ([Johari2007], Eqs. (21.31)–(21.32),
p. 556). -/
private theorem IsRegularMarketClearing.isMarketNashEquilibrium_iff_kkt
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) {θ : ι → ℝ} :
    IsMarketNashEquilibrium D G θ ↔
      (∀ i, 0 ≤ θ i) ∧
      (∀ i, 0 < ∑ j ∈ Finset.univ.erase i, θ j) ∧
      (∀ i, derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
          (1 - G.allocation θ i / G.capacity) ≤
        invPriceScale D ((∑ j, θ j) / G.capacity) * (1 - G.allocation θ i / G.capacity) +
          ((∑ j, θ j) / G.capacity) * deriv (invPriceScale D) ((∑ j, θ j) / G.capacity) *
            (G.allocation θ i / G.capacity)) ∧
      (∀ i, 0 < G.allocation θ i →
        derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
          (1 - G.allocation θ i / G.capacity) =
        invPriceScale D ((∑ j, θ j) / G.capacity) * (1 - G.allocation θ i / G.capacity) +
          ((∑ j, θ j) / G.capacity) * deriv (invPriceScale D) ((∑ j, θ j) / G.capacity) *
            (G.allocation θ i / G.capacity)) := by
  obtain ⟨_, _, _, _, _, hΛ_diff, _⟩ := hD.priceScale_props
  set Λ := invPriceScale D
  set C := G.capacity
  let μ := (∑ j, θ j) / C
  let lhs (i : ι) := derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
    (1 - G.allocation θ i / C)
  let rhs (i : ι) := Λ μ * (1 - G.allocation θ i / C) +
    μ * deriv Λ μ * (G.allocation θ i / C)
  -- For each user `i` facing positive competing bids, the payoff of deviating to `t` is concave in
  -- `t` with slope `(lhs i - rhs i) / μ` at `θ i`, so `θ i` is a best response iff (21.31)–(21.32).
  have hbr_iff (i : ι) (hθ0 : ∀ j, 0 ≤ θ j) (hs : 0 < ∑ j ∈ Finset.univ.erase i, θ j) :
      (∀ t, 0 ≤ t → (∃ j, Function.update θ i t j ≠ 0) →
          marketPayoff D G (Function.update θ i t) i ≤ marketPayoff D G θ i) ↔
        lhs i ≤ rhs i ∧ (0 < G.allocation θ i → lhs i = rhs i) := by
    set s := ∑ j ∈ Finset.univ.erase i, θ j
    obtain ⟨k₀, hk₀_mem, hk₀_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs.ne'
    have hW_eq : θ i + s = ∑ j, θ j := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i)
    have hW_pos : 0 < ∑ j, θ j := by linarith [hθ0 i]
    have hμ_pos : 0 < μ := div_pos hW_pos hC
    have hpay_upd (t : ℝ) (ht0 : 0 ≤ t) :
        marketPayoff D G (Function.update θ i t) i =
          G.utility i (C * t / (t + s)) - (C * t / (t + s)) * Λ ((t + s) / C) := by
      obtain ⟨hupd_nonneg, hsum_upd⟩ := update_nonneg_and_sum hθ0 i ht0
      have hupd_ne : ∃ j, Function.update θ i t j ≠ 0 :=
        ⟨k₀, by simp [Function.update_of_ne (Finset.ne_of_mem_erase hk₀_mem), hk₀_nz]⟩
      rw [marketPayoff_apply, congrFun
        (hD.marketAllocation_eq_kellyAllocation hcard hC hupd_nonneg hupd_ne) i,
        hD.clearingPrice_eq_invPriceScale hcard hC hupd_nonneg hupd_ne]
      simp only [KellyGame.allocation, Function.update_self, hsum_upd, C, Λ]
      ring
    have hconc : ConcaveOn ℝ (Ici 0)
        (fun x => G.utility i (C * x / (x + s)) - (C * x / (x + s)) * Λ ((x + s) / C)) :=
      (hD.concaveOn_payoff_nonneg_fintype hcard hC (hU i) hθ0
        ⟨k₀, Finset.ne_of_mem_erase hk₀_mem, hk₀_nz⟩).congr fun x hx => hpay_upd x hx
    have hfrac : HasDerivAt (fun x : ℝ => C * x / (x + s)) (C * s / (θ i + s) ^ 2) (θ i) := by
      refine (((hasDerivAt_id' (θ i)).const_mul C).div ((hasDerivAt_id' (θ i)).add_const s)
        (by linarith [hθ0 i])).congr_deriv ?_
      ring
    have hmaps : MapsTo (fun x : ℝ => C * x / (x + s)) (Ici 0) (Ici 0) := fun x hx =>
      div_nonneg (mul_nonneg hC.le hx) (by linarith [mem_Ici.mp hx])
    have hdΛ : HasDerivAt Λ (deriv Λ ((θ i + s) / C)) ((θ i + s) / C) :=
      ((hΛ_diff _ (hW_eq.symm ▸ hμ_pos)).differentiableAt
        (Ioi_mem_nhds (hW_eq.symm ▸ hμ_pos))).hasDerivAt
    have hd : HasDerivWithinAt
        (fun x => G.utility i (C * x / (x + s)) - (C * x / (x + s)) * Λ ((x + s) / C))
        ((lhs i - rhs i) / μ) (Ici 0) (θ i) := by
      refine (((hU i).hasDerivWithinAt (hmaps (hθ0 i))).comp (θ i) hfrac.hasDerivWithinAt hmaps
        |>.sub (hfrac.mul (hdΛ.comp (θ i)
          (((hasDerivAt_id' (θ i)).add_const s).div_const C))).hasDerivWithinAt).congr_deriv ?_
      dsimp only [Function.comp_apply, lhs, rhs, μ, KellyGame.allocation, C]
      rw [hW_eq, show s = ∑ j, θ j - θ i by linarith]
      have hC_ne : G.capacity ≠ 0 := hC.ne'
      have hW_ne : ∑ j, θ j ≠ 0 := hW_pos.ne'
      field_simp
    have hiff := hconc.isMaxOn_Ici_iff (hθ0 i) hd
    have hpos : 0 < θ i ↔ 0 < G.allocation θ i := by
      rw [KellyGame.allocation, div_pos_iff_of_pos_right hW_pos, mul_pos_iff_of_pos_left hC]
    rw [div_le_iff₀ hμ_pos, zero_mul, sub_nonpos, hpos] at hiff
    simp only [div_eq_zero_iff, hμ_pos.ne', or_false, sub_eq_zero] at hiff
    have h0 := hpay_upd (θ i) (hθ0 i)
    rw [Function.update_eq_self] at h0
    rw [← hiff, isMaxOn_iff]
    refine forall₂_congr fun t (ht : 0 ≤ t) => ?_
    rw [hpay_upd t ht, h0, imp_iff_right
      ⟨k₀, by simp [Function.update_of_ne (Finset.ne_of_mem_erase hk₀_mem), hk₀_nz]⟩]
  constructor
  · intro hne
    have herase : ∀ i, 0 < ∑ j ∈ Finset.univ.erase i, θ j :=
      fun i => hne.sum_erase_pos hD hcard hC i
    have h := fun i => (hbr_iff i hne.nonneg (herase i)).1 (hne.best_response i)
    exact ⟨hne.nonneg, herase, fun i => (h i).1, fun i => (h i).2⟩
  · rintro ⟨hθ0, herase, hle, heq⟩
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (sum_pos_of_sum_erase_pos hθ0 herase).ne'
    exact ⟨hθ0, ⟨j₀, hj₀⟩, fun i => (hbr_iff i hθ0 (herase i)).2 ⟨hle i, heq i⟩⟩

/-- `x` solves the one-dimensional complementarity problem of `g` on `[0, C]`: `x ∈ [0, C]`,
`g x ≤ 0`, and `g x = 0` whenever `x > 0` (the per-user KKT system (21.31)–(21.32)). -/
private def IsKKTPoint (g : ℝ → ℝ) (C x : ℝ) : Prop :=
  x ∈ Icc 0 C ∧ g x ≤ 0 ∧ (0 < x → g x = 0)

namespace IsKKTPoint

variable {g : ℝ → ℝ} {C x y : ℝ}

/-- For strictly decreasing `g`, the KKT point lies below every `y` with `g y < 0`. -/
private theorem le_of_neg (hg : StrictAntiOn g (Icc 0 C)) (hx : IsKKTPoint g C x)
    (hy : y ∈ Icc 0 C) (hgy : g y < 0) : x ≤ y :=
  not_lt.1 fun h => by linarith [hg hy hx.1 h, hx.2.2 (hy.1.trans_lt h)]

/-- For strictly decreasing `g`, the KKT point lies strictly below every `y > 0` with `g y < 0`. -/
private theorem lt_of_neg (hg : StrictAntiOn g (Icc 0 C)) (hx : IsKKTPoint g C x)
    (hy : y ∈ Icc 0 C) (hy0 : 0 < y) (hgy : g y < 0) : x < y :=
  not_le.1 fun h => by linarith [hg.antitoneOn hy hx.1 h, hx.2.2 (hy0.trans_le h)]

/-- For strictly decreasing `g`, the KKT point lies strictly above every `y` with `g y > 0`. -/
private theorem lt_of_pos (hg : StrictAntiOn g (Icc 0 C)) (hx : IsKKTPoint g C x)
    (hy : y ∈ Icc 0 C) (hgy : 0 < g y) : y < x :=
  not_le.1 fun h => by linarith [hg.antitoneOn hx.1 hy h, hx.2.1]

private theorem unique (hg : StrictAntiOn g (Icc 0 C)) (hx : IsKKTPoint g C x)
    (hy : IsKKTPoint g C y) : x = y := by
  have key : ∀ {a b}, IsKKTPoint g C a → IsKKTPoint g C b → a ≤ b := fun ha hb =>
    not_lt.1 fun h => by linarith [hg hb.1 ha.1 h, hb.2.1, ha.2.2 (hb.1.1.trans_lt h)]
  exact le_antisymm (key hx hy) (key hy hx)

/-- A continuous `g` on `[0, C]` with `g C < 0` has a KKT point (intermediate value theorem). -/
private theorem exists_of_continuousOn (hC : 0 ≤ C) (hcont : ContinuousOn g (Icc 0 C))
    (hgC : g C < 0) : ∃ x, IsKKTPoint g C x := by
  by_cases h0 : g 0 ≤ 0
  · exact ⟨0, ⟨le_rfl, hC⟩, h0, fun h => absurd h (lt_irrefl 0)⟩
  · obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' hC hcont ⟨hgC.le, (not_le.1 h0).le⟩
    exact ⟨x, hx, hgx.le, fun _ => hgx⟩

end IsKKTPoint

/-- **Existence and uniqueness of the price-anticipating Nash equilibrium in `𝒟`** ([Johari2007],
§21.3, Theorem 21.10, Step 6, p. 556): for every mechanism `D ∈ 𝒟`, user type with
`2 ≤ Fintype.card ι`, positive capacity `G.capacity > 0`, and admissible utilities, there exists a
unique price-anticipating Nash equilibrium `θ`. -/
theorem IsRegularMarketClearing.existsUnique_isMarketNashEquilibrium
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) :
    ∃! θ, IsMarketNashEquilibrium D G θ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨_, _, _, hΛ_conv, hΛ_mono, hΛ_diff, hΛ_elast⟩ := hD.priceScale_props
  set B := priceScale D
  set Λ := invPriceScale D
  set C := G.capacity
  obtain ⟨hΛ'_mono, hΛ'_cont⟩ := monotoneOn_and_continuousOn_deriv_of_convexOn_Ioi hΛ_conv hΛ_diff
  have hΛ_cont : ContinuousOn Λ (Ioi 0) := hΛ_conv.continuousOn isOpen_Ioi
  -- The KKT slack (21.31)–(21.32) of user `i` at allocation `x` and scaled price `μ = ∑ θ / C`.
  set gap : ι → ℝ → ℝ → ℝ := fun i μ x => derivWithin (G.utility i) (Ici 0) x * (1 - x / C) -
    (Λ μ * (1 - x / C) + μ * deriv Λ μ * (x / C))
  have hgap_anti : ∀ i μ, 0 < μ → StrictAntiOn (gap i μ) (Icc 0 C) := fun i μ hμ x hx y hy hxy => by
    have hw : x / C < y / C := div_lt_div_of_pos_right hxy hC
    have hw1 : 0 ≤ 1 - y / C := sub_nonneg.2 ((div_le_one hC).2 hy.2)
    simp only [gap]
    nlinarith [mul_le_mul_of_nonneg_right ((hU i).derivWithin_antitoneOn hx.1 hy.1 hxy.le) hw1,
      mul_lt_mul_of_pos_left (sub_lt_sub_left hw 1) ((hU i).derivWithin_pos hx.1),
      mul_le_mul_of_nonneg_right (hΛ_elast μ hμ) (sub_nonneg.2 hw.le)]
  have hgap_cont : ∀ i μ, ContinuousOn (gap i μ) (Icc 0 C) := fun i μ =>
    (((hU i).continuousOn_derivWithin.mono Icc_subset_Ici_self).mul (by fun_prop)).sub
      (by fun_prop)
  have hgap_C : ∀ i {μ}, 0 < μ → gap i μ C < 0 := fun i μ hμ => by
    simp only [gap, div_self hC.ne', sub_self, mul_zero, mul_one, zero_add, zero_sub,
      neg_neg_iff_pos]
    linarith [hΛ_elast μ hμ, (hD.invPriceScale_spec hμ).1]
  have hgap_μ : ∀ i {x}, x ∈ Icc 0 C → ∀ {μ₁ μ₂}, 0 < μ₁ → μ₁ < μ₂ →
      gap i μ₂ x < gap i μ₁ x := fun i x hx μ₁ μ₂ hμ₁ hlt => by
    have hμ₂ := hμ₁.trans hlt
    have hΛlt := hΛ_mono hμ₁ hμ₂ hlt
    have hd₁ : 0 < deriv Λ μ₁ := by nlinarith [hΛ_elast μ₁ hμ₁, (hD.invPriceScale_spec hμ₁).1]
    have hPlt : μ₁ * deriv Λ μ₁ < μ₂ * deriv Λ μ₂ := by
      nlinarith [mul_le_mul_of_nonneg_left (hΛ'_mono hμ₁ hμ₂ hlt.le) hμ₂.le]
    have hw1 : 0 ≤ 1 - x / C := sub_nonneg.2 ((div_le_one hC).2 hx.2)
    simp only [gap]
    rcases (div_nonneg hx.1 hC.le).eq_or_lt with h0 | hpos
    · rw [← h0]; linarith
    · nlinarith [mul_le_mul_of_nonneg_right hΛlt.le hw1, mul_lt_mul_of_pos_right hPlt hpos]
  have hgap_cont_μ : ∀ i x, ContinuousOn (fun μ => gap i μ x) (Ioi 0) := fun i x =>
    continuousOn_const.sub
      ((hΛ_cont.mul continuousOn_const).add ((continuousOn_id.mul hΛ'_cont).mul continuousOn_const))
  -- `sol i μ` is user `i`'s unique KKT allocation at scaled price `μ`.
  choose! sol hsol using fun i μ (hμ : 0 < μ) =>
    IsKKTPoint.exists_of_continuousOn hC.le (hgap_cont i μ) (hgap_C i hμ)
  have hsol_anti : ∀ i {μ₁ μ₂}, 0 < μ₁ → μ₁ < μ₂ →
      sol i μ₂ ≤ sol i μ₁ ∧ (0 < sol i μ₁ → sol i μ₂ < sol i μ₁) := fun i μ₁ μ₂ hμ₁ hlt => by
    have h₁ := hsol i μ₁ hμ₁
    have h₂ := hsol i μ₂ (hμ₁.trans hlt)
    have hanti := hgap_anti i μ₂ (hμ₁.trans hlt)
    have hlt₁ := hgap_μ i h₁.1 hμ₁ hlt
    exact ⟨h₂.le_of_neg hanti h₁.1 (hlt₁.trans_le h₁.2.1),
      fun hpos => h₂.lt_of_neg hanti h₁.1 hpos (by linarith [h₁.2.2 hpos])⟩
  have hsol_cont : ∀ i, ContinuousOn (sol i) (Ioi 0) := fun i μ₀ (hμ₀ : 0 < μ₀) => by
    have h₀ := hsol i μ₀ hμ₀
    have hev : ∀ y, ∀ U ∈ 𝓝 (gap i μ₀ y), ∀ᶠ μ in 𝓝 μ₀, 0 < μ ∧ gap i μ y ∈ U := fun y U hU =>
      (eventually_gt_nhds hμ₀).and
        (((hgap_cont_μ i y).continuousAt (Ioi_mem_nhds hμ₀)).eventually hU)
    refine ContinuousAt.continuousWithinAt (tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩)
    · rcases lt_or_ge b 0 with hb0 | hb0
      · filter_upwards [Ioi_mem_nhds hμ₀] with μ hμ using hb0.trans_le (hsol i μ hμ).1.1
      have hb' : b ∈ Icc 0 C := ⟨hb0, hb.le.trans h₀.1.2⟩
      filter_upwards [hev b _ (Ioi_mem_nhds
        (show 0 < gap i μ₀ b by
          linarith [hgap_anti i μ₀ hμ₀ hb' h₀.1 hb, h₀.2.2 (hb0.trans_lt hb)]))]
        with μ ⟨hμ, hgμ⟩
      exact (hsol i μ hμ).lt_of_pos (hgap_anti i μ hμ) hb' hgμ
    · rcases lt_or_ge C b with hCb | hbC
      · filter_upwards [Ioi_mem_nhds hμ₀] with μ hμ using (hsol i μ hμ).1.2.trans_lt hCb
      have hb' : b ∈ Icc 0 C := ⟨h₀.1.1.trans hb.le, hbC⟩
      filter_upwards [hev b _ (Iio_mem_nhds
        ((hgap_anti i μ₀ hμ₀ h₀.1 hb' hb).trans_le h₀.2.1))] with μ ⟨hμ, hgμ⟩
      exact (hsol i μ hμ).lt_of_neg (hgap_anti i μ hμ) hb' (h₀.1.1.trans_lt hb) hgμ
  -- At high price `B M`, nobody buys; at low price `μ_lo`, everyone buys over `C / 2`.
  set M := ∑ i, derivWithin (G.utility i) (Ici 0) 0 + 1
  have hM : ∀ i, derivWithin (G.utility i) (Ici 0) 0 < M := fun i => by
    linarith [Finset.single_le_sum (fun j _ => ((hU j).derivWithin_pos le_rfl).le)
      (Finset.mem_univ i)]
  have hM_pos : 0 < M := ((hU (Classical.arbitrary ι)).derivWithin_pos le_rfl).trans (hM _)
  have hμ_hi : 0 < B M := hD.priceScale_pos hM_pos
  have hsum_hi : ∑ i, sol i (B M) < C :=
    (Finset.sum_nonpos fun i _ => (hsol i _ hμ_hi).le_of_neg (hgap_anti i _ hμ_hi) ⟨le_rfl, hC.le⟩
      (by
        simp only [gap, zero_div, sub_zero, mul_one, mul_zero, add_zero, B, Λ]
        rw [hD.invPriceScale_priceScale hM_pos]
        linarith [hM i])).trans_lt hC
  obtain ⟨i₁, hi₁⟩ := Finite.exists_min fun i => derivWithin (G.utility i) (Ici 0) (C / 2)
  set m := derivWithin (G.utility i₁) (Ici 0) (C / 2)
  have hm : 0 < m := (hU i₁).derivWithin_pos (by positivity)
  set μ_lo := B (m / 2) / 2
  have hμ_lo : 0 < μ_lo := half_pos (hD.priceScale_pos (half_pos hm))
  have hΛ2 : Λ (2 * μ_lo) = m / 2 := by
    rw [show 2 * μ_lo = B (m / 2) by ring]
    exact hD.invPriceScale_priceScale (half_pos hm)
  have htan : μ_lo * deriv Λ μ_lo ≤ Λ (2 * μ_lo) - Λ μ_lo := by
    have h := hΛ_conv.neg.le_add_mul_of_hasDerivWithinAt (y := 2 * μ_lo) hμ_lo
      (by simpa using hμ_lo)
      ((hΛ_diff _ hμ_lo).differentiableAt (Ioi_mem_nhds hμ_lo)).hasDerivAt.neg.hasDerivWithinAt
    simp only [Pi.neg_apply] at h; linarith
  have hsum_lo : C < ∑ i, sol i μ_lo := by
    have hgt : ∀ i, C / 2 < sol i μ_lo := fun i =>
      (hsol i _ hμ_lo).lt_of_pos (hgap_anti i _ hμ_lo) ⟨by positivity, by linarith⟩ (by
        simp only [gap, show C / 2 / C = 1 / 2 by field_simp]
        linarith [hi₁ i, (hD.invPriceScale_spec hμ_lo).1])
    have hcard' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    calc C ≤ Fintype.card ι * (C / 2) := by nlinarith
      _ = ∑ _i : ι, C / 2 := by simp
      _ < ∑ i, sol i μ_lo := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hgt i
  -- Intermediate value theorem for aggregate demand `∑ i, sol i μ` in `μ`.
  have hsub : uIcc μ_lo (B M) ⊆ Ioi 0 := fun μ hμ => (lt_min hμ_lo hμ_hi).trans_le hμ.1
  obtain ⟨μs, hμs_mem, hμs : ∑ i, sol i μs = C⟩ := intermediate_value_uIcc
    (continuousOn_finsetSum _ fun i _ => (hsol_cont i).mono hsub)
    (Set.mem_uIcc.2 (Or.inr ⟨hsum_hi.le, hsum_lo.le⟩) : C ∈ uIcc _ _)
  have hμs_pos : 0 < μs := hsub hμs_mem
  set θs : ι → ℝ := fun i => μs * sol i μs
  have hμ_θs : (∑ i, θs i) / C = μs := by
    simp only [θs, ← Finset.mul_sum, hμs, mul_div_cancel_right₀ _ hC.ne']
  have halloc : ∀ i, G.allocation θs i = sol i μs := fun i => by
    rw [G.allocation_eq_div_price hC.ne', KellyGame.price, hμ_θs]
    exact mul_div_cancel_left₀ _ hμs_pos.ne'
  have hkkt := fun θ => hD.isMarketNashEquilibrium_iff_kkt hcard hC hU (θ := θ)
  refine ⟨θs, (hkkt θs).2 ⟨fun i => mul_nonneg hμs_pos.le (hsol i μs hμs_pos).1.1, fun i => ?_,
    fun i => ?_, fun i _ => ?_⟩, fun θ hθ => ?_⟩
  · rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i), hμs]
    exact mul_pos hμs_pos (sub_pos.2 ((hsol i μs hμs_pos).lt_of_neg (hgap_anti i _ hμs_pos)
      ⟨hC.le, le_rfl⟩ hC (hgap_C i hμs_pos)))
  · rw [halloc, hμ_θs]; exact sub_nonpos.1 (hsol i μs hμs_pos).2.1
  · rw [halloc, hμ_θs]; exact sub_eq_zero.1 ((hsol i μs hμs_pos).2.2 (halloc i ▸ ‹_›))
  -- Uniqueness: any equilibrium allocates `sol i μ` at its own `μ`, and `μ = μs`.
  obtain ⟨hθ0, herase, hle, heq⟩ := (hkkt θ).1 hθ
  have hW := sum_pos_of_sum_erase_pos hθ0 herase
  set μ := (∑ j, θ j) / C
  have hμ : 0 < μ := div_pos hW hC
  have hd : ∀ i, G.allocation θ i = sol i μ := fun i =>
    IsKKTPoint.unique (hgap_anti i μ hμ) ⟨⟨G.allocation_nonneg hC.le hθ0 i,
      G.allocation_le_capacity hC.le hθ0 i⟩, sub_nonpos.2 (hle i), fun h => sub_eq_zero.2 (heq i h)⟩
      (hsol i μ hμ)
  have hsum : ∑ i, sol i μ = C := by
    simp only [← hd]; exact G.sum_allocation_eq_capacity hW.ne'
  have hdec : ∀ {μ₁ μ₂}, 0 < μ₁ → μ₁ < μ₂ → ∑ i, sol i μ₁ = C → ∑ i, sol i μ₂ < C :=
    fun {μ₁ μ₂} hμ₁ hlt hs => by
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
        (g := fun i => sol i μ₁) (by simpa [hs] using hC)
      exact hs ▸ Finset.sum_lt_sum (fun i _ => (hsol_anti i hμ₁ hlt).1)
        ⟨i₀, Finset.mem_univ _, (hsol_anti i₀ hμ₁ hlt).2 hi₀⟩
  have hμ_eq : μ = μs := by
    rcases lt_trichotomy μ μs with h | h | h
    · linarith [hdec hμ h hsum]
    · exact h
    · linarith [hdec hμs_pos h hμs]
  funext i
  have h : G.allocation θ i = θ i / μ := G.allocation_eq_div_price hC.ne' i
  rw [hd i, hμ_eq] at h
  simp only [θs, h, mul_div_cancel₀ _ hμs_pos.ne']

end NashEquilibrium

/-! ### Properties of `elasticityEfficiencyBound` (`G(c)`) -/

section ElasticityBound

@[simp]
theorem elasticityEfficiencyBound_one : elasticityEfficiencyBound 1 = 3 / 4 := by
  rw [elasticityEfficiencyBound_def, Real.sqrt_one]
  norm_num

/-- Equivalence with Eq. (21.38) of [Johari2007] (p. 558) for `c > 1`:
`G(c) = (2 c √c - 3 c + 1) / (c - 1) ^ 2`. -/
theorem elasticityEfficiencyBound_eq_of_one_lt {c : ℝ} (hc : 1 < c) :
    elasticityEfficiencyBound c = (2 * c * Real.sqrt c - 3 * c + 1) / (c - 1) ^ 2 := by
  rw [elasticityEfficiencyBound_def]
  set s := Real.sqrt c
  have hs_gt : 1 < s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hc
  have hs_sq : s ^ 2 = c := Real.sq_sqrt (by linarith)
  have hsub_ne : s - 1 ≠ 0 := by linarith
  have hadd_ne : s + 1 ≠ 0 := by linarith
  rw [← hs_sq]
  field_simp [hsub_ne, hadd_ne, (show s ^ 2 - 1 ≠ 0 by nlinarith)]
  ring

/-- `elasticityEfficiencyBound` (`G(c)`) is strictly decreasing on `[1, ∞)` ([Johari2007],
Figure 21.1, p. 558). -/
theorem elasticityEfficiencyBound_strictAntiOn :
    StrictAntiOn elasticityEfficiencyBound (Ici 1) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  rw [elasticityEfficiencyBound_def, elasticityEfficiencyBound_def]
  set s₁ := Real.sqrt c₁
  set s₂ := Real.sqrt c₂
  have hs₁_ge : 1 ≤ s₁ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hc₁
  have hs_lt : s₁ < s₂ := Real.sqrt_lt_sqrt (by linarith [mem_Ici.mp hc₁]) hlt
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (2 * s₁ + 1) * (s₂ + 1) ^ 2 - (2 * s₂ + 1) * (s₁ + 1) ^ 2 =
      (s₂ - s₁) * (2 * s₁ * s₂ + s₁ + s₂) := by ring
  have hpos : 0 < (s₂ - s₁) * (2 * s₁ * s₂ + s₁ + s₂) :=
    mul_pos (by linarith) (by nlinarith)
  linarith

theorem elasticityEfficiencyBound_le_three_fourths {c : ℝ} (hc : 1 ≤ c) :
    elasticityEfficiencyBound c ≤ 3 / 4 := by
  rw [← elasticityEfficiencyBound_one]
  exact elasticityEfficiencyBound_strictAntiOn.antitoneOn le_rfl hc hc

/-- Algebraic minimization of `F(y; c) = (1 - y)^2 / (1 + (c - 1) y) + y` on `[0, 1]`
([Johari2007], Eq. (21.37), p. 557). -/
private theorem elasticityEfficiencyBound_le_F {c y : ℝ} (hc : 1 ≤ c) (hy0 : 0 ≤ y) :
    elasticityEfficiencyBound c ≤ (1 - y) ^ 2 / (1 + (c - 1) * y) + y := by
  rw [elasticityEfficiencyBound_def]
  set s := Real.sqrt c
  have hs_sq : s ^ 2 = c := Real.sq_sqrt (by linarith)
  have hden1 : 0 < 1 + (c - 1) * y := by have := mul_nonneg (sub_nonneg.2 hc) hy0; linarith
  rw [div_add' _ _ _ hden1.ne', div_le_div_iff₀ (by positivity) hden1, ← hs_sq]
  -- cross-multiplied, the gap is the perfect square `s² ((s + 1) y - 1)²`
  have hdiff : ((1 - y) ^ 2 + y * (1 + (s ^ 2 - 1) * y)) * (s + 1) ^ 2 -
      (2 * s + 1) * (1 + (s ^ 2 - 1) * y) = s ^ 2 * ((s + 1) * y - 1) ^ 2 := by ring
  linarith [mul_nonneg (sq_nonneg s) (sq_nonneg ((s + 1) * y - 1))]

end ElasticityBound

/-! ### Steps 7–8 of Theorem 21.10: optimality of proportional sharing -/

section EfficiencyOptimality

private def efficiencyRatioSet (D : ℝ → ℝ → ℝ) : Set ℝ :=
  { ρ : ℝ | ∃ (R : ℕ) (_ : 2 ≤ R) (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
    0 < G.capacity ∧
    (∀ r, IsAdmissibleUtility (G.utility r)) ∧
    (∀ r, 0 ≤ G.utility r 0) ∧
    G.IsSocialOptimum d ∧
    IsMarketNashEquilibrium D G θ ∧
    ρ = G.welfare (marketAllocation D G.capacity θ) / G.welfare d }

private theorem welfare_pos_of_isSocialOptimum {ι : Type*} [Fintype ι] [Nonempty ι]
    {G : KellyGame ι} {d : ι → ℝ} (hd : G.IsSocialOptimum d) (hC : 0 < G.capacity)
    (hU : ∀ r, IsAdmissibleUtility (G.utility r)) (hU0 : ∀ r, 0 ≤ G.utility r 0) :
    0 < G.welfare d := by
  classical
  have hsum_d : ∑ r, d r = G.capacity :=
    hd.sum_eq_capacity fun r => (hU r).strictMonoOn.mono fun _ hz => hz.1
  have hex_pos : ∃ r₀, 0 < d r₀ := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos (s := Finset.univ) fun r _ => hall r]
  obtain ⟨r₀, hr₀⟩ := hex_pos
  unfold KellyGame.welfare
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  have h0 : 0 < G.utility r₀ (d r₀) :=
    lt_of_le_of_lt (hU0 r₀) ((hU r₀).strictMonoOn le_rfl (hd.1.1 r₀) hr₀)
  have hrest : 0 ≤ ∑ r ∈ Finset.univ.erase r₀, G.utility r (d r) :=
    Finset.sum_nonneg fun r _ =>
      le_trans (hU0 r) ((hU r).strictMonoOn.monotoneOn le_rfl (hd.1.1 r) (hd.1.1 r))
  linarith

private theorem bddBelow_efficiencyRatioSet (D : ℝ → ℝ → ℝ) (hD : IsSmoothMarketClearing D) :
    BddBelow (efficiencyRatioSet D) := by
  refine ⟨0, ?_⟩
  rintro ρ ⟨R, hR, G, d, θ, hC, hU, hU0, hd, hne, rfl⟩
  have hfeas_ne := hD.isFeasibleAllocation_marketAllocation (by simpa using hR) hC
    hne.nonneg hne.exists_ne_zero
  have hw_ne_nonneg : 0 ≤ G.welfare (marketAllocation D G.capacity θ) :=
    Finset.sum_nonneg fun r _ => by
      have hmono := (hU r).strictMonoOn.monotoneOn le_rfl (hfeas_ne.1 r) (hfeas_ne.1 r)
      linarith [hU0 r]
  have : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp (by omega)
  exact div_nonneg hw_ne_nonneg (welfare_pos_of_isSocialOptimum hd hC hU hU0).le

private theorem nonempty_efficiencyRatioSet {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) :
    (efficiencyRatioSet D).Nonempty := by
  set G : KellyGame (Fin 2) := ⟨1, fun _ x => 1 * x⟩
  have hU : ∀ r : Fin 2, IsAdmissibleUtility (G.utility r) :=
    fun _ => KellyGame.isAdmissibleUtility_linear zero_lt_one
  obtain ⟨d, hd⟩ := KellyGame.exists_isSocialOptimum (G := G) zero_le_one
    (fun r => (hU r).continuousOn.mono fun _ hz => hz.1)
  obtain ⟨θ, hne, _⟩ := hD.existsUnique_isMarketNashEquilibrium (G := G) (by decide) zero_lt_one hU
  exact ⟨_, 2, le_rfl, G, d, θ, zero_lt_one, hU, fun _ => by simp [G], hd, hne, rfl⟩

/-- Lower bound on `efficiencyRatio D`: if every admissible nonnegative instance with `R ≥ 2` and
`C > 0` satisfies `b * G.welfare d ≤ G.welfare (marketAllocation D G.capacity θ)` at Nash
equilibrium `θ`, then `b ≤ efficiencyRatio D`. -/
theorem IsRegularMarketClearing.le_efficiencyRatio {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {b : ℝ}
    (hb : ∀ (R : ℕ), 2 ≤ R → ∀ (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
      0 < G.capacity → (∀ r, IsAdmissibleUtility (G.utility r)) → (∀ r, 0 ≤ G.utility r 0) →
      G.IsSocialOptimum d → IsMarketNashEquilibrium D G θ →
      b * G.welfare d ≤ G.welfare (marketAllocation D G.capacity θ)) :
    b ≤ efficiencyRatio D := by
  refine le_csInf (nonempty_efficiencyRatioSet hD) ?_
  rintro ρ ⟨R, hR, G, d, θ, hC, hU, hU0, hd, hne, rfl⟩
  have : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp (by omega)
  rw [le_div_iff₀ (welfare_pos_of_isSocialOptimum hd hC hU hU0)]
  exact hb R hR G d θ hC hU hU0 hd hne

/-- Upper-witness extraction from `efficiencyRatio D`: for any `t > efficiencyRatio D`, there
exists a finite admissible nonnegative instance whose Nash-to-optimum welfare ratio is strictly
below `t`. -/
theorem IsRegularMarketClearing.exists_nash_welfare_ratio_lt {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {t : ℝ} (ht : efficiencyRatio D < t) :
    ∃ (R : ℕ) (_ : 2 ≤ R) (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
      0 < G.capacity ∧
      (∀ r, IsAdmissibleUtility (G.utility r)) ∧
      (∀ r, 0 ≤ G.utility r 0) ∧
      G.IsSocialOptimum d ∧
      IsMarketNashEquilibrium D G θ ∧
      G.welfare (marketAllocation D G.capacity θ) / G.welfare d < t := by
  obtain ⟨ρ, ⟨R, hR, G, d, θ, hC, hU, hU0, hd, hne, rfl⟩, hlt⟩ :=
    (csInf_lt_iff (bddBelow_efficiencyRatioSet D hD.smooth) (nonempty_efficiencyRatioSet hD)).mp ht
  exact ⟨R, hR, G, d, θ, hC, hU, hU0, hd, hne, hlt⟩

/-- Step 7 of Theorem 21.10 ([Johari2007], p. 557): for every `D ∈ 𝒟` and `μ > 0`,
`efficiencyRatio D ≤ elasticityEfficiencyBound (μ * deriv Λ μ / Λ μ)`. -/
private theorem IsRegularMarketClearing.efficiencyRatio_le_elasticityEfficiencyBound
    {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) {μ : ℝ} (hμ : 0 < μ) :
    efficiencyRatio D ≤
      elasticityEfficiencyBound (μ * deriv (invPriceScale D) μ / invPriceScale D μ) := by
  obtain ⟨_, _, _, _, _, _, hΛ_elast⟩ := hD.priceScale_props
  set Λ := invPriceScale D
  have hΛμ_pos : 0 < Λ μ := (hD.invPriceScale_spec hμ).1
  set c := μ * deriv Λ μ / Λ μ
  have hc_ge : 1 ≤ c := (one_le_div hΛμ_pos).mpr (hΛ_elast μ hμ)
  set s := Real.sqrt c
  have hs_ge : 1 ≤ s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hc_ge
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge
  have hμd_eq : μ * deriv Λ μ = s ^ 2 * Λ μ := by
    rw [Real.sq_sqrt (by linarith), div_mul_cancel₀ _ hΛμ_pos.ne']
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set A := (s + 1) * Λ μ
  have hA_pos : 0 < A := by positivity
  set d₁ := 1 / (s + 1)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max s (s ^ 4 / ε)) 2)
  have hn_gt_s : s < (n : ℝ) := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hn)
  have hn_gt_err : s ^ 4 / ε < (n : ℝ) :=
    (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hn)
  have hn2 : 2 ≤ n := by exact_mod_cast ((le_max_right _ _).trans_lt hn).le
  have hn_pos : (0 : ℝ) < (n : ℝ) := hs_pos.trans hn_gt_s
  set d := s / ((n : ℝ) * (s + 1))
  set Den := (n : ℝ) * (s + 1) - s
  have hden_pos : 0 < Den := by dsimp only [Den]; nlinarith
  set α := Λ μ * (1 + s ^ 3 / Den)
  have hα_pos : 0 < α := by positivity
  have hα_le_A : α ≤ A := by
    have hdiv : s ^ 3 / Den ≤ s := (div_le_iff₀ hden_pos).2 (by dsimp only [Den]; nlinarith)
    dsimp only [α, A]; nlinarith
  set slope : Fin (n + 1) → ℝ := fun r => if r = 0 then A else α
  set alloc : Fin (n + 1) → ℝ := fun r => if r = 0 then d₁ else d
  set G_inst : KellyGame (Fin (n + 1)) := ⟨1, fun r x => slope r * x⟩
  set θ_inst : Fin (n + 1) → ℝ := fun r => μ * alloc r
  have hU_inst : ∀ r, IsAdmissibleUtility (G_inst.utility r) := fun r =>
    KellyGame.isAdmissibleUtility_linear (by dsimp only [slope]; split_ifs <;> assumption)
  have hθ0_inst : ∀ r, 0 ≤ θ_inst r := fun r => by
    dsimp only [θ_inst, alloc]; split_ifs <;> positivity
  have hnd : (n : ℝ) * d = s / (s + 1) := by dsimp only [d]; field_simp
  have hsum_alloc : ∑ r, alloc r = 1 := by
    simp only [Fin.sum_univ_succ, alloc, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hnd, d₁]
    field_simp [(by positivity : s + 1 ≠ 0)]; ring
  have hsum_θ_inst : ∑ r, θ_inst r = μ := by
    simp only [θ_inst, ← Finset.mul_sum, hsum_alloc, mul_one]
  have halloc_eq : ∀ r, G_inst.allocation θ_inst r = alloc r := fun r => by
    simp only [KellyGame.allocation, G_inst, hsum_θ_inst, θ_inst, one_mul,
      mul_div_cancel_left₀ _ hμ.ne']
  have hne_inst : IsMarketNashEquilibrium D G_inst θ_inst := by
    rw [hD.isMarketNashEquilibrium_iff_kkt (by simp; omega) zero_lt_one hU_inst]
    have hμ_eq : (∑ j, θ_inst j) / G_inst.capacity = μ := by simp [G_inst, hsum_θ_inst]
    have hfoc : ∀ r, derivWithin (G_inst.utility r) (Ici 0) (G_inst.allocation θ_inst r) *
          (1 - G_inst.allocation θ_inst r / G_inst.capacity) =
        Λ μ * (1 - G_inst.allocation θ_inst r / G_inst.capacity) +
          μ * deriv Λ μ * (G_inst.allocation θ_inst r / G_inst.capacity) := fun r => by
      rw [halloc_eq r,
        KellyGame.derivWithin_linear (by dsimp only [alloc]; split_ifs <;> positivity)]
      simp only [G_inst, slope, alloc, div_one, hμd_eq]
      split_ifs
      · dsimp only [A, d₁]; field_simp [(by positivity : s + 1 ≠ 0)]; ring
      · have hden_ne : Den ≠ 0 := hden_pos.ne'
        dsimp only [α, d]
        field_simp
        dsimp only [Den]; ring
    refine ⟨hθ0_inst, fun r => ?_, fun r => by rw [hμ_eq]; exact (hfoc r).le,
      fun r _ => by rw [hμ_eq]; exact hfoc r⟩
    have halloc_lt : alloc r < 1 := by
      dsimp only [alloc, d₁, d]; split_ifs <;> rw [div_lt_one (by positivity)] <;> nlinarith
    linarith [Finset.add_sum_erase Finset.univ θ_inst (Finset.mem_univ r),
      mul_lt_mul_of_pos_left halloc_lt hμ]
  set opt : Fin (n + 1) → ℝ := Pi.single 0 1
  have hopt_w : G_inst.welfare opt = A := by
    simp [KellyGame.welfare, Fin.sum_univ_succ, opt, G_inst, slope]
  have hopt_inst : G_inst.IsSocialOptimum opt := by
    refine ⟨⟨fun r => by by_cases hr : r = 0 <;> simp [opt, hr], by simp [opt, G_inst]⟩,
      fun x hx => ?_⟩
    rw [hopt_w]
    calc G_inst.welfare x ≤ ∑ r, A * x r := Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_right (by dsimp only [slope]; split_ifs <;> linarith) (hx.1 r)
      _ = A * ∑ r, x r := (Finset.mul_sum ..).symm
      _ ≤ A := by nlinarith [hx.2]
  refine (csInf_le (bddBelow_efficiencyRatioSet D hD.smooth)
    ⟨n + 1, by omega, G_inst, opt, θ_inst, zero_lt_one, hU_inst,
      fun _ => by simp [G_inst], hopt_inst, hne_inst, rfl⟩).trans_lt ?_
  rw [hD.marketAllocation_eq_kellyAllocation (by simp; omega) zero_lt_one hθ0_inst
    hne_inst.exists_ne_zero, KellyGame.welfare, hopt_w, elasticityEfficiencyBound_def]
  simp only [halloc_eq, Fin.sum_univ_succ, G_inst, slope, alloc, ↓reduceIte, Fin.succ_ne_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hratio_eq : (A * d₁ + (n : ℝ) * (α * d)) / A =
      (2 * s + 1) / (s + 1) ^ 2 + s ^ 4 / ((s + 1) ^ 2 * Den) := by
    rw [show (n : ℝ) * (α * d) = α * ((n : ℝ) * d) by ring, hnd]
    dsimp only [A, d₁, α]
    field_simp
    ring
  rw [show (2 * Real.sqrt c + 1) / (Real.sqrt c + 1) ^ 2 = (2 * s + 1) / (s + 1) ^ 2 from rfl,
    hratio_eq]
  have herr_lt : s ^ 4 / ((s + 1) ^ 2 * Den) < ε := by
    rw [div_lt_iff₀ (mul_pos (by positivity) hden_pos)]
    have h1 : s ^ 4 < ε * (n : ℝ) := by linarith [(div_lt_iff₀ hε).1 hn_gt_err]
    have h2 : (n : ℝ) ≤ (s + 1) ^ 2 * Den := by dsimp only [Den]; nlinarith
    nlinarith
  linarith

/-- **Upper bound on the efficiency of mechanisms in `𝒟`** ([Johari2007], §21.3,
Theorem 21.10(iii); [JohariTsitsiklis2009]): every regular smooth market-clearing
mechanism `D ∈ 𝒟` has worst-case price-anticipating Nash efficiency ratio at most `3 / 4`. -/
theorem IsRegularMarketClearing.efficiencyRatio_le_three_fourths {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) :
    efficiencyRatio D ≤ 3 / 4 := by
  obtain ⟨_, _, _, _, _, _, hΛ_elast⟩ := hD.priceScale_props
  exact (hD.efficiencyRatio_le_elasticityEfficiencyBound zero_lt_one).trans <|
    elasticityEfficiencyBound_le_three_fourths <|
      (one_le_div (hD.invPriceScale_spec zero_lt_one).1).2 (hΛ_elast 1 zero_lt_one)

/-- Any mechanism `D ∈ 𝒟` of the rescaled Kelly form `D(p, θ) = Δ * θ / p` (`Δ > 0`) achieves
exact worst-case efficiency ratio `3 / 4`. -/
private theorem IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_of_scaledKelly
    {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) {Δ : ℝ} (hΔ : 0 < Δ)
    (hD_eq : ∀ p, 0 < p → ∀ θ, 0 ≤ θ → D p θ = Δ * θ / p) :
    efficiencyRatio D = 3 / 4 := by
  have hB_eq : ∀ p, 0 < p → priceScale D p = p / Δ := fun p hp => by
    rw [priceScale, hD_eq p hp 1 zero_le_one, mul_one, inv_div]
  have hclear_eq : ∀ {R : ℕ}, 2 ≤ R → ∀ {C : ℝ}, 0 < C →
      ∀ {θ : Fin R → ℝ}, (∀ i, 0 ≤ θ i) → (∃ i, θ i ≠ 0) →
        clearingPrice D C θ = Δ * (∑ i, θ i) / C := fun {R} hR {C} hC {θ} hθ hne => by
    have hW_pos := sum_pos_of_nonneg_exists_ne_zero hθ hne
    rw [hD.clearingPrice_eq_iff_priceScale (by simpa using hR) hC hθ hne]
    exact ⟨by positivity, by rw [hB_eq _ (by positivity)]; field_simp [hΔ.ne', hC.ne']⟩
  refine le_antisymm hD.efficiencyRatio_le_three_fourths <|
    hD.le_efficiencyRatio fun R hR G d θ hC hU hU0 hd hne => ?_
  set w : Fin R → ℝ := fun r => Δ * θ r
  have halloc_scale : ∀ (θb : Fin R → ℝ), G.allocation (fun j => Δ * θb j) = G.allocation θb := by
    intro θb; funext r; simp only [KellyGame.allocation, ← Finset.mul_sum]
    by_cases hW : ∑ j, θb j = 0
    · simp [hW]
    · field_simp [hΔ.ne', hW]
  have hpay_eq : ∀ (r : Fin R) (θb : Fin R → ℝ), (∀ j, 0 ≤ θb j) → (∃ j, θb j ≠ 0) →
      marketPayoff D G θb r = G.payoff (fun j => Δ * θb j) r := fun r θb hθb0 hθbne => by
    have hW_pos := sum_pos_of_nonneg_exists_ne_zero hθb0 hθbne
    rw [marketPayoff_apply, KellyGame.payoff, halloc_scale,
      hD.marketAllocation_eq_kellyAllocation (by simpa using hR) hC hθb0 hθbne,
      hclear_eq hR hC hθb0 hθbne]
    simp only [KellyGame.allocation]
    congr 1; field_simp [hC.ne', hW_pos.ne']
  have hkelly_ne : G.IsNashEquilibrium w := by
    refine ⟨fun r => mul_nonneg hΔ.le (hne.nonneg r), fun r t ht0 => ?_⟩
    obtain ⟨k₀, hk₀_mem, hk₀_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (hne.sum_erase_pos hD (by simpa using hR) hC r).ne'
    have hnz_upd : ∃ j, Function.update θ r (t / Δ) j ≠ 0 :=
      ⟨k₀, by simp [Function.update_of_ne (Finset.ne_of_mem_erase hk₀_mem), hk₀_nz]⟩
    have hbr := hne.best_response r (t / Δ) (div_nonneg ht0 hΔ.le) hnz_upd
    rw [hpay_eq r _ (update_nonneg_and_sum hne.nonneg r (div_nonneg ht0 hΔ.le)).1 hnz_upd,
      hpay_eq r θ hne.nonneg hne.exists_ne_zero] at hbr
    have hupd_w : (fun j => Δ * Function.update θ r (t / Δ) j) = Function.update w r t := by
      funext j; by_cases hj : j = r
      · subst hj; simp [w, mul_div_cancel₀ _ hΔ.ne']
      · simp [w, hj]
    rwa [hupd_w] at hbr
  rw [hD.marketAllocation_eq_kellyAllocation (by simpa using hR) hC hne.nonneg hne.exists_ne_zero,
    ← halloc_scale θ]
  exact hkelly_ne.three_fourths_welfare_le hC hU hU0 hd.1

/-- **Johari–Tsitsiklis optimality of proportional sharing** ([Johari2007], §21.3,
Theorem 21.10(iii); [JohariTsitsiklis2009]): for any regular smooth market-clearing
mechanism `D ∈ 𝒟`, its worst-case Nash efficiency ratio equals `3 / 4` if and only if `D` is
Kelly's proportional sharing mechanism up to a positive scalar factor `Δ > 0`, i.e.,
`D(p, θ) = Δ * θ / p` for all `p > 0` and `θ ≥ 0`. -/
theorem IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_iff {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) :
    efficiencyRatio D = 3 / 4 ↔
      ∃ Δ > 0, ∀ p, 0 < p → ∀ θ, 0 ≤ θ → D p θ = Δ * θ / p := by
  refine ⟨fun heq34 => ?_, fun ⟨Δ, hΔ, hD_eq⟩ =>
    hD.efficiencyRatio_eq_three_fourths_of_scaledKelly hΔ hD_eq⟩
  obtain ⟨_, _, _, _, _, hΛ_diff, hΛ_elast⟩ := hD.priceScale_props
  set Λ := invPriceScale D
  have hΨ_eq_one : ∀ μ, 0 < μ → μ * deriv Λ μ = Λ μ := fun μ hμ => by
    have hΛμ_pos : 0 < Λ μ := (hD.invPriceScale_spec hμ).1
    have hge1 : 1 ≤ μ * deriv Λ μ / Λ μ := (one_le_div hΛμ_pos).2 (hΛ_elast μ hμ)
    refine (div_eq_one_iff_eq hΛμ_pos.ne').1 <| le_antisymm (not_lt.1 fun hgt1 => ?_) hge1
    have hlt := elasticityEfficiencyBound_strictAntiOn le_rfl hge1 hgt1
    rw [elasticityEfficiencyBound_one] at hlt
    linarith [hD.efficiencyRatio_le_elasticityEfficiencyBound hμ]
  set q : ℝ → ℝ := fun μ => Λ μ / μ
  have hq_deriv_zero : EqOn (deriv q) 0 (Ioi 0) := fun μ (hμ : 0 < μ) => by
    have hdΛ := ((hΛ_diff μ hμ).differentiableAt (Ioi_mem_nhds hμ)).hasDerivAt
    have hdq : HasDerivAt q ((deriv Λ μ * μ - Λ μ * 1) / μ ^ 2) μ :=
      hdΛ.div (hasDerivAt_id' μ) hμ.ne'
    rw [hdq.deriv, Pi.zero_apply, show deriv Λ μ * μ - Λ μ * 1 = 0 by linarith [hΨ_eq_one μ hμ],
      zero_div]
  have hq_diff : DifferentiableOn ℝ q (Ioi 0) :=
    hΛ_diff.div differentiableOn_id fun μ hμ => (mem_Ioi.1 hμ).ne'
  set Δ := Λ 1
  have hΔ_pos : 0 < Δ := (hD.invPriceScale_spec zero_lt_one).1
  have hΛ_lin : ∀ μ, 0 < μ → Λ μ = Δ * μ := fun μ hμ => by
    have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hq_diff
      hq_deriv_zero hμ (zero_lt_one : (1 : ℝ) ∈ Ioi 0)
    exact (div_eq_iff hμ.ne').1 (by simpa only [q, div_one] using hconst)
  refine ⟨Δ, hΔ_pos, fun p hp θ hθ => ?_⟩
  have hBp : priceScale D p = p / Δ := by
    have h1 := hΛ_lin (priceScale D p) (hD.priceScale_pos hp)
    dsimp only [Λ] at h1
    rw [hD.invPriceScale_priceScale hp] at h1
    field_simp [hΔ_pos.ne']; linarith
  rw [hD.demand_eq_div_priceScale hp hθ, hBp]
  field_simp [hp.ne', hΔ_pos.ne']

end EfficiencyOptimality

/-! ### Power-elasticity mechanisms `D(p, θ) = θ * p ^ (-1 / c)` (Example 21.9, Ex. 21.1–21.2) -/

section PowerElasticity

private theorem existsUnique_clearingPrice_powerElasticity {ι : Type*} [Fintype ι] {c : ℝ}
    (hc : 0 < c) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    (0 < ((∑ i, θ i) / C) ^ c ∧
        ∑ i, powerElasticityMechanism c (((∑ i, θ i) / C) ^ c) (θ i) = C) ∧
      ∀ p, 0 < p ∧ ∑ i, powerElasticityMechanism c p (θ i) = C →
        p = ((∑ i, θ i) / C) ^ c := by
  have hW_pos := sum_pos_of_nonneg_exists_ne_zero hθ hne
  refine ⟨⟨Real.rpow_pos_of_pos (div_pos hW_pos hC) c, ?_⟩, fun p ⟨hp, hsum⟩ => ?_⟩
  · simp only [powerElasticityMechanism_apply, ← Finset.sum_mul]
    rw [← Real.rpow_mul (div_pos hW_pos hC).le, show c * (-1 / c) = -1 by field_simp [hc.ne'],
      Real.rpow_neg_one]
    field_simp [hW_pos.ne', hC.ne']
  · simp only [powerElasticityMechanism_apply, ← Finset.sum_mul] at hsum
    have hp_rpow : p ^ (-1 / c) = ((∑ i, θ i) / C)⁻¹ := by
      rw [inv_div]; field_simp [hW_pos.ne'] at hsum ⊢; linarith
    have h1 := congrArg (· ^ (-c)) hp_rpow
    rw [← Real.rpow_mul hp.le, show -1 / c * -c = 1 by field_simp [hc.ne'], Real.rpow_one,
      Real.inv_rpow (div_pos hW_pos hC).le, Real.rpow_neg (div_pos hW_pos hC).le, inv_inv] at h1
    exact h1

/-- Every `powerElasticityMechanism c` (`c > 0`) is a smooth market-clearing mechanism
(`IsSmoothMarketClearing`). -/
theorem isSmoothMarketClearing_powerElasticity {c : ℝ} (hc : 0 < c) :
    IsSmoothMarketClearing (powerElasticityMechanism c) := by
  refine ⟨?_, fun p hp θ hθ => mul_nonneg hθ (Real.rpow_nonneg hp.le _), ?_⟩
  · rintro ⟨p, θ⟩ ⟨hp, _⟩
    have hp_pos : 0 < p := hp
    exact (differentiableAt_snd.mul (differentiableAt_fst.rpow_const (p := -1 / c)
      (Or.inl hp_pos.ne'))).differentiableWithinAt
  · intro R _ C hC θ hθ hne
    obtain ⟨hpStar, hu⟩ := existsUnique_clearingPrice_powerElasticity hc hC hθ hne
    exact ⟨((∑ r, θ r) / C) ^ c, hpStar, hu⟩

/-- Clearing price of `powerElasticityMechanism c` (`c > 0`):
`clearingPrice (powerElasticityMechanism c) C θ = ((∑ i, θ i) / C) ^ c` ([Johari2007],
Example 21.9, with the inverse exponent `c` of `B(p) = p ^ (1 / c)`). -/
theorem clearingPrice_powerElasticity {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    clearingPrice (powerElasticityMechanism c) C θ = ((∑ i, θ i) / C) ^ c := by
  rw [(isSmoothMarketClearing_powerElasticity hc).clearingPrice_eq_iff hcard hC hθ hne]
  exact (existsUnique_clearingPrice_powerElasticity hc hC hθ hne).1

/-- **Example 21.9** ([Johari2007], §21.3, p. 553): for every `c ≥ 1`,
`powerElasticityMechanism c` (`D(p, θ) = θ * p ^ (-1 / c)`) belongs to `𝒟`
(`IsRegularMarketClearing`). -/
theorem isRegularMarketClearing_powerElasticity {c : ℝ} (hc : 1 ≤ c) :
    IsRegularMarketClearing (powerElasticityMechanism c) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hpay {R : ℕ} (hR : 2 ≤ R) {C : ℝ} (hC : 0 < C) (u : ℝ → ℝ) {θ : Fin R → ℝ}
      (hθ : ∀ s, 0 ≤ θ s) (hne : ∃ s, θ s ≠ 0) (r : Fin R) :
      marketPayoff (powerElasticityMechanism c) ⟨C, fun _ => u⟩ θ r =
        u (C * θ r / ∑ s, θ s) - C ^ (1 - c) * (θ r * (∑ s, θ s) ^ (c - 1)) := by
    have hW_pos := sum_pos_of_nonneg_exists_ne_zero hθ hne
    have hp := clearingPrice_powerElasticity hc_pos (by simpa using hR) hC hθ hne
    have halloc : marketAllocation (powerElasticityMechanism c) C θ r = C * θ r / ∑ s, θ s := by
      rw [marketAllocation_apply, hp, powerElasticityMechanism_apply,
        ← Real.rpow_mul (div_pos hW_pos hC).le,
        show c * (-1 / c) = -1 by field_simp [hc_pos.ne'], Real.rpow_neg_one]
      field_simp [hW_pos.ne', hC.ne']
    rw [marketPayoff_apply, halloc, hp]
    congr 1
    rw [Real.div_rpow hW_pos.le hC.le, sub_eq_add_neg, Real.rpow_add hC, Real.rpow_one,
      Real.rpow_neg hC.le, sub_eq_add_neg, Real.rpow_add hW_pos, Real.rpow_neg_one]
    field_simp [(Real.rpow_pos_of_pos hC c).ne', hW_pos.ne']
  refine ⟨isSmoothMarketClearing_powerElasticity hc_pos, ?_, ?_, fun p hp d hd =>
    ⟨d * p ^ (1 / c), mul_nonneg hd (Real.rpow_nonneg hp.le _), by
      rw [powerElasticityMechanism_apply, mul_assoc, ← Real.rpow_add hp,
        show 1 / c + -1 / c = 0 by ring, Real.rpow_zero, mul_one]⟩⟩
  · intro R hR C hC u _ r θ hzero
    refine ((concaveOn_const (u C) (convex_Ioi 0)).sub
      (((convexOn_rpow hc).subset Ioi_subset_Ici_self (convex_Ioi 0)).smul
        (Real.rpow_nonneg hC.le (1 - c)))).congr fun t (ht_pos : 0 < t) => ?_
    obtain ⟨hupd0, hsum_t⟩ := update_nonneg_and_sum (θ := fun s => if s = r then 0 else θ s)
      (fun s => by
        split_ifs with hs
        · exact le_rfl
        · rw [hzero s hs]) r ht_pos.le
    have hupd_eq :
        Function.update θ r t = Function.update (fun s => if s = r then 0 else θ s) r t := by
      funext s; by_cases hs : s = r <;> simp [hs]
    rw [hupd_eq, hpay hR hC u hupd0 ⟨r, by simp [ht_pos.ne']⟩ r, Function.update_self]
    have herase0 : ∑ s ∈ Finset.univ.erase r, (if s = r then 0 else θ s) = 0 :=
      Finset.sum_eq_zero fun s hs => by
        simp [Finset.ne_of_mem_erase hs, hzero s (Finset.ne_of_mem_erase hs)]
    rw [hsum_t, herase0, add_zero, mul_div_cancel_right₀ _ ht_pos.ne',
      mul_comm t, ← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
    rfl
  · intro R hR C hC u hu r θ hθ ⟨s₀, hs₀_ne, hs₀_nz⟩
    set S := ∑ s ∈ Finset.univ.erase r, θ s
    have hS_pos : 0 < S :=
      (hθ s₀).lt_of_ne' hs₀_nz |>.trans_le <|
        Finset.single_le_sum (fun s _ => hθ s) (Finset.mem_erase.2 ⟨hs₀_ne, Finset.mem_univ _⟩)
    let shift : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ S
    have hshift_Ioi : Ici (0 : ℝ) ⊆ shift ⁻¹' Ioi 0 := fun t ht => by
      change 0 < t + S; linarith [mem_Ici.1 ht]
    have hshift_Ici : Ici (0 : ℝ) ⊆ shift ⁻¹' Ici 0 := fun t ht => (hshift_Ioi ht).le
    have hprop_conc : ConcaveOn ℝ (Ici 0) (fun t : ℝ => C * t / (t + S)) :=
      ((concaveOn_const C (convex_Ici 0)).sub
        ((((convexOn_zpow (-1)).comp_affineMap shift).subset hshift_Ioi (convex_Ici 0)).smul
          (by positivity : 0 ≤ C * S))).congr fun t (ht : 0 ≤ t) => by
        change C - C * S * (t + S) ^ (-1 : ℤ) = C * t / (t + S)
        rw [zpow_neg_one]; field_simp [(by linarith : t + S ≠ 0)]; ring
    have hg_conv : ConvexOn ℝ (Ici 0) (fun t : ℝ => t * (t + S) ^ (c - 1)) := by
      rcases le_or_gt c 2 with hc2 | hc2
      · refine ((((convexOn_rpow hc).comp_affineMap shift).subset hshift_Ici (convex_Ici 0)).sub
          ((((Real.concaveOn_rpow (p := c - 1) (by linarith) (by linarith)).comp_affineMap
            shift).subset hshift_Ici (convex_Ici 0)).smul hS_pos.le)).congr fun t (ht : 0 ≤ t) => ?_
        change (t + S) ^ c - S * (t + S) ^ (c - 1) = t * (t + S) ^ (c - 1)
        rw [show (t + S) ^ c = (t + S) ^ (c - 1) * (t + S) by
          rw [← Real.rpow_add_one (by linarith), sub_add_cancel]]
        ring
      · refine (convexOn_id (convex_Ici 0)).mul
          (((convexOn_rpow (by linarith : 1 ≤ c - 1)).comp_affineMap shift).subset
            hshift_Ici (convex_Ici 0))
          (fun _ ht => ht) (fun _ ht => Real.rpow_nonneg (by linarith [mem_Ici.1 ht]) _)
          (monotoneOn_id.monovaryOn fun x hx y hy hxy =>
            Real.rpow_le_rpow (by linarith [mem_Ici.1 hx]) (by linarith) (by linarith))
    have huf_conc : ConcaveOn ℝ (Ici 0) (fun t : ℝ => u (C * t / (t + S))) :=
      ⟨convex_Ici 0, fun x hx y hy a b ha hb hab =>
        have hfx : 0 ≤ C * x / (x + S) :=
          div_nonneg (mul_nonneg hC.le hx) (by linarith [mem_Ici.1 hx])
        have hfy : 0 ≤ C * y / (y + S) :=
          div_nonneg (mul_nonneg hC.le hy) (by linarith [mem_Ici.1 hy])
        (hu.concaveOn.2 hfx hfy ha hb hab).trans <| hu.strictMonoOn.monotoneOn
          (add_nonneg (mul_nonneg ha hfx) (mul_nonneg hb hfy))
          (div_nonneg (mul_nonneg hC.le (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)))
            (by simp only [smul_eq_mul]; nlinarith [mem_Ici.1 hx, mem_Ici.1 hy]))
          (hprop_conc.2 hx hy ha hb hab)⟩
    refine (huf_conc.sub (hg_conv.smul (Real.rpow_nonneg hC.le (1 - c)))).congr
      fun t (ht0 : 0 ≤ t) => ?_
    obtain ⟨hupd0, hsum_t⟩ := update_nonneg_and_sum hθ r ht0
    rw [hpay hR hC u hupd0 ⟨s₀, by simp [Function.update_of_ne hs₀_ne, hs₀_nz]⟩ r,
      Function.update_self, hsum_t]
    rfl

private theorem invPriceScale_powerElasticity {c μ : ℝ} (hc : 1 ≤ c) (hμ : 0 < μ) :
    invPriceScale (powerElasticityMechanism c) μ = μ ^ c := by
  obtain ⟨hθ0, hne⟩ := vec2_zero_nonneg_and_ne hμ
  simp [invPriceScale, clearingPrice_powerElasticity (zero_lt_one.trans_le hc) le_rfl
    zero_lt_one hθ0 hne]

private theorem deriv_invPriceScale_powerElasticity {c μ : ℝ} (hc : 1 ≤ c) (hμ : 0 < μ) :
    deriv (invPriceScale (powerElasticityMechanism c)) μ = c * μ ^ (c - 1) := by
  have heq : EqOn (invPriceScale (powerElasticityMechanism c)) (fun y => y ^ c) (Ioi 0) :=
    fun y hy => invPriceScale_powerElasticity hc hy
  exact ((Real.hasDerivAt_rpow_const (Or.inl hμ.ne')).congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (Ioi_mem_nhds hμ))).deriv

/-- Pointwise bound for Exercise 21.2(b) ([Johari2007], p. 567): for admissible nonnegative `u`,
`c ≥ 1`, and `d, x ∈ [0, C]`,
`G(c) * u x ≤ u d + u'(d) * ((1 - d / C) / (1 + (c - 1) * (d / C))) * (x - d)`. -/
theorem pointwise_powerElasticity_bound {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    (hu0 : 0 ≤ u 0) {c C d x : ℝ} (hc : 1 ≤ c) (hC : 0 < C)
    (hd : d ∈ Icc 0 C) (hx : x ∈ Icc 0 C) :
    elasticityEfficiencyBound c * u x ≤
      u d + derivWithin u (Ici 0) d *
        ((1 - d / C) / (1 + (c - 1) * (d / C))) * (x - d) := by
  set γ := (1 - d / C) / (1 + (c - 1) * (d / C))
  have hdC_nonneg : 0 ≤ d / C := div_nonneg hd.1 hC.le
  have hden_ge : 1 ≤ 1 + (c - 1) * (d / C) := by nlinarith
  have hγ_nonneg : 0 ≤ γ := div_nonneg (sub_nonneg.2 ((div_le_one hC).2 hd.2)) (by linarith)
  have hγ_le_one : γ ≤ 1 := (div_le_one (by linarith)).2 (by nlinarith)
  have hux_nonneg : 0 ≤ u x := hu0.trans (hu.strictMonoOn.monotoneOn le_rfl hx.1 hx.1)
  have hG_le_one : elasticityEfficiencyBound c ≤ 1 :=
    (elasticityEfficiencyBound_le_three_fourths hc).trans (by norm_num)
  have htan := hu.le_add_derivWithin hd.1 hx.1
  rcases le_or_gt x d with hxd | hdx
  · nlinarith [hu.derivWithin_pos hd.1, mul_le_of_le_one_left hux_nonneg hG_le_one,
      mul_nonneg (mul_nonneg (hu.derivWithin_pos hd.1).le (sub_nonneg.2 hγ_le_one))
        (sub_nonneg.2 hxd)]
  · have hx_pos : 0 < x := hd.1.trans_lt hdx
    set y := d / x
    have hy0 : 0 ≤ y := div_nonneg hd.1 hx_pos.le
    have hy_lt1 : y < 1 := (div_lt_one hx_pos).2 hdx
    have hdC_le_y : d / C ≤ y := div_le_div_of_nonneg_left hd.1 hx_pos hx.2
    set w := (1 - y) / (1 + (c - 1) * y)
    have hden_y : 0 < 1 + (c - 1) * y := by nlinarith
    have hw_le_one : w ≤ 1 := (div_le_one hden_y).2 (by nlinarith)
    have hw_le_γ : w ≤ γ := by
      rw [div_le_div_iff₀ hden_y (by linarith)]
      nlinarith
    have hud_ge : y * u x ≤ u d := by
      have hc0 := hu.concaveOn.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hx.1
        (sub_nonneg.2 hy_lt1.le) hy0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, y, div_mul_cancel₀ _ hx_pos.ne'] at hc0
      nlinarith
    have hF_eq : (1 - w) * y + w = (1 - y) ^ 2 / (1 + (c - 1) * y) + y := by
      dsimp only [w]; field_simp [hden_y.ne']; ring
    have hG_le : elasticityEfficiencyBound c * u x ≤ ((1 - w) * y + w) * u x :=
      mul_le_mul_of_nonneg_right (hF_eq ▸ elasticityEfficiencyBound_le_F hc hy0) hux_nonneg
    nlinarith [hu.strictMonoOn hd.1 hx.1 hdx,
      mul_le_mul_of_nonneg_left hud_ge (sub_nonneg.2 hw_le_one)]

/-- **First-order Nash equilibrium conditions for `powerElasticityMechanism c`** ([Johari2007],
Exercise 21.1(a), p. 567, specializing Eqs. (21.31)–(21.32) on p. 556 to `Λ(μ) = μ^c` and
`μ Λ'(μ) = c μ^c`): for `c ≥ 1`, `2 ≤ Fintype.card ι`, positive capacity, and admissible utilities,
`θ` is a Nash equilibrium iff `θ ≥ 0`, every user faces positive competing bids, and with
`μ = (∑ j, θ j) / C` and `d = G.allocation θ`,
`U_i'(d_i) (1 - d_i / C) ≤ μ^c (1 + (c - 1) (d_i / C))` for all `i`, with equality whenever
`d_i > 0` (at `d_i = 0`, this reduces to `U_i'(0) ≤ μ^c`, Eq. (21.32)). -/
theorem isMarketNashEquilibrium_powerElasticity_iff_kkt
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 1 ≤ c)
    (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) {θ : ι → ℝ} :
    IsMarketNashEquilibrium (powerElasticityMechanism c) G θ ↔
      (∀ i, 0 ≤ θ i) ∧
      (∀ i, 0 < ∑ j ∈ Finset.univ.erase i, θ j) ∧
      (∀ i, derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
          (1 - G.allocation θ i / G.capacity) ≤
        ((∑ j, θ j) / G.capacity) ^ c * (1 + (c - 1) * (G.allocation θ i / G.capacity))) ∧
      (∀ i, 0 < G.allocation θ i →
        derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
          (1 - G.allocation θ i / G.capacity) =
        ((∑ j, θ j) / G.capacity) ^ c * (1 + (c - 1) * (G.allocation θ i / G.capacity))) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [(isRegularMarketClearing_powerElasticity hc).isMarketNashEquilibrium_iff_kkt hcard hC hU]
  refine and_congr_right fun hθ0 => and_congr_right fun her => ?_
  set μ := (∑ j, θ j) / G.capacity
  have hμ_pos : 0 < μ := div_pos (sum_pos_of_sum_erase_pos hθ0 her) hC
  have hrhs_eq (y : ℝ) :
      invPriceScale (powerElasticityMechanism c) μ * (1 - y / G.capacity) +
        μ * deriv (invPriceScale (powerElasticityMechanism c)) μ * (y / G.capacity) =
      μ ^ c * (1 + (c - 1) * (y / G.capacity)) := by
    rw [invPriceScale_powerElasticity hc hμ_pos, deriv_invPriceScale_powerElasticity hc hμ_pos,
      show μ * (c * μ ^ (c - 1)) = c * μ ^ c by
        rw [mul_left_comm, mul_comm μ, ← Real.rpow_add_one hμ_pos.ne', sub_add_cancel]]
    ring
  simp only [hrhs_eq]

/-- **Instance-wise welfare guarantee of `powerElasticityMechanism c`** ([Johari2007],
Exercises 21.1 and 21.2(a, b), p. 567): for every `c ≥ 1`, `2 ≤ Fintype.card ι`, positive
capacity, and nonnegative admissible utilities, every Nash equilibrium `θ` of
`powerElasticityMechanism c` achieves at least `elasticityEfficiencyBound c` times the aggregate
welfare of any feasible allocation `x`. -/
theorem IsMarketNashEquilibrium.elasticityEfficiencyBound_mul_welfare_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 1 ≤ c) {G : KellyGame ι}
    {θ : ι → ℝ} (hne : IsMarketNashEquilibrium (powerElasticityMechanism c) G θ)
    (hcard : 2 ≤ Fintype.card ι) (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) (hU0 : ∀ i, 0 ≤ G.utility i 0)
    {x : ι → ℝ} (hx : G.IsFeasibleAllocation x) :
    elasticityEfficiencyBound c * G.welfare x ≤
      G.welfare (marketAllocation (powerElasticityMechanism c) G.capacity θ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hθ0, herase, hle, heq⟩ :=
    (isMarketNashEquilibrium_powerElasticity_iff_kkt hc hcard hC hU).1 hne
  rw [(isRegularMarketClearing_powerElasticity hc).marketAllocation_eq_kellyAllocation
    hcard hC hθ0 hne.exists_ne_zero]
  set C := G.capacity
  set d := G.allocation θ
  have hW_pos := sum_pos_of_sum_erase_pos hθ0 herase
  have hsum_d : ∑ i, d i = C := G.sum_allocation_eq_capacity hW_pos.ne'
  have hd_feas : G.IsFeasibleAllocation d := G.isFeasibleAllocation_allocation hC.le hθ0
  set lam := ((∑ j, θ j) / C) ^ c
  set modDeriv : ι → ℝ := fun i =>
    derivWithin (G.utility i) (Ici 0) (d i) * ((1 - d i / C) / (1 + (c - 1) * (d i / C)))
  have hden_pos : ∀ i, 0 < 1 + (c - 1) * (d i / C) := fun i => by
    nlinarith [div_nonneg (hd_feas.1 i) hC.le]
  have hvi : ∑ i, modDeriv i * (x i - d i) ≤ 0 :=
    calc ∑ i, modDeriv i * (x i - d i)
        ≤ ∑ i, lam * (x i - d i) := Finset.sum_le_sum fun i _ => by
          rcases (hd_feas.1 i).eq_or_lt with hi0 | hi_pos
          · rw [← hi0, sub_zero]
            exact mul_le_mul_of_nonneg_right
              (by
                dsimp only [modDeriv]
                rw [← mul_div_assoc, div_le_iff₀ (hden_pos i)]
                linarith [hle i])
              (hx.1 i)
          · rw [show modDeriv i = lam by
              dsimp only [modDeriv]
              rw [← mul_div_assoc, div_eq_iff (hden_pos i).ne']
              linarith [heq i hi_pos]]
      _ = lam * (∑ i, x i - ∑ i, d i) := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (Real.rpow_nonneg (div_pos hW_pos hC).le c) (by linarith [hx.2])
  have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    pointwise_powerElasticity_bound (hU i) (hU0 i) hc hC
      ⟨hd_feas.1 i, G.isFeasibleAllocation_le_capacity hd_feas i⟩
      ⟨hx.1 i, G.isFeasibleAllocation_le_capacity hx i⟩
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_pt
  change elasticityEfficiencyBound c * ∑ i, G.utility i (x i) ≤ ∑ i, G.utility i (d i)
  linarith

/-- **Exact worst-case efficiency of `powerElasticityMechanism c`** ([Johari2007], Exercise 21.2(c),
pp. 567–568): for every `c ≥ 1`, `efficiencyRatio (powerElasticityMechanism c) = G(c)`. -/
theorem efficiencyRatio_powerElasticity {c : ℝ} (hc : 1 ≤ c) :
    efficiencyRatio (powerElasticityMechanism c) = elasticityEfficiencyBound c := by
  have hreg := isRegularMarketClearing_powerElasticity hc
  refine le_antisymm ?_ (hreg.le_efficiencyRatio fun R hR G d θ hC hU hU0 hd hne =>
    hne.elasticityEfficiencyBound_mul_welfare_le hc (by simpa using hR) hC hU hU0 hd.1)
  have h1 := hreg.efficiencyRatio_le_elasticityEfficiencyBound (μ := 1) zero_lt_one
  rw [invPriceScale_powerElasticity hc zero_lt_one,
    deriv_invPriceScale_powerElasticity hc zero_lt_one] at h1
  simpa only [Real.one_rpow, one_mul, mul_one, div_one] using h1

end PowerElasticity

end Cslib.GameTheory
