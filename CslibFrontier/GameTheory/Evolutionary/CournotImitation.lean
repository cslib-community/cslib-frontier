/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Basic
public import CslibFrontier.Probability.MarkovChain.StochasticStability
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Order.Monotone.Basic
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Probability.IID.Fintype
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vega-Redondo (1997) imitation dynamics in symmetric Cournot oligopoly

This module formalizes Vega-Redondo's theorem [VegaRedondo1997] that **imitate-the-best dynamics
with inertia and rare independent experimentation select the Walrasian outcome** in a symmetric
Cournot oligopoly, rather than the symmetric Cournot–Nash equilibrium.

## Model and results

1. **Symmetric Cournot oligopoly (`CournotOligopoly`):**
   `n ≥ 2` firms simultaneously choose outputs from a nonempty finite grid `Γ ⊆ [0, ∞)`, facing
   strictly decreasing inverse demand `P : ℝ → ℝ` on `[0, ∞)` and common cost `C : ℝ → ℝ`.
   * `IsWalrasianOutput`: `q^W ∈ Γ` maximizes price-taking profit `P(n * q^W) * q - C(q)` over `Γ`.
   * `IsSymmetricCournotNash`: `(q^CN, …, q^CN)` is a symmetric pure Nash equilibrium of the
     `n`-firm quantity-competition game.
   * For linear demand `P(Q) = a - b * Q` (`b > 0`) and constant marginal cost `C(q) = c * q`
     (`c < a`), `q^W = (a - c) / (b * n)` and `q^CN = (a - c) / (b * (n + 1))` satisfy
     `q^W ≠ q^CN` (`walrasian_ne_cournotNash_linear`).

2. **Vega-Redondo's Relative-Profit Lemma (`profit_lt_walrasian_of_two_output`):**
   Following Schaffer's finite-population ESS insight ([Schaffer1989]; [VegaRedondo1997], Lemma 1),
   in any two-output profile where `k ∈ {1, …, n - 1}` firms play `q^W` and `n - k` firms play
   `q ≠ q^W`, every firm playing `q^W` earns **strictly higher profit** than every firm playing `q`.

3. **Unperturbed imitate-the-best dynamics with inertia (`unperturbedChain`):**
   In each period, each firm independently keeps its current output with inertia probability
   `inertia ∈ (0, 1)` and otherwise imitates a uniformly chosen profit-maximizing firm
   (`bestFirms`).
   * The absorbing states are precisely the monomorphic profiles (`unperturbedChain_eq_pure_iff`).
   * Every state reaches a monomorphic profile in one step
     (`exists_unperturbed_step_to_monomorphic`), so the minimal nonempty closed sets are precisely
     the monomorphic singletons (`isMinimalClosed_unperturbedChain_iff`).

4. **Perturbed imitation and stochastic stability
   (`perturbedChain`, `vegaRedondo_isStochasticallyStable_iff`):**
   With independent per-firm mutation probability `ε ∈ (0, 1)` (uniform experimentation over `Γ`),
   `perturbedChain` is a regular perturbation of `unperturbedChain` with resistance equal to the
   number of mutating firms `mutCount` (`isRegularPerturbation_perturbedChain`).
   Because `coradius ≤ 1` and `2 ≤ radius` around the monomorphic Walrasian profile
   `(q^W, …, q^W)` (`coradius_monomorphic_le_one`, `two_le_radius_monomorphic`), Ellison's
   Radius–Coradius Theorem
   (`Cslib.Probability.MarkovChain.isStochasticallyStable_iff_eq_of_coradius_lt_radius`)
   yields **Vega-Redondo's Theorem**: `(q^W, …, q^W)` is the unique stochastically stable state,
   carrying limiting stationary mass `1` as `ε → 0⁺`.

## Main definitions

* `Cslib.GameTheory.CournotOligopoly`: symmetric `n`-firm Cournot oligopoly over a finite output
  grid `Γ`.
* `Cslib.GameTheory.CournotOligopoly.IsWalrasianOutput`,
  `Cslib.GameTheory.CournotOligopoly.IsSymmetricCournotNash`: Walrasian and Cournot–Nash outputs.
* `Cslib.GameTheory.CournotOligopoly.linearCournot`: linear-demand constant-marginal-cost family.
* `Cslib.GameTheory.CournotOligopoly.unperturbedChain`: unperturbed imitate-the-best Markov chain
  with inertia.
* `Cslib.GameTheory.CournotOligopoly.perturbedChain`,
  `Cslib.GameTheory.CournotOligopoly.mutCost`: perturbed imitation chain and mutation-count
  resistance.

## Main results

* `Cslib.GameTheory.CournotOligopoly.isWalrasianOutput_linearCournot`,
  `Cslib.GameTheory.CournotOligopoly.isSymmetricCournotNash_linearCournot`,
  `Cslib.GameTheory.CournotOligopoly.walrasian_ne_cournotNash_linear`: separation of Walrasian and
  Cournot–Nash outputs under linear demand.
* `Cslib.GameTheory.CournotOligopoly.profit_lt_walrasian_of_two_output`: Vega-Redondo's
  Relative-Profit Lemma ([VegaRedondo1997], Lemma 1; [Schaffer1989]).
* `Cslib.GameTheory.CournotOligopoly.unperturbedChain_eq_pure_iff`,
  `Cslib.GameTheory.CournotOligopoly.isMinimalClosed_unperturbedChain_iff`: absorbing states and
  minimal recurrent classes of unperturbed imitation.
* `Cslib.GameTheory.CournotOligopoly.vegaRedondo_tendsto_stationary_one`,
  `Cslib.GameTheory.CournotOligopoly.vegaRedondo_isStochasticallyStable_iff`,
  `Cslib.GameTheory.CournotOligopoly.exists_unique_stationary_vegaRedondo`: **Vega-Redondo's
  Theorem** ([VegaRedondo1997], Theorem 1).

## References

* [G. Ellison, *Basins of Attraction, Long-Run Stochastic Stability, and the Speed of Step-by-Step
  Evolution*][Ellison2000]
* [M. E. Schaffer, *Are Profit-Maximisers the Best Survivors?: A Darwinian Model of Economic
  Natural Selection*][Schaffer1989]
* [F. Vega-Redondo, *The Evolution of Walrasian Behavior*][VegaRedondo1997]
-/

public section

namespace Cslib.GameTheory

open Finset Filter Cslib.Probability Cslib.Probability.MarkovChain Cslib.Probability.PMF
open scoped ENNReal Topology unitInterval

/-- A symmetric `n`-firm Cournot oligopoly (`n ≥ 2`) on a finite nonnegative output grid `grid`,
with inverse demand `demand` strictly decreasing on `[0, ∞)` and common cost `cost`
([VegaRedondo1997], Section 2). -/
structure CournotOligopoly where
  /-- Number of competing firms (`n ≥ 2`). -/
  numFirms : ℕ
  /-- At least two firms compete. -/
  two_le_numFirms : 2 ≤ numFirms
  /-- Finite grid of feasible output levels. -/
  grid : Finset ℝ
  /-- The output grid is nonempty. -/
  grid_nonempty : grid.Nonempty
  /-- Feasible outputs are nonnegative. -/
  grid_nonneg : ∀ q ∈ grid, 0 ≤ q
  /-- Inverse demand (market price) function `P(Q)`. -/
  demand : ℝ → ℝ
  /-- Inverse demand is strictly decreasing on `[0, ∞)`. -/
  demand_strictAnti : StrictAntiOn demand (Set.Ici 0)
  /-- Common production cost function `C(q)`. -/
  cost : ℝ → ℝ

namespace CournotOligopoly

section Core

/-- Feasible individual output values in `G.grid`. -/
abbrev Output (G : CournotOligopoly) : Type := {q : ℝ // q ∈ G.grid}

/-- Output profiles across all `G.numFirms` firms. -/
abbrev State (G : CournotOligopoly) : Type := Fin G.numFirms → G.Output

instance instNonemptyOutput (G : CournotOligopoly) : Nonempty G.Output :=
  ⟨⟨G.grid_nonempty.choose, G.grid_nonempty.choose_spec⟩⟩

theorem neZero_numFirms (G : CournotOligopoly) : NeZero G.numFirms :=
  ⟨by
    have := G.two_le_numFirms
    omega⟩

/-- Total market output `∑ i, q_i` in state `s`. -/
@[expose] def totalOutput (G : CournotOligopoly) (s : G.State) : ℝ :=
  ∑ i : Fin G.numFirms, (s i : ℝ)

theorem totalOutput_nonneg (G : CournotOligopoly) (s : G.State) : 0 ≤ G.totalOutput s :=
  Finset.sum_nonneg fun i _ => G.grid_nonneg _ (s i).property

/-- Profit `P(∑_j q_j) * q_i - C(q_i)` earned by firm `i` in state `s`. -/
@[expose] def profit (G : CournotOligopoly) (s : G.State) (i : Fin G.numFirms) : ℝ :=
  G.demand (G.totalOutput s) * (s i : ℝ) - G.cost (s i : ℝ)

/-- The monomorphic profile in which every firm chooses output `q`. -/
@[expose] def monomorphic (G : CournotOligopoly) (q : G.Output) : G.State :=
  fun _ => q

/-- Predicate expressing that every firm chooses the same output in state `s`. -/
@[expose] def IsMonomorphic (G : CournotOligopoly) (s : G.State) : Prop :=
  ∃ q : G.Output, s = G.monomorphic q

theorem totalOutput_monomorphic (G : CournotOligopoly) (q : G.Output) :
    G.totalOutput (G.monomorphic q) = (G.numFirms : ℝ) * (q : ℝ) := by
  simp [totalOutput, monomorphic, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem totalOutput_update_monomorphic (G : CournotOligopoly) (q₀ : G.Output)
    (i : Fin G.numFirms) (q : G.Output) :
    G.totalOutput (Function.update (G.monomorphic q₀) i q) =
      ((G.numFirms : ℝ) - 1) * (q₀ : ℝ) + (q : ℝ) := by
  rw [totalOutput, Finset.sum_apply_update_eq_add_sub_of_mem (Finset.mem_univ i)
    (fun _ (x : G.Output) => (x : ℝ))]
  simp only [monomorphic, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `qW` is a **Walrasian output** if `qW ∈ G.grid` and `qW` maximizes price-taking profit
`P(n * qW) * q - C(q)` over `q ∈ G.grid` ([VegaRedondo1997], Section 2). -/
@[expose] def IsWalrasianOutput (G : CournotOligopoly) (qW : ℝ) : Prop :=
  qW ∈ G.grid ∧ ∀ q ∈ G.grid,
    G.demand ((G.numFirms : ℝ) * qW) * q - G.cost q ≤
      G.demand ((G.numFirms : ℝ) * qW) * qW - G.cost qW

/-- `qCN` is a **symmetric Cournot–Nash output** if `qCN ∈ G.grid` and no firm can strictly
increase its profit by unilaterally deviating from `(qCN, …, qCN)` to another output in
`G.grid`. -/
@[expose] def IsSymmetricCournotNash (G : CournotOligopoly) (qCN : ℝ) : Prop :=
  ∃ hq : qCN ∈ G.grid, ∀ i : Fin G.numFirms, ∀ q : G.Output,
    G.profit (Function.update (G.monomorphic ⟨qCN, hq⟩) i q) i ≤
      G.profit (G.monomorphic ⟨qCN, hq⟩) i

theorem isSymmetricCournotNash_iff (G : CournotOligopoly) (qCN : ℝ) :
    G.IsSymmetricCournotNash qCN ↔ qCN ∈ G.grid ∧ ∀ q ∈ G.grid,
      G.demand (((G.numFirms : ℝ) - 1) * qCN + q) * q - G.cost q ≤
        G.demand ((G.numFirms : ℝ) * qCN) * qCN - G.cost qCN := by
  have := G.neZero_numFirms
  constructor
  · rintro ⟨hq, hnash⟩
    refine ⟨hq, fun q hqg => ?_⟩
    have h0 := hnash ⟨0, Nat.pos_of_ne_zero (NeZero.ne G.numFirms)⟩ ⟨q, hqg⟩
    simpa only [profit, Function.update_self, totalOutput_update_monomorphic,
      totalOutput_monomorphic, monomorphic] using h0
  · rintro ⟨hq, hdev⟩
    refine ⟨hq, fun i q => ?_⟩
    simpa only [profit, Function.update_self, totalOutput_update_monomorphic,
      totalOutput_monomorphic, monomorphic] using hdev (q : ℝ) q.property

end Core

/-! ### Linear demand with constant marginal cost -/

section LinearDemand

/-- Symmetric `n`-firm Cournot oligopoly with linear inverse demand `P(Q) = a - b * Q` (`b > 0`)
and constant marginal cost `C(q) = c * q`. -/
@[expose] def linearCournot (n : ℕ) (hn : 2 ≤ n) (grid : Finset ℝ) (hne : grid.Nonempty)
    (hnn : ∀ q ∈ grid, 0 ≤ q) (a b c : ℝ) (hb : 0 < b) : CournotOligopoly where
  numFirms := n
  two_le_numFirms := hn
  grid := grid
  grid_nonempty := hne
  grid_nonneg := hnn
  demand Q := a - b * Q
  demand_strictAnti _ _ _ _ hxy := by nlinarith
  cost q := c * q

/-- Under linear demand `P(Q) = a - b * Q` (`b > 0`) and constant marginal cost `C(q) = c * q`,
the competitive output `(a - c) / (b * n)` is Walrasian whenever it lies on the grid. -/
theorem isWalrasianOutput_linearCournot {n : ℕ} (hn : 2 ≤ n) {grid : Finset ℝ}
    (hne : grid.Nonempty) (hnn : ∀ q ∈ grid, 0 ≤ q) {a b c : ℝ} (hb : 0 < b)
    (hmem : (a - c) / (b * (n : ℝ)) ∈ grid) :
    (linearCournot n hn grid hne hnn a b c hb).IsWalrasianOutput ((a - c) / (b * (n : ℝ))) := by
  refine ⟨hmem, fun q _ => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hden : b * (n : ℝ) ≠ 0 := (mul_pos hb hn_pos).ne'
  simp only [linearCournot]
  have hprice : a - b * ((n : ℝ) * ((a - c) / (b * (n : ℝ)))) = c := by
    field_simp [hden]
    ring
  rw [hprice]
  linarith

/-- Under linear demand `P(Q) = a - b * Q` (`b > 0`) and constant marginal cost `C(q) = c * q`,
the Cournot output `(a - c) / (b * (n + 1))` is a symmetric Cournot–Nash equilibrium whenever it
lies on the grid. -/
theorem isSymmetricCournotNash_linearCournot {n : ℕ} (hn : 2 ≤ n) {grid : Finset ℝ}
    (hne : grid.Nonempty) (hnn : ∀ q ∈ grid, 0 ≤ q) {a b c : ℝ} (hb : 0 < b)
    (hmem : (a - c) / (b * ((n : ℝ) + 1)) ∈ grid) :
    (linearCournot n hn grid hne hnn a b c hb).IsSymmetricCournotNash
      ((a - c) / (b * ((n : ℝ) + 1))) := by
  rw [isSymmetricCournotNash_iff]
  refine ⟨hmem, fun q _ => ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden : b * ((n : ℝ) + 1) ≠ 0 := (mul_pos hb hn1_pos).ne'
  let qCN := (a - c) / (b * ((n : ℝ) + 1))
  simp only [linearCournot]
  have hdiff : (a - b * ((n : ℝ) * qCN)) * qCN - c * qCN -
      ((a - b * (((n : ℝ) - 1) * qCN + q)) * q - c * q) = b * (q - qCN) ^ 2 := by
    dsimp only [qCN]
    field_simp [hden]
    ring
  nlinarith [sq_nonneg (q - qCN)]

/-- Whenever `c < a`, `0 < b`, and `2 ≤ n`, the Walrasian output `(a - c) / (b * n)` strictly
exceeds (hence differs from) the symmetric Cournot–Nash output `(a - c) / (b * (n + 1))`. -/
theorem walrasian_ne_cournotNash_linear {n : ℕ} (hn : 2 ≤ n) {a b c : ℝ} (hca : c < a)
    (hb : 0 < b) :
    (a - c) / (b * (n : ℝ)) ≠ (a - c) / (b * ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden1 : 0 < b * (n : ℝ) := mul_pos hb hn_pos
  have hden2 : 0 < b * ((n : ℝ) + 1) := mul_pos hb hn1_pos
  have hlt : (a - c) / (b * ((n : ℝ) + 1)) < (a - c) / (b * (n : ℝ)) := by
    rw [div_lt_div_iff₀ hden2 hden1]
    nlinarith [sub_pos.2 hca]
  exact hlt.ne'

end LinearDemand

/-! ### Vega-Redondo's Relative-Profit Lemma -/

section RelativeProfit

private theorem totalOutput_of_two_output (G : CournotOligopoly) {s : G.State} {qW q : ℝ}
    [DecidablePred fun i : Fin G.numFirms => (s i : ℝ) = qW]
    (htwo : ∀ i : Fin G.numFirms, (s i : ℝ) = qW ∨ (s i : ℝ) = q) :
    let k := (Finset.univ.filter fun i : Fin G.numFirms => (s i : ℝ) = qW).card
    G.totalOutput s = (k : ℝ) * qW + ((G.numFirms - k : ℕ) : ℝ) * q := by
  intro k
  let SW : Finset (Fin G.numFirms) := Finset.univ.filter fun i => (s i : ℝ) = qW
  rw [totalOutput, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => (s i : ℝ) = qW)]
  have hsum1 : ∑ i ∈ SW, (s i : ℝ) = (k : ℝ) * qW := by
    calc ∑ i ∈ SW, (s i : ℝ) = ∑ _i ∈ SW, qW :=
          Finset.sum_congr rfl fun i hi => (Finset.mem_filter.1 hi).2
      _ = (k : ℝ) * qW := by simp [k, SW, Finset.sum_const, nsmul_eq_mul]
  have hcard_not : (Finset.univ.filter fun i => ¬ (s i : ℝ) = qW).card = G.numFirms - k := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin G.numFirms))) (fun i => (s i : ℝ) = qW)
    rw [Finset.card_univ, Fintype.card_fin] at hadd
    change k + (Finset.univ.filter fun i => ¬ (s i : ℝ) = qW).card = G.numFirms at hadd
    omega
  have hsum2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ (s i : ℝ) = qW), (s i : ℝ) =
      ((G.numFirms - k : ℕ) : ℝ) * q := by
    calc ∑ i ∈ Finset.univ.filter (fun i => ¬ (s i : ℝ) = qW), (s i : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i => ¬ (s i : ℝ) = qW), q :=
          Finset.sum_congr rfl fun i hi => (htwo i).resolve_left (Finset.mem_filter.1 hi).2
      _ = ((G.numFirms - k : ℕ) : ℝ) * q := by
          simp [hcard_not, Finset.sum_const, nsmul_eq_mul]
  rw [show (Finset.univ.filter fun i : Fin G.numFirms => (s i : ℝ) = qW) = SW from rfl,
    hsum1, hsum2]

/-- **Vega-Redondo's Relative-Profit Lemma** ([VegaRedondo1997], Lemma 1; [Schaffer1989]):
in any two-output state where at least one firm `i₀` plays a Walrasian output `qW`, at least one
firm `j₀` plays `q ≠ qW`, and every firm plays either `qW` or `q`, the Walrasian firm `i₀` earns
**strictly higher profit** than the non-Walrasian firm `j₀`. -/
theorem profit_lt_walrasian_of_two_output (G : CournotOligopoly) {qW : ℝ}
    (hW : G.IsWalrasianOutput qW) {s : G.State} {q : ℝ} (hq : q ∈ G.grid) (hqne : q ≠ qW)
    (htwo : ∀ i : Fin G.numFirms, (s i : ℝ) = qW ∨ (s i : ℝ) = q)
    {i₀ j₀ : Fin G.numFirms} (hi₀ : (s i₀ : ℝ) = qW) (hj₀ : (s j₀ : ℝ) = q) :
    G.profit s j₀ < G.profit s i₀ := by
  classical
  let SW : Finset (Fin G.numFirms) := Finset.univ.filter fun i => (s i : ℝ) = qW
  let k : ℕ := SW.card
  have hk_le : k ≤ G.numFirms :=
    (Finset.card_filter_le (Finset.univ : Finset (Fin G.numFirms)) _).trans_eq (by simp)
  have hj_not_mem : j₀ ∉ SW := by simp [SW, hj₀, hqne]
  have hSW_lt : k < G.numFirms := by
    have hss : SW ⊂ Finset.univ := Finset.ssubset_univ_iff.2 fun h => by
      have : j₀ ∈ SW := h ▸ Finset.mem_univ j₀
      exact hj_not_mem this
    exact (Finset.card_lt_card hss).trans_eq (by simp)
  have hnk_pos : (0 : ℝ) < (G.numFirms - k : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hSW_lt
  have htotal : G.totalOutput s = (k : ℝ) * qW + ((G.numFirms - k : ℕ) : ℝ) * q :=
    totalOutput_of_two_output G htwo
  have hQ_sub : G.totalOutput s - (G.numFirms : ℝ) * qW =
      ((G.numFirms - k : ℕ) : ℝ) * (q - qW) := by
    have hnk_cast : (k : ℝ) + ((G.numFirms - k : ℕ) : ℝ) = (G.numFirms : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hk_le
    rw [htotal]
    linear_combination qW * hnk_cast
  have hQ_nonneg : 0 ≤ G.totalOutput s := G.totalOutput_nonneg s
  have hnW_nonneg : 0 ≤ (G.numFirms : ℝ) * qW :=
    mul_nonneg (Nat.cast_nonneg _) (G.grid_nonneg qW hW.1)
  have hT1 : 0 ≤ (G.demand ((G.numFirms : ℝ) * qW) * qW - G.cost qW) -
      (G.demand ((G.numFirms : ℝ) * qW) * q - G.cost q) :=
    sub_nonneg.2 (hW.2 q hq)
  have hT2 : 0 < (G.demand (G.totalOutput s) - G.demand ((G.numFirms : ℝ) * qW)) * (qW - q) := by
    rcases lt_or_gt_of_ne hqne with hlt | hgt
    · have hQ_lt : G.totalOutput s < (G.numFirms : ℝ) * qW := by nlinarith
      have hP_gt : G.demand ((G.numFirms : ℝ) * qW) < G.demand (G.totalOutput s) :=
        G.demand_strictAnti hQ_nonneg hnW_nonneg hQ_lt
      exact mul_pos (sub_pos.2 hP_gt) (sub_pos.2 hlt)
    · have hQ_gt : (G.numFirms : ℝ) * qW < G.totalOutput s := by nlinarith
      have hP_lt : G.demand (G.totalOutput s) < G.demand ((G.numFirms : ℝ) * qW) :=
        G.demand_strictAnti hnW_nonneg hQ_nonneg hQ_gt
      exact mul_pos_of_neg_of_neg (sub_neg.2 hP_lt) (sub_neg.2 hgt)
  have hdiff : G.profit s i₀ - G.profit s j₀ =
      ((G.demand ((G.numFirms : ℝ) * qW) * qW - G.cost qW) -
        (G.demand ((G.numFirms : ℝ) * qW) * q - G.cost q)) +
        (G.demand (G.totalOutput s) - G.demand ((G.numFirms : ℝ) * qW)) * (qW - q) := by
    simp only [profit, hi₀, hj₀]
    ring
  linarith

/-- Existence form of `profit_lt_walrasian_of_two_output` for `k ∈ {1, …, n - 1}` Walrasian
firms. -/
theorem exists_profit_lt_walrasian_of_card (G : CournotOligopoly) {qW : ℝ}
    (hW : G.IsWalrasianOutput qW) {s : G.State} {q : ℝ} (hq : q ∈ G.grid) (hqne : q ≠ qW)
    (htwo : ∀ i : Fin G.numFirms, (s i : ℝ) = qW ∨ (s i : ℝ) = q)
    {k : ℕ} [DecidablePred fun i : Fin G.numFirms => (s i : ℝ) = qW]
    (hk1 : 1 ≤ k) (hkn : k < G.numFirms)
    (hcard : (Finset.univ.filter fun i : Fin G.numFirms => (s i : ℝ) = qW).card = k) :
    ∃ i₀ j₀ : Fin G.numFirms, (s i₀ : ℝ) = qW ∧ (s j₀ : ℝ) = q ∧ G.profit s j₀ < G.profit s i₀ := by
  classical
  have hSW : (Finset.univ.filter fun i : Fin G.numFirms => (s i : ℝ) = qW).Nonempty := by
    rw [← Finset.card_pos, hcard]
    omega
  obtain ⟨i₀, hi₀⟩ := hSW
  have hi₀_eq : (s i₀ : ℝ) = qW := (Finset.mem_filter.1 hi₀).2
  have hSc : (Finset.univ.filter fun i : Fin G.numFirms => ¬ (s i : ℝ) = qW).Nonempty := by
    rw [← Finset.card_pos]
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin G.numFirms))) (fun i => (s i : ℝ) = qW)
    simp only [Finset.card_univ, Fintype.card_fin, hcard] at hadd
    omega
  obtain ⟨j₀, hj₀⟩ := hSc
  have hj₀_eq : (s j₀ : ℝ) = q := (htwo j₀).resolve_left (Finset.mem_filter.1 hj₀).2
  exact ⟨i₀, j₀, hi₀_eq, hj₀_eq, G.profit_lt_walrasian_of_two_output hW hq hqne htwo hi₀_eq hj₀_eq⟩

end RelativeProfit

/-! ### Unperturbed imitate-the-best dynamics with inertia -/

section UnperturbedDynamics

/-- Maximum profit earned across all firms in state `s`. -/
noncomputable def maxProfit (G : CournotOligopoly) (s : G.State) : ℝ :=
  haveI := G.neZero_numFirms
  Finset.univ.sup' Finset.univ_nonempty (fun i => G.profit s i)

/-- The nonempty finset of firms achieving the maximum profit in state `s`. -/
noncomputable def bestFirms (G : CournotOligopoly) (s : G.State) : Finset (Fin G.numFirms) :=
  open Classical in Finset.univ.filter fun i => G.profit s i = G.maxProfit s

theorem mem_bestFirms_iff (G : CournotOligopoly) (s : G.State) (i : Fin G.numFirms) :
    i ∈ G.bestFirms s ↔ G.profit s i = G.maxProfit s := by
  classical
  simp [bestFirms]

theorem profit_le_maxProfit (G : CournotOligopoly) (s : G.State) (i : Fin G.numFirms) :
    G.profit s i ≤ G.maxProfit s := by
  have := G.neZero_numFirms
  exact Finset.le_sup' (fun j => G.profit s j) (Finset.mem_univ i)

theorem bestFirms_nonempty (G : CournotOligopoly) (s : G.State) : (G.bestFirms s).Nonempty := by
  classical
  have := G.neZero_numFirms
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => G.profit s j)
  exact ⟨i, (G.mem_bestFirms_iff s i).2 hi.symm⟩

/-- Single-firm unperturbed imitation step with inertia probability `inertia ∈ (0, 1)`: with
probability `inertia` firm `i` retains `s i`, and with probability `1 - inertia` it imitates a
uniformly chosen firm in `bestFirms G s`. -/
noncomputable def imitateStep (G : CournotOligopoly) (inertia : ℝ) (h0 : 0 < inertia)
    (h1 : inertia < 1) (s : G.State) (i : Fin G.numFirms) : PMF G.Output :=
  (coin ⟨inertia, h0.le, h1.le⟩).bind fun keep =>
    if keep then PMF.pure (s i)
    else (uniformOfFinset (G.bestFirms s) (G.bestFirms_nonempty s)).map s

/-- Unperturbed imitate-the-best Markov chain with inertia across all `n` firms independently. -/
noncomputable def unperturbedChain (G : CournotOligopoly) (inertia : ℝ) (h0 : 0 < inertia)
    (h1 : inertia < 1) : MarkovChain G.State :=
  ⟨fun s => piFintype (G.imitateStep inertia h0 h1 s)⟩

theorem imitateStep_apply_ne_zero_iff (G : CournotOligopoly) (inertia : ℝ) (h0 : 0 < inertia)
    (h1 : inertia < 1) (s : G.State) (i : Fin G.numFirms) (q : G.Output) :
    G.imitateStep inertia h0 h1 s i q ≠ 0 ↔ q = s i ∨ ∃ j ∈ G.bestFirms s, s j = q := by
  rw [← PMF.mem_support_iff, imitateStep, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨b, hb, hbq⟩
    cases b
    · right
      simp only [Bool.false_eq_true, ↓reduceIte] at hbq
      rw [← PMF.bind_pure_comp, PMF.mem_support_bind_iff] at hbq
      obtain ⟨j, hj, hjq⟩ := hbq
      rw [mem_support_uniformOfFinset_iff] at hj
      exact ⟨j, hj, ((PMF.mem_support_pure_iff _ _).1 hjq).symm⟩
    · left
      simp only [↓reduceIte] at hbq
      exact (PMF.mem_support_pure_iff _ _).1 hbq
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · refine ⟨true, ?_, ?_⟩
      · simp only [PMF.mem_support_iff, coin_apply, ↓reduceIte]
        exact (ENNReal.ofReal_pos.2 h0).ne'
      · simp only [↓reduceIte, PMF.mem_support_pure_iff]
    · refine ⟨false, ?_, ?_⟩
      · simp only [PMF.mem_support_iff, coin_apply, Bool.false_eq_true, ↓reduceIte]
        exact (ENNReal.ofReal_pos.2 (sub_pos.2 h1)).ne'
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← PMF.bind_pure_comp, PMF.mem_support_bind_iff]
        exact ⟨j, (mem_support_uniformOfFinset_iff _ _).2 hj,
          (PMF.mem_support_pure_iff _ _).2 rfl⟩

theorem unperturbedChain_apply_ne_zero_iff (G : CournotOligopoly) (inertia : ℝ) (h0 : 0 < inertia)
    (h1 : inertia < 1) (s s' : G.State) :
    G.unperturbedChain inertia h0 h1 s s' ≠ 0 ↔
      ∀ i : Fin G.numFirms, s' i = s i ∨ ∃ j ∈ G.bestFirms s, s j = s' i := by
  change piFintype (G.imitateStep inertia h0 h1 s) s' ≠ 0 ↔ _
  rw [piFintype_apply, Finset.prod_ne_zero_iff]
  refine ⟨fun h i => (G.imitateStep_apply_ne_zero_iff inertia h0 h1 s i (s' i)).1
      (h i (Finset.mem_univ i)),
    fun h i _ => (G.imitateStep_apply_ne_zero_iff inertia h0 h1 s i (s' i)).2 (h i)⟩

theorem unperturbedChain_monomorphic_eq_pure (G : CournotOligopoly) (inertia : ℝ) (h0 : 0 < inertia)
    (h1 : inertia < 1) (q : G.Output) :
    G.unperturbedChain inertia h0 h1 (G.monomorphic q) = PMF.pure (G.monomorphic q) := by
  have hstep (i : Fin G.numFirms) :
      G.imitateStep inertia h0 h1 (G.monomorphic q) i = PMF.pure q := by
    rw [imitateStep]
    have hmap : (uniformOfFinset (G.bestFirms (G.monomorphic q))
        (G.bestFirms_nonempty (G.monomorphic q))).map (G.monomorphic q) = PMF.pure q := by
      ext x
      rw [← PMF.bind_pure_comp]
      change ((uniformOfFinset _ _).bind fun _ => PMF.pure q) x = PMF.pure q x
      rw [PMF.bind_const]
    rw [hmap]
    simp only [monomorphic, ite_self, PMF.bind_const]
  ext s'
  change piFintype (G.imitateStep inertia h0 h1 (G.monomorphic q)) s' =
    PMF.pure (G.monomorphic q) s'
  rw [piFintype_apply]
  by_cases hs : s' = G.monomorphic q
  · subst hs
    simp only [PMF.pure_apply, ↓reduceIte]
    exact Finset.prod_eq_one fun i _ => by
      rw [hstep i]
      simp [monomorphic, PMF.pure_apply]
  · simp only [PMF.pure_apply, hs, ↓reduceIte]
    have hne : ∃ i : Fin G.numFirms, s' i ≠ q := by
      by_contra hall
      push Not at hall
      exact hs (funext hall)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [hstep i]
      simp [PMF.pure_apply, hi])

theorem exists_unperturbed_step_to_monomorphic (G : CournotOligopoly) (inertia : ℝ)
    (h0 : 0 < inertia) (h1 : inertia < 1) (s : G.State) :
    ∃ q : G.Output, G.unperturbedChain inertia h0 h1 s (G.monomorphic q) ≠ 0 := by
  obtain ⟨j₀, hj₀⟩ := G.bestFirms_nonempty s
  refine ⟨s j₀, ?_⟩
  rw [G.unperturbedChain_apply_ne_zero_iff inertia h0 h1]
  intro i
  exact Or.inr ⟨j₀, hj₀, rfl⟩

/-- **Absorbing states of unperturbed imitation** are precisely the monomorphic profiles. -/
theorem unperturbedChain_eq_pure_iff (G : CournotOligopoly) (inertia : ℝ) (h0 : 0 < inertia)
    (h1 : inertia < 1) (s : G.State) :
    G.unperturbedChain inertia h0 h1 s = PMF.pure s ↔ G.IsMonomorphic s := by
  constructor
  · intro hpure
    obtain ⟨q, hq⟩ := G.exists_unperturbed_step_to_monomorphic inertia h0 h1 s
    have heq : G.monomorphic q = s := by
      have : PMF.pure s (G.monomorphic q) ≠ 0 := hpure ▸ hq
      simpa [PMF.pure_apply] using this
    exact ⟨q, heq.symm⟩
  · rintro ⟨q, rfl⟩
    exact G.unperturbedChain_monomorphic_eq_pure inertia h0 h1 q

/-- Every state reaches a monomorphic profile in one positive-probability step under
`unperturbedChain`. -/
theorem reflTransGen_unperturbed_to_monomorphic (G : CournotOligopoly) (inertia : ℝ)
    (h0 : 0 < inertia) (h1 : inertia < 1) (s : G.State) :
    ∃ q : G.Output,
      Relation.ReflTransGen (fun a b => G.unperturbedChain inertia h0 h1 a b ≠ 0) s
        (G.monomorphic q) := by
  obtain ⟨q, hq⟩ := G.exists_unperturbed_step_to_monomorphic inertia h0 h1 s
  exact ⟨q, Relation.ReflTransGen.single hq⟩

/-- A nonempty subset of states `C` is a **minimal closed (recurrent) class** of a Markov chain `P`
if `C` is closed under positive-probability transitions and contains no proper nonempty closed
subset. -/
@[expose] def IsMinimalClosedClass {S : Type*} (P : MarkovChain S) (C : Set S) : Prop :=
  (C.Nonempty ∧ ∀ x ∈ C, ∀ y, P x y ≠ 0 → y ∈ C) ∧
    ∀ C' : Set S, (C'.Nonempty ∧ ∀ x ∈ C', ∀ y, P x y ≠ 0 → y ∈ C') → C' ⊆ C → C' = C

/-- **Minimal recurrent classes of unperturbed imitation** are precisely the monomorphic
singletons `{G.monomorphic q}`. -/
theorem isMinimalClosed_unperturbedChain_iff (G : CournotOligopoly) (inertia : ℝ)
    (h0 : 0 < inertia) (h1 : inertia < 1) (C : Set G.State) :
    IsMinimalClosedClass (G.unperturbedChain inertia h0 h1) C ↔
      ∃ q : G.Output, C = {G.monomorphic q} := by
  constructor
  · rintro ⟨⟨⟨s, hsC⟩, hclosed⟩, hmin⟩
    obtain ⟨q, hstep⟩ := G.exists_unperturbed_step_to_monomorphic inertia h0 h1 s
    have hqC : G.monomorphic q ∈ C := hclosed s hsC _ hstep
    have hsing_closed : ({G.monomorphic q} : Set G.State).Nonempty ∧
        ∀ x ∈ ({G.monomorphic q} : Set G.State), ∀ y,
          G.unperturbedChain inertia h0 h1 x y ≠ 0 → y ∈ ({G.monomorphic q} : Set G.State) := by
      refine ⟨Set.singleton_nonempty _, ?_⟩
      rintro x rfl y hxy
      rw [G.unperturbedChain_monomorphic_eq_pure] at hxy
      simpa [PMF.pure_apply] using hxy
    exact ⟨q, (hmin {G.monomorphic q} hsing_closed (Set.singleton_subset_iff.2 hqC)).symm⟩
  · rintro ⟨q, rfl⟩
    refine ⟨⟨Set.singleton_nonempty _, ?_⟩, fun C' ⟨⟨x, hxC'⟩, _⟩ hsub => ?_⟩
    · rintro x rfl y hxy
      rw [G.unperturbedChain_monomorphic_eq_pure] at hxy
      simpa [PMF.pure_apply] using hxy
    · have hxq : x = G.monomorphic q := Set.mem_singleton_iff.1 (hsub hxC')
      exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 (hxq ▸ hxC'))

end UnperturbedDynamics

/-! ### Perturbed imitation dynamics and Vega-Redondo's Theorem -/

section PerturbedDynamics

private def clamp01 (ε : ℝ) : I :=
  ⟨max 0 (min ε 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem clamp01_eq_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    (clamp01 ε : ℝ) = ε := by
  simp only [clamp01, Set.mem_Ioo] at hε ⊢
  rw [min_eq_left hε.2.le, max_eq_right hε.1.le]

private noncomputable def perturbedStep (G : CournotOligopoly) (inertia : ℝ) (h0 : 0 < inertia)
    (h1 : inertia < 1) (ε : ℝ) (s : G.State) (i : Fin G.numFirms) : PMF G.Output :=
  (coin (clamp01 ε)).bind fun b =>
    if b then uniformOfFintype G.Output
    else G.imitateStep inertia h0 h1 s i

/-- Perturbed imitate-the-best Markov chain with independent per-firm mutation rate `ε`. -/
noncomputable def perturbedChain (G : CournotOligopoly) (inertia : ℝ) (h0 : 0 < inertia)
    (h1 : inertia < 1) (ε : ℝ) : MarkovChain G.State :=
  ⟨fun s => piFintype (G.perturbedStep inertia h0 h1 ε s)⟩

/-- Number of firms whose transition `s i → s' i` cannot arise without mutation. -/
noncomputable def mutCount (G : CournotOligopoly) (s s' : G.State) : ℕ :=
  open Classical in
  (Finset.univ.filter fun i : Fin G.numFirms =>
    ¬ (s' i = s i ∨ ∃ j ∈ G.bestFirms s, s j = s' i)).card

/-- Transition resistance equal to the number of mutating firms. -/
@[expose] noncomputable def mutCost (G : CournotOligopoly) (s s' : G.State) : ℕ∞ :=
  (G.mutCount s s' : ℕ∞)

@[simp] theorem mutCost_eq_natCast (G : CournotOligopoly) (s s' : G.State) :
    G.mutCost s s' = (G.mutCount s s' : ℕ∞) := rfl

private theorem perturbedStep_apply_toReal (G : CournotOligopoly) (inertia : ℝ) (h0 : 0 < inertia)
    (h1 : inertia < 1) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (s : G.State) (i : Fin G.numFirms)
    (q : G.Output) :
    (G.perturbedStep inertia h0 h1 ε s i q).toReal =
      (1 - ε) * (G.imitateStep inertia h0 h1 s i q).toReal +
        ε * (Fintype.card G.Output : ℝ)⁻¹ := by
  rw [perturbedStep, bind_apply_toReal, Fintype.sum_bool]
  simp only [coin_apply_toReal, clamp01_eq_of_mem_Ioo hε, ↓reduceIte, Bool.false_eq_true,
    uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  ring

theorem perturbedChain_pos (G : CournotOligopoly) (inertia : ℝ) (h0 : 0 < inertia)
    (h1 : inertia < 1) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (s s' : G.State) :
    0 < G.perturbedChain inertia h0 h1 ε s s' := by
  rw [← ENNReal.toReal_pos_iff]
  refine ⟨?_, PMF.apply_ne_top _ _⟩
  change 0 < (piFintype (G.perturbedStep inertia h0 h1 ε s) s').toReal
  rw [piFintype_apply, ENNReal.toReal_prod]
  refine Finset.prod_pos fun i _ => ?_
  rw [perturbedStep_apply_toReal G inertia h0 h1 hε s i (s' i)]
  have hcard_pos : (0 : ℝ) < Fintype.card G.Output := by exact_mod_cast Fintype.card_pos
  have h1m : 0 ≤ (1 - ε) * (G.imitateStep inertia h0 h1 s i (s' i)).toReal :=
    mul_nonneg (sub_nonneg.2 hε.2.le) ENNReal.toReal_nonneg
  have h2m : 0 < ε * (Fintype.card G.Output : ℝ)⁻¹ := mul_pos hε.1 (inv_pos.2 hcard_pos)
  linarith

/-- For every `ε ∈ (0, 1)`, `perturbedChain` has a unique stationary distribution. -/
theorem exists_unique_isStationary_perturbedChain (G : CournotOligopoly) (inertia : ℝ)
    (h0 : 0 < inertia) (h1 : inertia < 1) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃! π : PMF G.State, (G.perturbedChain inertia h0 h1 ε).IsStationary π :=
  exists_unique_isStationary_of_pow_pos (G.perturbedChain inertia h0 h1 ε) (K := 1) fun x y => by
    rw [pow_one]
    exact G.perturbedChain_pos inertia h0 h1 hε x y

private theorem tendsto_imitate_linear (p q : ℝ) :
    Tendsto (fun ε : ℝ => (1 - ε) * p + ε * q) (𝓝[>] 0) (𝓝 p) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun ε : ℝ => (1 - ε) * p) (𝓝[>] 0) (𝓝 p) := by
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).mul (tendsto_const_nhds (x := p))
  have h2 : Tendsto (fun ε : ℝ => ε * q) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hid.mul (tendsto_const_nhds (x := q))
  simpa only [add_zero] using h1.add h2

private theorem isRegularPerturbation_tendsto_zero (G : CournotOligopoly) (inertia : ℝ)
    (h0 : 0 < inertia) (h1 : inertia < 1) (s s' : G.State) :
    Tendsto (fun ε => (G.perturbedChain inertia h0 h1 ε s s').toReal) (𝓝[>] 0)
      (𝓝 (G.unperturbedChain inertia h0 h1 s s').toReal) := by
  have hcoord (i : Fin G.numFirms) :
      Tendsto (fun ε => (G.perturbedStep inertia h0 h1 ε s i (s' i)).toReal) (𝓝[>] 0)
        (𝓝 (G.imitateStep inertia h0 h1 s i (s' i)).toReal) := by
    have hlim := tendsto_imitate_linear
      (G.imitateStep inertia h0 h1 s i (s' i)).toReal (Fintype.card G.Output : ℝ)⁻¹
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (perturbedStep_apply_toReal G inertia h0 h1 hε s i (s' i)).symm
  have hprod : Tendsto
      (fun ε => ∏ i : Fin G.numFirms, (G.perturbedStep inertia h0 h1 ε s i (s' i)).toReal)
      (𝓝[>] 0) (𝓝 (∏ i : Fin G.numFirms, (G.imitateStep inertia h0 h1 s i (s' i)).toReal)) :=
    tendsto_finsetProd Finset.univ fun i _ => hcoord i
  have hcongr :
      (fun ε => ∏ i : Fin G.numFirms, (G.perturbedStep inertia h0 h1 ε s i (s' i)).toReal) =
        fun ε => (G.perturbedChain inertia h0 h1 ε s s').toReal := by
    ext ε
    change _ = (piFintype (G.perturbedStep inertia h0 h1 ε s) s').toReal
    rw [piFintype_apply, ENNReal.toReal_prod]
  have hlim_eq : (∏ i : Fin G.numFirms, (G.imitateStep inertia h0 h1 s i (s' i)).toReal) =
      (G.unperturbedChain inertia h0 h1 s s').toReal := by
    change _ = (piFintype (G.imitateStep inertia h0 h1 s) s').toReal
    rw [piFintype_apply, ENNReal.toReal_prod]
  rw [← hcongr, ← hlim_eq]
  exact hprod

private theorem isRegularPerturbation_scaling_finite (G : CournotOligopoly) (inertia : ℝ)
    (h0 : 0 < inertia) (h1 : inertia < 1) (s s' : G.State) (k : ℕ) (hk : G.mutCost s s' = k) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun ε => (G.perturbedChain inertia h0 h1 ε s s').toReal / ε ^ k)
        (𝓝[>] 0) (𝓝 L) := by
  classical
  have hk_eq : k = G.mutCount s s' := ENat.natCast_inj.mp hk.symm
  subst hk_eq
  let M : Finset (Fin G.numFirms) := Finset.univ.filter fun i : Fin G.numFirms =>
    ¬ (s' i = s i ∨ ∃ j ∈ G.bestFirms s, s j = s' i)
  have hM_card : M.card = G.mutCount s s' := rfl
  let L : ℝ := ((Fintype.card G.Output : ℝ)⁻¹) ^ M.card *
    ∏ i ∈ Mᶜ, (G.imitateStep inertia h0 h1 s i (s' i)).toReal
  have hcard_pos : (0 : ℝ) < Fintype.card G.Output := by exact_mod_cast Fintype.card_pos
  have hu_pos : ∀ i ∈ Mᶜ, 0 < (G.imitateStep inertia h0 h1 s i (s' i)).toReal := by
    intro i hi
    have hi' : s' i = s i ∨ ∃ j ∈ G.bestFirms s, s j = s' i := by
      by_contra hnot
      exact (Finset.mem_compl.1 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ i, hnot⟩)
    have hne0 := (G.imitateStep_apply_ne_zero_iff inertia h0 h1 s i (s' i)).2 hi'
    exact ENNReal.toReal_pos hne0 (PMF.apply_ne_top _ _)
  have hL_pos : 0 < L :=
    mul_pos (pow_pos (inv_pos.2 hcard_pos) _) (Finset.prod_pos fun i hi => hu_pos i hi)
  refine ⟨L, hL_pos, ?_⟩
  have hprod_compl : Tendsto (fun ε : ℝ =>
      ((Fintype.card G.Output : ℝ)⁻¹) ^ M.card *
        ∏ i ∈ Mᶜ, ((1 - ε) * (G.imitateStep inertia h0 h1 s i (s' i)).toReal +
          ε * (Fintype.card G.Output : ℝ)⁻¹)) (𝓝[>] 0) (𝓝 L) :=
    tendsto_const_nhds.mul (tendsto_finsetProd Mᶜ fun i _ =>
      tendsto_imitate_linear _ (Fintype.card G.Output : ℝ)⁻¹)
  refine hprod_compl.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  change _ = (piFintype (G.perturbedStep inertia h0 h1 ε s) s').toReal / ε ^ M.card
  rw [piFintype_apply, ENNReal.toReal_prod, ← Finset.prod_mul_prod_compl M]
  have hM_prod : ∏ i ∈ M, (G.perturbedStep inertia h0 h1 ε s i (s' i)).toReal =
      (ε * (Fintype.card G.Output : ℝ)⁻¹) ^ M.card := by
    calc ∏ i ∈ M, (G.perturbedStep inertia h0 h1 ε s i (s' i)).toReal
        = ∏ _i ∈ M, (ε * (Fintype.card G.Output : ℝ)⁻¹) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [perturbedStep_apply_toReal G inertia h0 h1 hε s i (s' i)]
          have hi' : ¬ (s' i = s i ∨ ∃ j ∈ G.bestFirms s, s j = s' i) :=
            (Finset.mem_filter.1 hi).2
          have hzero : G.imitateStep inertia h0 h1 s i (s' i) = 0 := by
            by_contra hne
            exact hi' ((G.imitateStep_apply_ne_zero_iff inertia h0 h1 s i (s' i)).1 hne)
          simp [hzero]
      _ = (ε * (Fintype.card G.Output : ℝ)⁻¹) ^ M.card := by rw [Finset.prod_const]
  have hMc_prod : ∏ i ∈ Mᶜ, (G.perturbedStep inertia h0 h1 ε s i (s' i)).toReal =
      ∏ i ∈ Mᶜ, ((1 - ε) * (G.imitateStep inertia h0 h1 s i (s' i)).toReal +
        ε * (Fintype.card G.Output : ℝ)⁻¹) :=
    Finset.prod_congr rfl fun i _ => perturbedStep_apply_toReal G inertia h0 h1 hε s i (s' i)
  rw [hM_prod, hMc_prod, mul_pow]
  have hεM : ε ^ M.card ≠ 0 := (pow_pos hε.1 _).ne'
  field_simp [hεM]

theorem isRegularPerturbation_perturbedChain (G : CournotOligopoly) (inertia : ℝ)
    (h0 : 0 < inertia) (h1 : inertia < 1) :
    IsRegularPerturbation (G.perturbedChain inertia h0 h1)
      (G.unperturbedChain inertia h0 h1) G.mutCost := by
  classical
  refine ⟨G.isRegularPerturbation_tendsto_zero inertia h0 h1, ?_,
    G.isRegularPerturbation_scaling_finite inertia h0 h1, ?_⟩
  · intro s s'
    rw [mutCost, Nat.cast_eq_zero, mutCount, Finset.card_filter_eq_zero_iff]
    simp only [Finset.mem_univ, true_implies, not_not, G.unperturbedChain_apply_ne_zero_iff]
  · intro s s' htop
    exact absurd htop (ENat.natCast_ne_top _)

private theorem mutCount_eq_zero_to_walrasian_of_mem_basin (G : CournotOligopoly) {qW : ℝ}
    (hW : G.IsWalrasianOutput qW) {s : G.State}
    (hs : G.numFirms - 1 ≤ (Finset.univ.filter fun i : Fin G.numFirms => (s i : ℝ) = qW).card) :
    G.mutCount s (G.monomorphic ⟨qW, hW.1⟩) = 0 := by
  classical
  have := G.neZero_numFirms
  let SW := Finset.univ.filter fun i : Fin G.numFirms => (s i : ℝ) = qW
  have hSW_ge : G.numFirms - 1 ≤ SW.card := hs
  have hSW_nonempty : SW.Nonempty := by
    rw [← Finset.card_pos]
    have := G.two_le_numFirms
    omega
  obtain ⟨i₀, hi₀⟩ := hSW_nonempty
  have hi₀_eq : (s i₀ : ℝ) = qW := (Finset.mem_filter.1 hi₀).2
  have hbest_eq : ∃ j ∈ G.bestFirms s, s j = ⟨qW, hW.1⟩ := by
    obtain ⟨j, hj⟩ := G.bestFirms_nonempty s
    rcases eq_or_ne (s j : ℝ) qW with hjW | hjne
    · exact ⟨j, hj, Subtype.ext hjW⟩
    · have hj_not : j ∉ SW := by simp [SW, hjne]
      have hcard_lt : SW.card < G.numFirms := by
        have hss : SW ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.2 fun h => hj_not (h ▸ Finset.mem_univ j)
        exact (Finset.card_lt_card hss).trans_eq (by simp)
      have hSW_eq : SW.card = G.numFirms - 1 := by omega
      have hcompl_card : SWᶜ.card = 1 := by
        have hadd := Finset.card_add_card_compl SW
        rw [Fintype.card_fin] at hadd
        omega
      have htwo : ∀ i : Fin G.numFirms, (s i : ℝ) = qW ∨ (s i : ℝ) = (s j : ℝ) := by
        intro i
        by_cases hi : i ∈ SW
        · exact Or.inl (Finset.mem_filter.1 hi).2
        · have hjc : j ∈ SWᶜ := Finset.mem_compl.2 hj_not
          have hic : i ∈ SWᶜ := Finset.mem_compl.2 hi
          obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hcompl_card
          rw [hu, Finset.mem_singleton] at hjc hic
          rw [hic, ← hjc]
          exact Or.inr rfl
      have hlt := G.profit_lt_walrasian_of_two_output hW (s j).property hjne htwo hi₀_eq rfl
      have hj_max : G.profit s j = G.maxProfit s := (G.mem_bestFirms_iff s j).1 hj
      have hi₀_le : G.profit s i₀ ≤ G.maxProfit s := G.profit_le_maxProfit s i₀
      linarith
  rw [mutCount, Finset.card_filter_eq_zero_iff]
  intro i _
  simp only [not_not, monomorphic]
  exact Or.inr hbest_eq

private theorem eq_monomorphic_of_card_filter_ge (G : CournotOligopoly) (q₀ : G.Output)
    (u : G.State) [DecidablePred fun k : Fin G.numFirms => (u k : ℝ) = (q₀ : ℝ)]
    (hge :
      G.numFirms ≤ (Finset.univ.filter fun k : Fin G.numFirms => (u k : ℝ) = (q₀ : ℝ)).card) :
    u = G.monomorphic q₀ := by
  have hle := Finset.card_filter_le (Finset.univ : Finset (Fin G.numFirms))
    (fun k => (u k : ℝ) = (q₀ : ℝ))
  rw [Finset.card_univ, Fintype.card_fin] at hle
  have hcard : (Finset.univ.filter fun k : Fin G.numFirms => (u k : ℝ) = (q₀ : ℝ)).card =
      Fintype.card (Fin G.numFirms) := by
    rw [Fintype.card_fin]
    omega
  have heq : (Finset.univ.filter fun k : Fin G.numFirms => (u k : ℝ) = (q₀ : ℝ)) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  ext k
  have hk : k ∈ Finset.univ.filter fun k : Fin G.numFirms => (u k : ℝ) = (q₀ : ℝ) := by
    rw [heq]
    exact Finset.mem_univ k
  exact (Finset.mem_filter.1 hk).2

private theorem one_le_mutCount_of_basin_exit (G : CournotOligopoly) {qW : ℝ}
    (hW : G.IsWalrasianOutput qW) {u y : G.State}
    (hu : G.numFirms - 1 ≤ (Finset.univ.filter fun i : Fin G.numFirms => (u i : ℝ) = qW).card)
    (hy : ¬ G.numFirms - 1 ≤ (Finset.univ.filter fun i : Fin G.numFirms => (y i : ℝ) = qW).card) :
    1 ≤ G.mutCount u y := by
  classical
  by_contra h0
  have hzero : G.mutCount u y = 0 := by omega
  rw [mutCount, Finset.card_filter_eq_zero_iff] at hzero
  have hsub : (Finset.univ.filter fun i : Fin G.numFirms => (u i : ℝ) = qW) ⊆
      (Finset.univ.filter fun i : Fin G.numFirms => (y i : ℝ) = qW) := by
    intro i hi
    have hiW : (u i : ℝ) = qW := (Finset.mem_filter.1 hi).2
    have hstep : y i = u i ∨ ∃ j ∈ G.bestFirms u, u j = y i :=
      not_not.1 (hzero i (Finset.mem_univ i))
    refine Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
    rcases hstep with hyeq | ⟨j, hj, hjeq⟩
    · rw [hyeq, hiW]
    · by_cases hu_mono : u = G.monomorphic ⟨qW, hW.1⟩
      · rw [← hjeq, hu_mono]
        rfl
      · let SW := Finset.univ.filter fun k : Fin G.numFirms => (u k : ℝ) = qW
        have hSW_ge : G.numFirms - 1 ≤ SW.card := hu
        have hnot_all : SW.card < G.numFirms := by
          by_contra hge
          have hge' : G.numFirms ≤ (Finset.univ.filter fun k : Fin G.numFirms =>
              (u k : ℝ) = ((⟨qW, hW.1⟩ : G.Output) : ℝ)).card := Nat.le_of_not_lt hge
          exact hu_mono (eq_monomorphic_of_card_filter_ge G ⟨qW, hW.1⟩ u hge')
        have hSW_eq : SW.card = G.numFirms - 1 := by omega
        have hcompl_card : SWᶜ.card = 1 := by
          have hadd := Finset.card_add_card_compl SW
          rw [Fintype.card_fin] at hadd
          omega
        have hSW_nonempty : SW.Nonempty := by
          rw [← Finset.card_pos]
          have := G.two_le_numFirms
          omega
        obtain ⟨i₀, hi₀⟩ := hSW_nonempty
        have hi₀_eq : (u i₀ : ℝ) = qW := (Finset.mem_filter.1 hi₀).2
        by_contra hjne
        have hj_not : j ∉ SW := by simp [SW, hjeq, hjne]
        have htwo : ∀ k : Fin G.numFirms, (u k : ℝ) = qW ∨ (u k : ℝ) = (u j : ℝ) := by
          intro k
          by_cases hk : k ∈ SW
          · exact Or.inl (Finset.mem_filter.1 hk).2
          · obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hcompl_card
            have hkc : k ∈ SWᶜ := Finset.mem_compl.2 hk
            have hjc : j ∈ SWᶜ := Finset.mem_compl.2 hj_not
            rw [hz, Finset.mem_singleton] at hkc hjc
            rw [hkc, ← hjc]
            exact Or.inr rfl
        have hlt := G.profit_lt_walrasian_of_two_output hW (u j).property
          (fun h => hjne (hjeq ▸ h)) htwo hi₀_eq rfl
        have hj_max : G.profit u j = G.maxProfit u := (G.mem_bestFirms_iff u j).1 hj
        have hi₀_le : G.profit u i₀ ≤ G.maxProfit u := G.profit_le_maxProfit u i₀
        linarith
  exact hy (hu.trans (Finset.card_le_card hsub))

private theorem update_monomorphic_mem_bestFirms (G : CournotOligopoly) {qW : ℝ}
    (hW : G.IsWalrasianOutput qW) {qstar : G.Output} (hq : qstar ≠ ⟨qW, hW.1⟩)
    (i₀ : Fin G.numFirms) :
    i₀ ∈ G.bestFirms (Function.update (G.monomorphic qstar) i₀ ⟨qW, hW.1⟩) := by
  let s₁ : G.State := Function.update (G.monomorphic qstar) i₀ ⟨qW, hW.1⟩
  have hne_qstar : (qstar : ℝ) ≠ qW := fun h => hq (Subtype.ext h)
  have htwo : ∀ i : Fin G.numFirms, (s₁ i : ℝ) = qW ∨ (s₁ i : ℝ) = (qstar : ℝ) := by
    intro i
    rcases eq_or_ne i i₀ with rfl | hi
    · left
      simp [s₁]
    · right
      simp [s₁, Function.update_of_ne hi, monomorphic]
  obtain ⟨j₁, hj₁⟩ := G.bestFirms_nonempty s₁
  rcases eq_or_ne j₁ i₀ with rfl | hj₁_ne
  · exact hj₁
  · exfalso
    have hj₁_val : (s₁ j₁ : ℝ) = (qstar : ℝ) := by
      simp [s₁, Function.update_of_ne hj₁_ne, monomorphic]
    have hi₀_val : (s₁ i₀ : ℝ) = qW := by simp [s₁]
    have hlt := G.profit_lt_walrasian_of_two_output hW qstar.property hne_qstar htwo
      hi₀_val hj₁_val
    have hj₁_max : G.profit s₁ j₁ = G.maxProfit s₁ := (G.mem_bestFirms_iff s₁ j₁).1 hj₁
    have hi₀_le : G.profit s₁ i₀ ≤ G.maxProfit s₁ := G.profit_le_maxProfit s₁ i₀
    linarith

theorem coradius_monomorphic_le_one (G : CournotOligopoly) {qW : ℝ} (hW : G.IsWalrasianOutput qW) :
    coradius G.mutCost (G.monomorphic ⟨qW, hW.1⟩) ≤ 1 := by
  classical
  have := G.neZero_numFirms
  rw [coradius_le_iff]
  intro s
  let w := G.monomorphic ⟨qW, hW.1⟩
  obtain ⟨j₀, hj₀⟩ := G.bestFirms_nonempty s
  let qstar := s j₀
  have hstep1 : G.mutCost s (G.monomorphic qstar) = 0 := by
    rw [mutCost, Nat.cast_eq_zero, mutCount, Finset.card_filter_eq_zero_iff]
    intro i _
    simp only [not_not, monomorphic]
    exact Or.inr ⟨j₀, hj₀, rfl⟩
  by_cases hq : qstar = ⟨qW, hW.1⟩
  · have hm : G.monomorphic qstar = w := by simp [w, hq]
    calc minResistance G.mutCost s w ≤ G.mutCost s w := minResistance_le_cost G.mutCost s w
      _ = 0 := by rw [← hm, hstep1]
      _ ≤ 1 := zero_le_one
  · let i₀ : Fin G.numFirms := ⟨0, Nat.pos_of_ne_zero (NeZero.ne G.numFirms)⟩
    let s₁ : G.State := Function.update (G.monomorphic qstar) i₀ ⟨qW, hW.1⟩
    have hstep2 : G.mutCost (G.monomorphic qstar) s₁ ≤ 1 := by
      rw [mutCost, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ENat.natCast_le_natCast, mutCount]
      have hsub : (Finset.univ.filter fun i : Fin G.numFirms =>
          ¬ (s₁ i = G.monomorphic qstar i ∨
            ∃ j ∈ G.bestFirms (G.monomorphic qstar), G.monomorphic qstar j = s₁ i)) ⊆ {i₀} := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
        rw [Finset.mem_singleton]
        by_contra hine
        exact hi.1 (Function.update_of_ne hine _ _)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hi₀_best : i₀ ∈ G.bestFirms s₁ := update_monomorphic_mem_bestFirms G hW hq i₀
    have hstep3 : G.mutCost s₁ w = 0 := by
      rw [mutCost, Nat.cast_eq_zero, mutCount, Finset.card_filter_eq_zero_iff]
      intro i _
      simp only [not_not, w, monomorphic]
      exact Or.inr ⟨i₀, hi₀_best, by simp [s₁]⟩
    have hpath : pathLast s [G.monomorphic qstar, s₁, w] = w := rfl
    calc minResistance G.mutCost s w
        ≤ pathResistance G.mutCost s [G.monomorphic qstar, s₁, w] :=
          minResistance_le_of_path hpath
      _ = G.mutCost s (G.monomorphic qstar) +
            (G.mutCost (G.monomorphic qstar) s₁ + (G.mutCost s₁ w + 0)) := rfl
      _ ≤ 0 + (1 + (0 + 0)) := by
          rw [hstep1, hstep3]
          exact add_le_add le_rfl (add_le_add hstep2 le_rfl)
      _ = 1 := by simp

private theorem one_le_pathResistance_of_basin_exit (G : CournotOligopoly) {qW : ℝ}
    (hW : G.IsWalrasianOutput qW) :
    ∀ (xs : List G.State) (u : G.State),
      G.numFirms - 1 ≤ (Finset.univ.filter fun i : Fin G.numFirms => (u i : ℝ) = qW).card →
      ¬ G.numFirms - 1 ≤
        (Finset.univ.filter fun i : Fin G.numFirms => (pathLast u xs i : ℝ) = qW).card →
      1 ≤ pathResistance G.mutCost u xs
  | [], u, hu, hlast => absurd hu hlast
  | y :: ys, u, hu, hlast => by
    classical
    by_cases hy :
        G.numFirms - 1 ≤ (Finset.univ.filter fun i : Fin G.numFirms => (y i : ℝ) = qW).card
    · exact (one_le_pathResistance_of_basin_exit G hW ys y hy hlast).trans
        (by simp [pathResistance_cons])
    · have h1 : (1 : ℕ∞) ≤ G.mutCost u y := by
        rw [mutCost, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ENat.natCast_le_natCast]
        exact one_le_mutCount_of_basin_exit G hW hu hy
      exact h1.trans (by simp [pathResistance_cons])

private theorem two_le_mutCount_of_not_mem_basin (G : CournotOligopoly) {qW : ℝ}
    (hqW : qW ∈ G.grid) {y : G.State}
    (hy : ¬ G.numFirms - 1 ≤ (Finset.univ.filter fun i : Fin G.numFirms => (y i : ℝ) = qW).card) :
    2 ≤ G.mutCount (G.monomorphic ⟨qW, hqW⟩) y := by
  classical
  let w := G.monomorphic ⟨qW, hqW⟩
  have hlt_card :
      (Finset.univ.filter fun i : Fin G.numFirms => (y i : ℝ) = qW).card < G.numFirms - 1 :=
    Nat.lt_of_not_le hy
  have hadd_card := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin G.numFirms))) (fun i => (y i : ℝ) = qW)
  rw [Finset.card_univ, Fintype.card_fin] at hadd_card
  have htwo_not :
      2 ≤ (Finset.univ.filter fun i : Fin G.numFirms => ¬ (y i : ℝ) = qW).card := by
    omega
  have hsub : (Finset.univ.filter fun i : Fin G.numFirms => ¬ (y i : ℝ) = qW) ⊆
      Finset.univ.filter fun i : Fin G.numFirms =>
        ¬ (y i = w i ∨ ∃ j ∈ G.bestFirms w, w j = y i) := by
    intro i hi
    have hne : (y i : ℝ) ≠ qW := (Finset.mem_filter.1 hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and]
    exact ⟨fun h => hne (congrArg Subtype.val h),
      fun j _ h => hne (congrArg Subtype.val h.symm)⟩
  exact htwo_not.trans (Finset.card_le_card hsub)

theorem two_le_radius_monomorphic (G : CournotOligopoly) {qW : ℝ} (hW : G.IsWalrasianOutput qW) :
    2 ≤ radius G.mutCost
      {s : G.State |
        G.numFirms - 1 ≤ (Finset.univ.filter fun i : Fin G.numFirms => (s i : ℝ) = qW).card}
      (G.monomorphic ⟨qW, hW.1⟩) := by
  classical
  let w := G.monomorphic ⟨qW, hW.1⟩
  let B : Set G.State :=
    {s : G.State |
      G.numFirms - 1 ≤ (Finset.univ.filter fun i : Fin G.numFirms => (s i : ℝ) = qW).card}
  have hwB : w ∈ B := by
    have heq : (Finset.univ.filter fun i : Fin G.numFirms => (w i : ℝ) = qW) = Finset.univ := by
      ext i
      simp [w, monomorphic]
    change G.numFirms - 1 ≤ _
    rw [heq, Finset.card_univ, Fintype.card_fin]
    omega
  rw [le_radius_iff]
  intro xs hlast
  induction xs with
  | nil => exact absurd hwB hlast
  | cons y ys ih =>
    rcases eq_or_ne y w with rfl | hyw
    · rw [pathResistance_cons]
      exact (ih hlast).trans (le_add_of_nonneg_left zero_le)
    · by_cases hyB : y ∈ B
      · have hne_i : ∃ i : Fin G.numFirms, y i ≠ ⟨qW, hW.1⟩ := by
          by_contra hall
          push Not at hall
          exact hyw (funext hall)
        obtain ⟨i₁, hi₁⟩ := hne_i
        have hstep1 : 1 ≤ G.mutCost w y := by
          rw [mutCost, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ENat.natCast_le_natCast]
          have hmem : i₁ ∈ Finset.univ.filter fun i : Fin G.numFirms =>
              ¬ (y i = w i ∨ ∃ j ∈ G.bestFirms w, w j = y i) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and]
            exact ⟨by simpa [w, monomorphic] using hi₁,
              fun j _ => by simpa [w, monomorphic] using hi₁.symm⟩
          exact Finset.card_pos.2 ⟨i₁, hmem⟩
        have htail : 1 ≤ pathResistance G.mutCost y ys :=
          one_le_pathResistance_of_basin_exit G hW ys y hyB hlast
        calc (2 : ℕ∞) = 1 + 1 := by norm_num
          _ ≤ G.mutCost w y + pathResistance G.mutCost y ys := add_le_add hstep1 htail
          _ = pathResistance G.mutCost w (y :: ys) := rfl
      · have h2 : 2 ≤ G.mutCount w y := two_le_mutCount_of_not_mem_basin G hW.1 hyB
        have hcost2 : (2 : ℕ∞) ≤ G.mutCost w y := by
          rw [mutCost, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ENat.natCast_le_natCast]
          exact h2
        rw [pathResistance_cons]
        exact hcost2.trans (le_add_of_nonneg_right zero_le)

private theorem vegaRedondo_radius_coradius_hypotheses (G : CournotOligopoly) {qW : ℝ}
    (hW : G.IsWalrasianOutput qW) (inertia : ℝ) (h0 : 0 < inertia) (h1 : inertia < 1) :
    let w := G.monomorphic ⟨qW, hW.1⟩
    let B : Set G.State := {s : G.State |
      G.numFirms - 1 ≤ (Finset.univ.filter fun i : Fin G.numFirms => (s i : ℝ) = qW).card}
    w ∈ B ∧
      (∀ y ≠ w, G.unperturbedChain inertia h0 h1 w y = 0) ∧
      (∀ y ∈ B, ∃ xs : List G.State, pathLast y xs = w ∧
        pathResistance G.mutCost y xs = 0 ∧ ∀ z ∈ xs, z ∈ B) ∧
      coradius G.mutCost w < radius G.mutCost B w := by
  classical
  intro w B
  have hwB : w ∈ B := by
    have heq : (Finset.univ.filter fun i : Fin G.numFirms => (w i : ℝ) = qW) = Finset.univ := by
      ext i
      simp [w, monomorphic]
    change G.numFirms - 1 ≤ _
    rw [heq, Finset.card_univ, Fintype.card_fin]
    omega
  have habs : ∀ y ≠ w, G.unperturbedChain inertia h0 h1 w y = 0 := by
    intro y hyw
    rw [G.unperturbedChain_monomorphic_eq_pure inertia h0 h1 ⟨qW, hW.1⟩]
    simp only [PMF.pure_apply, ite_eq_right_iff]
    exact fun h => absurd h hyw
  have hbasin : ∀ y ∈ B, ∃ xs : List G.State, pathLast y xs = w ∧
      pathResistance G.mutCost y xs = 0 ∧ ∀ z ∈ xs, z ∈ B := by
    intro y hy
    refine ⟨[w], rfl, ?_, fun z hz => ?_⟩
    · simp only [pathResistance_cons, pathResistance_nil, add_zero, mutCost, Nat.cast_eq_zero, w]
      exact mutCount_eq_zero_to_walrasian_of_mem_basin G hW hy
    · rw [List.mem_singleton.1 hz]
      exact hwB
  have hlt : coradius G.mutCost w < radius G.mutCost B w :=
    (G.coradius_monomorphic_le_one hW).trans_lt
      (lt_of_lt_of_le (by norm_num : (1 : ℕ∞) < 2) (G.two_le_radius_monomorphic hW))
  exact ⟨hwB, habs, hbasin, hlt⟩

/-- **Vega-Redondo's Theorem (limiting stationary mass `1`)** ([VegaRedondo1997], Theorem 1):
under perturbed imitate-the-best dynamics with inertia `inertia ∈ (0, 1)` and independent mutation
rate `ε → 0⁺`, any eventually stationary distribution family `π ε` concentrates mass `1` on the
monomorphic Walrasian profile `(q^W, …, q^W)`. -/
theorem vegaRedondo_tendsto_stationary_one (G : CournotOligopoly) {qW : ℝ}
    (hW : G.IsWalrasianOutput qW) (inertia : ℝ) (h0 : 0 < inertia) (h1 : inertia < 1)
    {π : ℝ → PMF G.State}
    (hstat : ∀ᶠ ε in 𝓝[>] 0, (G.perturbedChain inertia h0 h1 ε).IsStationary (π ε)) :
    Tendsto (fun ε => (π ε (G.monomorphic ⟨qW, hW.1⟩)).toReal) (𝓝[>] 0) (𝓝 1) := by
  classical
  obtain ⟨hwB, habs, hbasin, hlt⟩ :=
    G.vegaRedondo_radius_coradius_hypotheses hW inertia h0 h1
  exact tendsto_stationary_one_of_coradius_lt_radius
    (G.isRegularPerturbation_perturbedChain inertia h0 h1) hstat hwB habs hbasin hlt

/-- **Vega-Redondo's Theorem (unique stochastic stability)** ([VegaRedondo1997], Theorem 1):
the monomorphic Walrasian profile `(q^W, …, q^W)` is the unique stochastically stable state of the
perturbed imitate-the-best dynamics. -/
theorem vegaRedondo_isStochasticallyStable_iff (G : CournotOligopoly) {qW : ℝ}
    (hW : G.IsWalrasianOutput qW) (inertia : ℝ) (h0 : 0 < inertia) (h1 : inertia < 1)
    {π : ℝ → PMF G.State}
    (hstat : ∀ᶠ ε in 𝓝[>] 0, (G.perturbedChain inertia h0 h1 ε).IsStationary (π ε)) (s : G.State) :
    IsStochasticallyStable π s ↔ s = G.monomorphic ⟨qW, hW.1⟩ := by
  classical
  obtain ⟨hwB, habs, hbasin, hlt⟩ :=
    G.vegaRedondo_radius_coradius_hypotheses hW inertia h0 h1
  exact isStochasticallyStable_iff_eq_of_coradius_lt_radius
    (G.isRegularPerturbation_perturbedChain inertia h0 h1) hstat hwB habs hbasin hlt s

/-- Unconditional form of **Vega-Redondo's Theorem**: constructing the unique stationary
distribution `π ε` for `ε ∈ (0, 1)` directly from `exists_unique_isStationary_perturbedChain`,
the unique stochastically stable state is `(q^W, …, q^W)`. -/
theorem exists_unique_stationary_vegaRedondo (G : CournotOligopoly) {qW : ℝ}
    (hW : G.IsWalrasianOutput qW) (inertia : ℝ) (h0 : 0 < inertia) (h1 : inertia < 1) :
    ∃ π : ℝ → PMF G.State,
      (∀ ε ∈ Set.Ioo 0 1, (G.perturbedChain inertia h0 h1 ε).IsStationary (π ε)) ∧
      Tendsto (fun ε => (π ε (G.monomorphic ⟨qW, hW.1⟩)).toReal) (𝓝[>] 0) (𝓝 1) ∧
      ∀ s : G.State, IsStochasticallyStable π s ↔ s = G.monomorphic ⟨qW, hW.1⟩ := by
  classical
  have := G.neZero_numFirms
  let π : ℝ → PMF G.State := fun ε =>
    if hε : ε ∈ Set.Ioo 0 1 then
      (G.exists_unique_isStationary_perturbedChain inertia h0 h1 hε).choose
    else PMF.pure (G.monomorphic ⟨qW, hW.1⟩)
  have hstat_Ioo : ∀ ε ∈ Set.Ioo 0 1, (G.perturbedChain inertia h0 h1 ε).IsStationary (π ε) := by
    intro ε hε
    dsimp only [π]
    split_ifs
    exact (G.exists_unique_isStationary_perturbedChain inertia h0 h1 hε).choose_spec.1
  have hstat_ev : ∀ᶠ ε in 𝓝[>] 0, (G.perturbedChain inertia h0 h1 ε).IsStationary (π ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact hstat_Ioo ε hε
  exact ⟨π, hstat_Ioo, G.vegaRedondo_tendsto_stationary_one hW inertia h0 h1 hstat_ev,
    G.vegaRedondo_isStochasticallyStable_iff hW inertia h0 h1 hstat_ev⟩

end PerturbedDynamics

end CournotOligopoly

end Cslib.GameTheory
