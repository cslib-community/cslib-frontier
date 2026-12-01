/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.Convex.PolyhedralKKT
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Multi-link network utility maximization, dual congestion control, and wireless Max-Weight

This module formalizes Section 22.1 of Ozdaglar and Srikant ([OzdaglarSrikant2007], pp. 572–578;
building on [Kelly1997]): competitive pricing and decentralized dual congestion control in
multi-link communication networks, together with the wireless Max-Weight scheduling extension.

1. **Multi-link Network Utility Maximization (`NUM`, Eqs. (22.1)–(22.7), pp. 572–575):**
   A finite network `NetworkUtilityModel R L` consists of sources/routes `R`, links `L`, route
   incidence `route : R → Finset L`, link capacities `capacity : L → ℝ`, and utility functions
   `utility : R → ℝ → ℝ`. The aggregate rate on link `l` is `linkLoad x l = ∑_{r : l ∈ r} x_r`,
   and the route price of source `r` under link prices `p` is `routePrice p r = ∑_{l ∈ r} p_l`,
   satisfying the adjoint identity `qᵀ x = pᵀ y` (`sum_routePrice_mul_eq_sum_price_mul_linkLoad`).
   For concave utilities differentiable on `[0, ∞)` (such as `IsAdmissibleUtility`), the KKT
   conditions `IsKKT` (`U'_r(x̂_r) ≤ q̂_r` with equality at `x̂_r > 0`, matching Eq. (22.2) on
   interior rates, plus Eqs. (22.3)–(22.5)) are both necessary (via Farkas' lemma) and sufficient
   for social optimality (`isSocialOptimum_iff_exists_isKKT`), decentralize the optimum via
   price-taking net-utility maximization (`IsKKT.priceTaking_optimal`, Eq. (22.7)), yield a unique
   optimal rate vector under strict concavity (`IsSocialOptimum.eq_of_strictConcaveOn`), and yield
   unique Lagrange multipliers at positive rates when the routing matrix has full row rank
   (`Function.Injective M.routePrice`, `IsKKT.price_eq_of_injective_routePrice`).

2. **Weighted Proportionally Fair Allocation (Eqs. (22.8)–(22.12), pp. 574, 576; [Vazirani2007],
   §5.13, p. 125):**
   For positive bids `w : R → ℝ`, positive capacities, and nonempty routes, the weighted
   proportionally fair allocation `IsWeightedPropFair` (`∑_r w_r (y_r - x*_r) / x*_r ≤ 0` for all
   feasible `y`) exists uniquely (`existsUnique_isWeightedPropFair`), coincides with maximizing
   `∑_r w_r log x_r` over positive feasible rates (`isWeightedPropFair_iff_max_log`, Eq. (22.8)),
   and is characterized by the KKT system `IsWeightedPropFairKKT` (`w_r / x*_r = q*_r`,
   Eqs. (22.9)–(22.12)). Setting `w_r = x̂_r U'_r(x̂_r)` aligns the proportionally fair optimum with
   the social optimum (`IsKKT.isWeightedPropFairKKT_of_myopicBids`), and facing route price
   `q_r > 0`, a myopic price-taker maximizing `U_r(w_r / q_r) - w_r` selects `w_r` satisfying
   `U'_r(w_r / q_r) = q_r` (`myopicBid_isMax_iff_derivWithin_eq`, Eq. (22.15)).

3. **Dual Congestion Control Lyapunov Stability and Global Convergence (Eqs. (22.13)–(22.15),
   pp. 575–576):**
   Under the Carathéodory integral form of the projected link-price dynamics
   `p_l(t) = p_l(0) + ∫_0^t (y_l(s) - c_l)^+_{p_l(s)} ds` (`IsDualPriceTrajectory`, Eq. (22.13)),
   the quadratic Lyapunov function `lyapunov pStar p = (1 / 2) ∑_l (p_l - p*_l)^2` satisfies the
   integral drift inequality `V(p(b)) - V(p(a)) ≤ ∫_a^b ∑_r (q_r(s) - q*_r) (x_r(s) - x*_r) ds`
   (`lyapunov_sub_le_integral`). Both under fixed bids `x_r = w_r / q_r` (Eq. (22.14)) and under
   myopic price-taking rate control (`U'_r(x_r) ≤ q_r` with equality at `x_r > 0`, generalizing
   Eq. (22.15) to `[0, ∞)`) for strictly concave admissible utilities, `lyapunov pStar ∘ p` is
   nonincreasing on `[0, ∞)` and the trajectory converges globally: `x(t) → x*`, `q_r(t) → q*_r`
   for every route with `0 < x*_r` (and all routes under fixed bids), and under full row rank
   (with `0 < x*` in the myopic case) `p(t) → p*` (`tendsto_of_fixedBids`, `tendsto_of_myopic`).

4. **Wireless Network Utility Maximization and Max-Weight Scheduling (Eqs. (22.16)–(22.21),
   pp. 577–578):**
   Extending `NetworkUtilityModel` with a finite family of interference-free link schedules
   `schedule : S → Finset L` (`WirelessNetworkModel`), the scheduling dual subproblem (Eq. (22.20))
   attains its exact maximum at a maximum-weighted-price corner schedule
   (`sum_price_mul_scheduledCapacity_le_maxWeight`, `exists_maxWeight_corner`). The wireless KKT
   conditions (`IsWirelessKKT`) are necessary and sufficient for joint rate-and-schedule optimality
   (`IsWirelessKKT.isWirelessOptimum`, `IsWirelessOptimum.exists_isWirelessKKT`). Under the
   Carathéodory integral model with relaxed Max-Weight scheduling (`IsWirelessDualTrajectory`,
   `p_l(t) = p_l(0) + ∫_0^t (y_l(s) - ∑_{s' : l ∈ M_{s'}} f_{s'}(s) c_l)^+_{p_l(s)} ds`,
   Eq. (22.21)), Lean takes a supplied maximizing fractional schedule allocation `f(t)`
   (`IsScheduleDist`) at each instant rather than choosing a single maximizing schedule at each
   instant as on p. 578; this admits a Filippov sliding-mode interpretation, though the results
   do not identify solutions with the Filippov regularization of a single-schedule controller,
   establish trajectory existence, or provide the source's approximate distributed scheduler.
   Along any such trajectory, `lyapunov pStar ∘ p` obeys the same integral drift bound
   (`IsWirelessDualTrajectory.lyapunov_sub_le_integral`), is nonincreasing, and converges
   globally under myopic rate control (`IsWirelessDualTrajectory.tendsto_of_myopic`).

## Main definitions

* `Cslib.GameTheory.NetworkUtilityModel`: multi-link network model (`route`, `capacity`, `utility`)
  with `linkLoad`, `routePrice`, `IsFeasible`, `welfare`, `IsSocialOptimum`, and `IsKKT`.
* `Cslib.GameTheory.NetworkUtilityModel.IsWeightedPropFair`, `IsWeightedPropFairKKT`: weighted
  proportional fairness and its KKT conditions (Eqs. (22.8)–(22.12)).
* `Cslib.GameTheory.projDrift`, `lyapunov`, `NetworkUtilityModel.IsDualPriceTrajectory`: projected
  excess-demand Carathéodory price dynamics (Eq. (22.13)) and quadratic Lyapunov function.
* `Cslib.GameTheory.IsScheduleDist`, `Cslib.GameTheory.WirelessNetworkModel`: wireless network
  extension with `schedule`, `scheduledCapacity`, `scheduleWeight`, `IsWirelessFeasible`,
  `IsWirelessOptimum`, `IsWirelessKKT`, and `IsWirelessDualTrajectory`.

## Main results

* `Cslib.GameTheory.NetworkUtilityModel.sum_routePrice_mul_eq_sum_price_mul_linkLoad`: adjoint
  routing identity `qᵀ x = pᵀ y` ([OzdaglarSrikant2007], §22.1, p. 575).
* `Cslib.GameTheory.NetworkUtilityModel.IsKKT.priceTaking_optimal`, `IsKKT.isSocialOptimum`,
  `IsSocialOptimum.exists_isKKT`, `isSocialOptimum_iff_exists_isKKT`, `exists_isKKT`,
  `IsSocialOptimum.eq_of_strictConcaveOn`, `IsKKT.price_eq_of_injective_routePrice`: KKT
  characterization, existence, uniqueness, and shadow-price decentralization
  ([OzdaglarSrikant2007], §22.1, Eqs. (22.1)–(22.7)).
* `Cslib.GameTheory.NetworkUtilityModel.isWeightedPropFair_iff_max_log`,
  `isWeightedPropFair_iff_exists_kkt`, `existsUnique_isWeightedPropFair`,
  `IsKKT.isWeightedPropFairKKT_of_myopicBids`, `myopicBid_isMax_iff_derivWithin_eq`: weighted
  proportional fairness and myopic bid alignment ([OzdaglarSrikant2007], §22.1,
  Eqs. (22.8)–(22.12), (22.15); [Vazirani2007], §5.13).
* `Cslib.GameTheory.NetworkUtilityModel.IsDualPriceTrajectory.lyapunov_sub_le_integral`,
  `antitoneOn_lyapunov_of_fixedBids`, `tendsto_of_fixedBids`, `antitoneOn_lyapunov_of_myopic`,
  `tendsto_of_myopic`: dual congestion control Lyapunov stability and global convergence
  ([OzdaglarSrikant2007], §22.1, Eqs. (22.13)–(22.15)).
* `Cslib.GameTheory.WirelessNetworkModel.sum_price_mul_scheduledCapacity_le_maxWeight`,
  `exists_maxWeight_corner`, `IsWirelessKKT.isWirelessOptimum`,
  `IsWirelessOptimum.exists_isWirelessKKT`, `exists_isWirelessKKT`,
  `IsWirelessDualTrajectory.lyapunov_sub_le_integral`,
  `IsWirelessDualTrajectory.antitoneOn_lyapunov_of_myopic`,
  `IsWirelessDualTrajectory.tendsto_of_myopic`: wireless Max-Weight dual decomposition, KKT
  optimality, and Lyapunov stability and global convergence in the Carathéodory integral model
  with relaxed Max-Weight scheduling ([OzdaglarSrikant2007], §22.1, Eqs. (22.16)–(22.21)).

## References

* [Kelly1997]
* [OzdaglarSrikant2007]
* [Vazirani2007]
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Private analysis helpers (concavity, Barbalat) -/

/-- Uniform continuity of the inverse of any strictly antitone function on a bounded interval
`[0, X]`: small changes in `f a` force small changes in `a`. -/
theorem uniform_modulus_of_strictAntiOn {f : ℝ → ℝ} (hf : StrictAntiOn f (Ici 0))
    {X : ℝ} (hX : 0 ≤ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ a ∈ Icc 0 X, ∀ b ∈ Icc 0 X, |f a - f b| < η → |a - b| < ε := by
  rcases eq_or_lt_of_le hX with rfl | hX_pos
  · refine ⟨1, zero_lt_one, fun a ha b hb _ => ?_⟩
    have ha0 : a = 0 := le_antisymm ha.2 ha.1
    have hb0 : b = 0 := le_antisymm hb.2 hb.1
    simp [ha0, hb0, hε]
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 * X / ε)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, Nat.cast_zero] at hN
      have : 0 < 2 * X / ε := by positivity
      linarith
    have hstep : 2 * X / (N : ℝ) < ε := by
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [div_lt_iff₀ hNr]
      have h1 := (div_lt_iff₀ hε).mp hN
      linarith
    let grid : ℕ → ℝ := fun k => (k : ℝ) * X / (N : ℝ)
    have hgrid_nonneg : ∀ k : ℕ, 0 ≤ grid k := fun k => by dsimp only [grid]; positivity
    have hgrid_lt : ∀ k : ℕ, grid k < grid (k + 1) := fun k => by
      dsimp only [grid]
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [div_lt_div_iff_of_pos_right hNr]
      push_cast
      nlinarith
    have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
    let η : ℝ := Finset.univ.inf' huniv fun k : Fin N => f (grid k.val) - f (grid (k.val + 1))
    have hη_pos : 0 < η := by
      rw [Finset.lt_inf'_iff]
      intro k _
      exact sub_pos.mpr (hf (hgrid_nonneg k.val) (hgrid_nonneg (k.val + 1)) (hgrid_lt k.val))
    have hordered : ∀ a ∈ Icc 0 X, ∀ b ∈ Icc 0 X, a ≤ b → ε ≤ b - a → η ≤ |f a - f b| := by
      intro a ha b hb _ hba
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      let k : ℕ := Nat.floor (a * (N : ℝ) / X) + 1
      have ha_lt : a < grid k := by
        have hk : a * (N : ℝ) / X < (k : ℝ) := by
          dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
        dsimp only [grid]
        have h1 := (div_lt_iff₀ hX_pos).mp hk
        rw [lt_div_iff₀ hNr]
        linarith
      have hgk1_lt : grid (k + 1) < b := by
        have hk : (Nat.floor (a * (N : ℝ) / X) : ℝ) ≤ a * (N : ℝ) / X :=
          Nat.floor_le (div_nonneg (mul_nonneg ha.1 hNr.le) hX_pos.le)
        have hcalc : grid (k + 1) ≤ a + 2 * X / (N : ℝ) := by
          dsimp only [grid, k]
          push_cast
          have h1 : ((Nat.floor (a * (N : ℝ) / X) : ℝ) + 1 + 1) * X / (N : ℝ) ≤
              (a * (N : ℝ) / X + 2) * X / (N : ℝ) := by
            apply div_le_div_of_nonneg_right _ hNr.le
            nlinarith
          have h2 : (a * (N : ℝ) / X + 2) * X / (N : ℝ) = a + 2 * X / (N : ℝ) := by
            field_simp [hX_pos.ne', hNr.ne']
          linarith
        linarith
      have hk_lt_N : k < N := by
        have hlt : grid (k + 1) < grid N := by
          have hgn : grid N = X := by
            dsimp only [grid]; field_simp [hNr.ne']
          linarith [hb.2]
        dsimp only [grid] at hlt
        have h1 : ((k + 1 : ℕ) : ℝ) * X < (N : ℝ) * X := (div_lt_div_iff_of_pos_right hNr).mp hlt
        have h2 : ((k + 1 : ℕ) : ℝ) < (N : ℝ) := lt_of_mul_lt_mul_right h1 hX_pos.le
        have h3 : k + 1 < N := Nat.cast_lt.mp h2
        omega
      have hη_le : η ≤ f (grid k) - f (grid (k + 1)) :=
        Finset.inf'_le (f := fun j : Fin N => f (grid j.val) - f (grid (j.val + 1)))
          (Finset.mem_univ ⟨k, hk_lt_N⟩)
      have hf1 : f (grid k) < f a := hf ha.1 (hgrid_nonneg k) ha_lt
      have hf2 : f b < f (grid (k + 1)) := hf (hgrid_nonneg (k + 1)) hb.1 hgk1_lt
      have hdiff : f (grid k) - f (grid (k + 1)) < f a - f b := by linarith
      exact hη_le.trans (hdiff.le.trans (le_abs_self _))
    refine ⟨η, hη_pos, fun a ha b hb hlt => ?_⟩
    by_contra hge
    push Not at hge
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hge
      linarith [hordered a ha b hb hab hge]
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hge
      rw [abs_sub_comm] at hlt
      linarith [hordered b hb a ha hba hge]

/-- Integral Barbalat lemma: if `V ≥ 0` on `[0, ∞)` satisfies `V b - V a ≤ ∫ s in a..b, -φ s`
for all `0 ≤ a ≤ b` with `φ ≥ 0` uniformly continuous on `[0, ∞)`, then `φ t → 0` as `t → ∞`. -/
private theorem tendsto_zero_of_integral_le_neg {V φ : ℝ → ℝ}
    (hV0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hφ0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ φ t)
    (hdecay : ∀ a ∈ Ici (0 : ℝ), ∀ b ∈ Ici (0 : ℝ), a ≤ b →
      V b - V a ≤ ∫ s in a..b, -φ s)
    (huc : UniformContinuousOn φ (Ici 0)) :
    Tendsto φ atTop (𝓝 0) := by
  have hφ_cont : ContinuousOn φ (Ici 0) := huc.continuousOn
  have hanti : AntitoneOn V (Ici 0) := by
    intro a ha b hb hab
    have hneg_cont : ContinuousOn (fun s => -φ s) (uIcc a b) :=
      (hφ_cont.mono fun s (hs : s ∈ uIcc a b) => (le_min ha hb).trans hs.1).neg
    have hle0 : ∫ s in a..b, -φ s ≤ ∫ _s in a..b, (0 : ℝ) :=
      intervalIntegral.integral_mono_on hab hneg_cont.intervalIntegrable
        intervalIntegrable_const fun s hs => neg_nonpos.mpr (hφ0 s (ha.trans hs.1))
    rw [intervalIntegral.integral_zero] at hle0
    linarith [hdecay a ha b hb hab]
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff_le.mp huc (ε / 2) (half_pos hε)
  have hdrop : ∀ u : ℝ, 0 ≤ u → ε ≤ φ u → V (u + δ) ≤ V u - (ε / 2) * δ := by
    intro u hu hφu
    have hle_u : u ≤ u + δ := by linarith
    have huδ : 0 ≤ u + δ := by linarith
    have hneg_cont : ContinuousOn (fun s => -φ s) (uIcc u (u + δ)) :=
      (hφ_cont.mono fun s (hs : s ∈ uIcc u (u + δ)) => (le_min hu huδ).trans hs.1).neg
    have hint_le : ∫ s in u..(u + δ), -φ s ≤ ∫ _s in u..(u + δ), -(ε / 2) := by
      refine intervalIntegral.integral_mono_on hle_u hneg_cont.intervalIntegrable
        intervalIntegrable_const fun s hs => ?_
      have hdiff : dist s u ≤ δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2]
      have h1 := hδ_uc s (hu.trans hs.1) u hu hdiff
      rw [Real.dist_eq, abs_le] at h1
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hmul : (u + δ - u) * -(ε / 2) = -((ε / 2) * δ) := by ring
    have hdec := hdecay u hu (u + δ) huδ hle_u
    linarith
  have hstep_exists : ∀ T : ℝ, 0 ≤ T → ∃ t ≥ T, ε ≤ φ t := by
    intro T hT
    obtain ⟨t, htT, hdist⟩ := hnot T
    refine ⟨t, htT, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ0 t (hT.trans htT))] at hdist
    exact hdist
  have hseq : ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ V (t + δ) ≤ V 0 - ((n + 1 : ℕ) : ℝ) * ((ε / 2) * δ) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t₀, ht₀, hφ₀⟩ := hstep_exists 0 le_rfl
      refine ⟨t₀, ht₀, ?_⟩
      have h1 := hdrop t₀ ht₀ hφ₀
      have h2 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht₀) ht₀
      have hcast : ((0 + 1 : ℕ) : ℝ) * ((ε / 2) * δ) = (ε / 2) * δ := by norm_num
      linarith
    | succ n ih =>
      obtain ⟨tn, htn0, hVn⟩ := ih
      obtain ⟨t', ht', hφ'⟩ := hstep_exists (tn + δ) (by linarith)
      have ht'0 : 0 ≤ t' := by linarith
      refine ⟨t', ht'0, ?_⟩
      have h1 := hdrop t' ht'0 hφ'
      have h2 := hanti (mem_Ici.mpr (by linarith : 0 ≤ tn + δ)) (mem_Ici.mpr ht'0) ht'
      have hcast : ((n + 1 + 1 : ℕ) : ℝ) * ((ε / 2) * δ) =
          ((n + 1 : ℕ) : ℝ) * ((ε / 2) * δ) + (ε / 2) * δ := by push_cast; ring
      linarith
  have hstep_pos : 0 < (ε / 2) * δ := mul_pos (half_pos hε) hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (V 0 / ((ε / 2) * δ))
  obtain ⟨tN, htN0, hVN⟩ := hseq N
  have hVN_nonneg : 0 ≤ V (tN + δ) := hV0 (tN + δ) (mem_Ici.mpr (by linarith))
  have hN_mul : V 0 < (N : ℝ) * ((ε / 2) * δ) := (div_lt_iff₀ hstep_pos).mp hN
  have hcast : ((N + 1 : ℕ) : ℝ) * ((ε / 2) * δ) =
      (N : ℝ) * ((ε / 2) * δ) + (ε / 2) * δ := by push_cast; ring
  linarith

private theorem hasDerivWithinAt_comp_add_mul {u : ℝ → ℝ} {x d : ℝ}
    (hu : HasDerivWithinAt u (derivWithin u (Ici 0) x) (Ici 0) x)
    (hmaps : ∀ᶠ t in 𝓝[≥] (0 : ℝ), x + t * d ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t => u (x + t * d))
      (derivWithin u (Ici 0) x * d) (Ici 0) 0 := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmaps
  have hlin : HasDerivWithinAt (fun t : ℝ => x + t * d) d (Icc 0 (δ / 2)) 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add x).hasDerivWithinAt (s := Icc 0 (δ / 2))
  have hu0 : HasDerivWithinAt u (derivWithin u (Ici 0) x) (Ici 0) (x + 0 * d) := by
    simpa only [zero_mul, add_zero] using hu
  have hmaps' : MapsTo (fun t : ℝ => x + t * d) (Icc 0 (δ / 2)) (Ici 0) := fun t ht => by
    apply hsub
    refine ⟨?_, ht.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  exact (hu0.comp 0 hlin hmaps').mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (half_pos hδ))

/-! ### Shared dual-dynamics definitions (`projDrift`, `lyapunov`, myopic bid optimality) -/

/-- **Myopic price-taking bid optimality** ([OzdaglarSrikant2007], §22.1, Eq. (22.15), p. 576):
facing route price `q > 0` with a concave differentiable utility `u` on `[0, ∞)`, a positive bid
`w > 0` maximizes instantaneous net utility `t ↦ u (t / q) - t` over `t ≥ 0` if and only if
`u'(w / q) = q` (equivalently `w = (w / q) * u'(w / q)`). -/
theorem myopicBid_isMax_iff_derivWithin_eq {u : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ici 0) u) (hdiff : DifferentiableOn ℝ u (Ici 0))
    {q w : ℝ} (hq : 0 < q) (hw : 0 < w) :
    (∀ t : ℝ, 0 ≤ t → u (t / q) - t ≤ u (w / q) - w) ↔
      derivWithin u (Ici 0) (w / q) = q := by
  have hwq : 0 < w / q := div_pos hw hq
  constructor
  · intro hmax
    have hloc : IsLocalMax (fun t => u (t / q) - t) w := by
      filter_upwards [Ioi_mem_nhds hw] with t ht
      exact hmax t (mem_Ioi.mp ht).le
    have hdu : HasDerivAt u (derivWithin u (Ici 0) (w / q)) (w / q) :=
      (hdiff (w / q) hwq.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hwq)
    have hd : HasDerivAt (fun t => u (t / q) - t)
        (derivWithin u (Ici 0) (w / q) * (1 / q) - 1) w := by
      have hdiv : HasDerivAt (fun t : ℝ => t / q) (1 / q) w := (hasDerivAt_id' w).div_const q
      exact (hdu.comp w hdiv).sub (hasDerivAt_id' w)
    have hzero := hloc.hasDerivAt_eq_zero hd
    field_simp [hq.ne'] at hzero
    linarith
  · intro heq t ht
    have htan := hconc.le_add_mul_of_hasDerivWithinAt hwq.le (div_nonneg ht hq.le)
      (hdiff (w / q) hwq.le).hasDerivWithinAt
    rw [heq] at htan
    have hmul : q * (t / q - w / q) = t - w := by field_simp [hq.ne']
    linarith

/-- Projected price drift `(a)^+_b = max a 0` when `b ≤ 0` and `a` when `b > 0`
([OzdaglarSrikant2007], §22.1, Eq. (22.13), p. 575). -/
@[expose] noncomputable def projDrift (a b : ℝ) : ℝ :=
  if b ≤ 0 then max a 0 else a

/-- Quadratic Lyapunov function `V(p) = (1 / 2) ∑_l (p_l - p*_l)^2`
([OzdaglarSrikant2007], §22.1, p. 575). -/
@[expose] noncomputable def lyapunov {L : Type*} [Fintype L] (pStar p : L → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (p l - pStar l) ^ 2

theorem lyapunov_nonneg {L : Type*} [Fintype L] (pStar p : L → ℝ) :
    0 ≤ lyapunov pStar p :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem lyapunov_eq_zero_iff {L : Type*} [Fintype L] {pStar p : L → ℝ} :
    lyapunov pStar p = 0 ↔ p = pStar := by
  constructor
  · intro h
    have hsum : ∑ l, (p l - pStar l) ^ 2 = 0 := by
      unfold lyapunov at h; linarith
    funext l
    have hl := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (p i - pStar i)).mp
      hsum l (Finset.mem_univ l)
    linarith [sq_eq_zero_iff.mp hl]
  · rintro rfl
    simp [lyapunov]

theorem mul_projDrift_le {a p pStar : ℝ} (hp : 0 ≤ p) (hpStar : 0 ≤ pStar) :
    (p - pStar) * projDrift a p ≤ (p - pStar) * a := by
  unfold projDrift
  split_ifs with hp0
  · have hpeq : p = 0 := le_antisymm hp0 hp
    rw [hpeq, zero_sub]
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, mul_zero]
      nlinarith
    · rw [max_eq_left ha]
  · exact le_rfl

theorem le_projDrift (a b : ℝ) : a ≤ projDrift a b := by
  unfold projDrift
  split_ifs
  · exact le_max_left a 0
  · exact le_rfl

theorem abs_projDrift_le (a b : ℝ) : |projDrift a b| ≤ |a| := by
  unfold projDrift
  split_ifs
  · rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, abs_zero]; exact abs_nonneg a
    · rw [max_eq_left ha]
  · exact le_rfl

theorem integral_traj_sub {p d : ℝ → ℝ}
    (hp : ∀ t ∈ Ici (0 : ℝ), IntervalIntegrable d volume 0 t ∧ p t = p 0 + ∫ s in (0 : ℝ)..t, d s)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hb : b ∈ Ici (0 : ℝ)) :
    IntervalIntegrable d volume a b ∧ p b - p a = ∫ s in a..b, d s := by
  have hd_ab : IntervalIntegrable d volume a b := (hp a ha).1.symm.trans (hp b hb).1
  refine ⟨hd_ab, ?_⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hp a ha).1 hd_ab
  linarith [(hp a ha).2, (hp b hb).2]

theorem continuousOn_of_integral_traj {p d : ℝ → ℝ}
    (hp : ∀ t ∈ Ici (0 : ℝ), IntervalIntegrable d volume 0 t ∧ p t = p 0 + ∫ s in (0 : ℝ)..t, d s)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hb : b ∈ Ici (0 : ℝ)) :
    ContinuousOn p (uIcc a b) := by
  have hsub := integral_traj_sub hp ha hb
  have hcont : ContinuousOn (fun t => p a + ∫ s in a..t, d s) (uIcc a b) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hsub.1 left_mem_uIcc)
  refine hcont.congr fun t ht => ?_
  have ht0 : t ∈ Ici (0 : ℝ) := by
    have hmin : (0 : ℝ) ≤ min a b := le_min ha hb
    exact hmin.trans ht.1
  linarith [(integral_traj_sub hp ha ht0).2]

theorem lyapunov_sub_eq_integral {L : Type*} [Fintype L]
    {p d : ℝ → L → ℝ} {pStar : L → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => d s l) volume 0 t ∧
        p t l = p 0 l + ∫ s in (0 : ℝ)..t, d s l)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hb : b ∈ Ici (0 : ℝ)) :
    IntervalIntegrable (fun s => ∑ l, (p s l - pStar l) * d s l) volume a b ∧
      lyapunov pStar (p b) - lyapunov pStar (p a) =
        ∫ s in a..b, ∑ l, (p s l - pStar l) * d s l := by
  have hcoord : ∀ l : L,
      IntervalIntegrable (fun s => (p s l - pStar l) * d s l) volume a b ∧
        (p b l - pStar l) ^ 2 - (p a l - pStar l) ^ 2 =
          2 * ∫ s in a..b, (p s l - pStar l) * d s l := by
    intro l
    have hsub := integral_traj_sub (hp l) ha hb
    have hcont : ContinuousOn (fun s => p s l - pStar l) (uIcc a b) :=
      (continuousOn_of_integral_traj (hp l) ha hb).sub continuousOn_const
    have hint : IntervalIntegrable (fun s => (p s l - pStar l) * d s l) volume a b :=
      hsub.1.continuousOn_mul hcont
    refine ⟨hint, ?_⟩
    let q : ℝ → ℝ := fun s => (p a l - pStar l) + ∫ v in a..s, d v l
    have hq_eq : EqOn q (fun s => p s l - pStar l) (uIcc a b) := fun s hs => by
      have hs0 : s ∈ Ici (0 : ℝ) := (le_min ha hb).trans hs.1
      dsimp only [q]
      linarith [(integral_traj_sub (hp l) ha hs0).2]
    have hq_ac : AbsolutelyContinuousOnInterval q a b :=
      (contDiffOn_const.absolutelyContinuousOnInterval).fun_add
        (hsub.1.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    have hq_ae_deriv : ∀ᵐ s, s ∈ uIcc a b → deriv q s = d s l := by
      filter_upwards [hsub.1.ae_hasDerivAt_integral] with s hs hs_mem
      exact ((hs hs_mem a left_mem_uIcc).const_add (p a l - pStar l)).deriv
    have hprod := hq_ac.integral_deriv_mul_eq_sub hq_ac
    have hcongr : ∫ s in a..b, (deriv q s * q s + q s * deriv q s) =
        ∫ s in a..b, 2 * ((p s l - pStar l) * d s l) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hq_ae_deriv] with s hs hs_uIoc
      have hs_uIcc : s ∈ uIcc a b := uIoc_subset_uIcc hs_uIoc
      rw [hs hs_uIcc, hq_eq hs_uIcc]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul] at hprod
    rw [hq_eq right_mem_uIcc, hq_eq left_mem_uIcc] at hprod
    linarith [sq (p b l - pStar l), sq (p a l - pStar l)]
  have hint_sum : IntervalIntegrable (fun s => ∑ l, (p s l - pStar l) * d s l) volume a b := by
    have hfun : (fun s => ∑ l, (p s l - pStar l) * d s l) =
        ∑ l : L, fun s => (p s l - pStar l) * d s l := by
      ext s; simp only [Finset.sum_apply]
    rw [hfun]
    exact IntervalIntegrable.sum Finset.univ fun l _ => (hcoord l).1
  refine ⟨hint_sum, ?_⟩
  rw [intervalIntegral.integral_finsetSum fun l _ => (hcoord l).1]
  unfold lyapunov
  have hsum : ∑ l, ((p b l - pStar l) ^ 2 - (p a l - pStar l) ^ 2) =
      2 * ∑ l, ∫ s in a..b, (p s l - pStar l) * d s l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => (hcoord l).2
  rw [Finset.sum_sub_distrib] at hsum
  linarith

private theorem antitoneOn_lyapunov_of_pointwise_nonpos {L : Type*} [Fintype L]
    {p d : ℝ → L → ℝ} {pStar : L → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => d s l) volume 0 t ∧
        p t l = p 0 l + ∫ s in (0 : ℝ)..t, d s l)
    (hnonpos : ∀ s ∈ Ici (0 : ℝ), ∑ l, (p s l - pStar l) * d s l ≤ 0) :
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) := by
  intro a ha b hb hab
  obtain ⟨hint, heq⟩ := lyapunov_sub_eq_integral (pStar := pStar) hp ha hb
  have hle : ∫ s in a..b, ∑ l, (p s l - pStar l) * d s l ≤ ∫ _s in a..b, (0 : ℝ) :=
    intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun s hs =>
      hnonpos s (ha.trans hs.1)
  rw [intervalIntegral.integral_zero] at hle
  linarith

private theorem tendsto_zero_of_lyapunov_pointwise_le_neg {L : Type*} [Fintype L]
    {p d : ℝ → L → ℝ} {pStar : L → ℝ} {φ : ℝ → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => d s l) volume 0 t ∧
        p t l = p 0 l + ∫ s in (0 : ℝ)..t, d s l)
    (hφ0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ φ t)
    (hdecay : ∀ s ∈ Ici (0 : ℝ), ∑ l, (p s l - pStar l) * d s l ≤ -φ s)
    (huc : UniformContinuousOn φ (Ici 0)) :
    Tendsto φ atTop (𝓝 0) := by
  have hφ_cont : ContinuousOn φ (Ici 0) := huc.continuousOn
  refine tendsto_zero_of_integral_le_neg (fun t _ => lyapunov_nonneg pStar (p t)) hφ0 ?_ huc
  intro a ha b hb hab
  obtain ⟨hint, heq⟩ := lyapunov_sub_eq_integral (pStar := pStar) hp ha hb
  rw [heq]
  have hneg_int : IntervalIntegrable (fun s => -φ s) volume a b :=
    (hφ_cont.mono fun s (hs : s ∈ uIcc a b) => (le_min ha hb).trans hs.1).neg.intervalIntegrable
  exact intervalIntegral.integral_mono_on hab hint hneg_int fun s hs => hdecay s (ha.trans hs.1)

/-- Uniform continuity on `s` of a map into a product follows from that of each coordinate. -/
private theorem uniformContinuousOn_pi {ι α : Type*} {β : ι → Type*} [UniformSpace α]
    [∀ i, UniformSpace (β i)] {f : α → ∀ i, β i} {s : Set α}
    (h : ∀ i, UniformContinuousOn (fun a => f a i) s) : UniformContinuousOn f s := by
  simp only [uniformContinuousOn_iff_restrict] at h ⊢
  exact uniformContinuous_pi.mpr h

/-- If `f` eventually stays in a compact set `K` on which `Φ` is continuous and vanishes only at
`a`, then `Φ ∘ f → 0` forces `f → a`. -/
private theorem tendsto_of_tendsto_comp_zero {ι E : Type*} [TopologicalSpace E] {l : Filter ι}
    {f : ι → E} {Φ : E → ℝ} {K : Set E} {a : E} (hK : IsCompact K) (hΦ : ContinuousOn Φ K)
    (hzero : ∀ y ∈ K, Φ y = 0 → y = a) (hf : ∀ᶠ t in l, f t ∈ K)
    (hlim : Tendsto (fun t => Φ (f t)) l (𝓝 0)) : Tendsto f l (𝓝 a) :=
  hK.tendsto_nhds_of_unique_mapClusterPt hf fun y hy hclus => hzero y hy <| eq_of_nhds_neBot <|
    (hclus.tendsto_comp' ((hΦ y hy).mono_left
      (inf_le_inf_left _ (tendsto_principal.mpr hf)))).clusterPt.mono hlim

/-! ### Part 1: Multi-link Network Utility Maximization (`NUM`, Eqs. (22.1)–(22.7)) -/

/-- A multi-link network utility maximization (NUM) instance with sources/routes `R`, links `L`,
route incidence `route : R → Finset L`, link capacities `capacity : L → ℝ`, and source utilities
`utility : R → ℝ → ℝ` ([OzdaglarSrikant2007], §22.1, pp. 572–573; [Kelly1997]). -/
structure NetworkUtilityModel (R L : Type*) where
  /-- Set of links traversed by source `r`. -/
  route : R → Finset L
  /-- Available bandwidth capacity `c_l` of link `l`. -/
  capacity : L → ℝ
  /-- Utility function `U_r` of source `r` on `[0, ∞)`. -/
  utility : R → ℝ → ℝ

namespace NetworkUtilityModel

variable {R L : Type*} (M : NetworkUtilityModel R L)

/-- Aggregate arrival rate `y_l = ∑_{r : l ∈ r} x_r` on link `l`. -/
@[expose] def linkLoad [Fintype R] [DecidableEq L] (x : R → ℝ) (l : L) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r => l ∈ M.route r), x r

/-- Aggregate price `q_r = ∑_{l ∈ r} p_l` along route `r` ([OzdaglarSrikant2007], Eq. (22.6)). -/
@[expose] def routePrice (p : L → ℝ) (r : R) : ℝ :=
  ∑ l ∈ M.route r, p l

/-- Feasibility of a rate vector `x : R → ℝ`: `x ≥ 0` and `R x ≤ c`
([OzdaglarSrikant2007], Eqs. (22.1), (22.4)–(22.5)). -/
@[expose] def IsFeasible [Fintype R] [DecidableEq L] (x : R → ℝ) : Prop :=
  (∀ r, 0 ≤ x r) ∧ ∀ l, M.linkLoad x l ≤ M.capacity l

/-- Aggregate social welfare `∑_r U_r(x_r)` of a rate vector `x`. -/
@[expose] def welfare [Fintype R] (x : R → ℝ) : ℝ :=
  ∑ r, M.utility r (x r)

/-- A feasible rate vector `x` is socially optimal if it maximizes aggregate utility over all
feasible rate vectors ([OzdaglarSrikant2007], Eq. (22.1), p. 573). -/
@[expose] def IsSocialOptimum [Fintype R] [DecidableEq L] (x : R → ℝ) : Prop :=
  M.IsFeasible x ∧ ∀ y, M.IsFeasible y → M.welfare y ≤ M.welfare x

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for multi-link network utility maximization
([OzdaglarSrikant2007], §22.1, Eqs. (22.2)–(22.5), p. 573). For general utilities on `[0, ∞)` with
finite right derivative at `0`, stationarity at `x r = 0` is `U'_r(0) ≤ q_r`, reducing to Eq. (22.2)
`U'_r(x r) = q_r` at all strictly positive rates `0 < x r`. -/
structure IsKKT [Fintype R] [DecidableEq L] (x : R → ℝ) (p : L → ℝ) : Prop where
  /-- Primal feasibility: `x ≥ 0` and `R x ≤ c` (Eqs. (22.4)–(22.5)). -/
  feasible : M.IsFeasible x
  /-- Dual nonnegativity: `p ≥ 0` (Eq. (22.5)). -/
  price_nonneg : ∀ l, 0 ≤ p l
  /-- Complementary slackness: `p_l (y_l - c_l) = 0` for every link `l` (Eq. (22.3)). -/
  comp_slack : ∀ l, p l * (M.linkLoad x l - M.capacity l) = 0
  /-- Stationarity inequality: `U'_r(x_r) ≤ q_r` for every source `r`. -/
  deriv_le : ∀ r, derivWithin (M.utility r) (Ici 0) (x r) ≤ M.routePrice p r
  /-- Interior stationarity equality: `U'_r(x_r) = q_r` whenever `0 < x_r` (Eq. (22.2)). -/
  deriv_eq_of_pos : ∀ r, 0 < x r → derivWithin (M.utility r) (Ici 0) (x r) = M.routePrice p r

/-- Adjoint routing identity `qᵀ x = pᵀ R x = pᵀ y` ([OzdaglarSrikant2007], §22.1, p. 575). -/
theorem sum_routePrice_mul_eq_sum_price_mul_linkLoad [Fintype R] [Fintype L] [DecidableEq L]
    (p : L → ℝ) (x : R → ℝ) :
    ∑ r, M.routePrice p r * x r = ∑ l, p l * M.linkLoad x l := by
  classical
  calc ∑ r, M.routePrice p r * x r
      = ∑ r, ∑ l ∈ M.route r, p l * x r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [routePrice, Finset.sum_mul]
    _ = ∑ r, ∑ l : L, if l ∈ M.route r then p l * x r else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext l
          simp
    _ = ∑ l : L, ∑ r : R, if l ∈ M.route r then p l * x r else 0 := Finset.sum_comm
    _ = ∑ l : L, ∑ r ∈ Finset.univ.filter (fun r => l ∈ M.route r), p l * x r := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ l, p l * M.linkLoad x l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [linkLoad, Finset.mul_sum]

theorem linkLoad_add [Fintype R] [DecidableEq L] (x y : R → ℝ) (l : L) :
    M.linkLoad (fun r => x r + y r) l = M.linkLoad x l + M.linkLoad y l := by
  simp only [linkLoad, Finset.sum_add_distrib]

theorem linkLoad_smul [Fintype R] [DecidableEq L] (c : ℝ) (x : R → ℝ) (l : L) :
    M.linkLoad (fun r => c * x r) l = c * M.linkLoad x l := by
  simp only [linkLoad, Finset.mul_sum]

theorem linkLoad_sub [Fintype R] [DecidableEq L] (x y : R → ℝ) (l : L) :
    M.linkLoad (fun r => x r - y r) l = M.linkLoad x l - M.linkLoad y l := by
  simp only [linkLoad, Finset.sum_sub_distrib]

theorem routePrice_sub (p q : L → ℝ) (r : R) :
    M.routePrice (fun l => p l - q l) r = M.routePrice p r - M.routePrice q r := by
  simp only [routePrice, Finset.sum_sub_distrib]

theorem routePrice_add (p q : L → ℝ) (r : R) :
    M.routePrice (fun l => p l + q l) r = M.routePrice p r + M.routePrice q r := by
  simp only [routePrice, Finset.sum_add_distrib]

theorem routePrice_smul (c : ℝ) (p : L → ℝ) (r : R) :
    M.routePrice (fun l => c * p l) r = c * M.routePrice p r := by
  simp only [routePrice, Finset.mul_sum]

/-- **First Welfare Theorem for multi-link shadow pricing** ([OzdaglarSrikant2007], §22.1,
Eqs. (22.1), (22.3)–(22.7), pp. 573–574): if `(x, p)` is feasible with nonnegative link prices
satisfying complementary slackness and each source `r` solves its price-taking problem
`max_{t ≥ 0} (U_r(t) - q_r t)` at `x_r`, then `x` maximizes aggregate social welfare (without
assuming concavity or differentiability). -/
theorem isSocialOptimum_of_priceTaking [Fintype R] [Finite L] [DecidableEq L]
    {x : R → ℝ} {p : L → ℝ} (hx : M.IsFeasible x) (hp : ∀ l, 0 ≤ p l)
    (hcs : ∀ l, p l * (M.linkLoad x l - M.capacity l) = 0)
    (hpt : ∀ r (t : ℝ), 0 ≤ t →
      M.utility r t - M.routePrice p r * t ≤ M.utility r (x r) - M.routePrice p r * x r) :
    M.IsSocialOptimum x := by
  let : Fintype L := Fintype.ofFinite L
  refine ⟨hx, fun y hy => ?_⟩
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r (y r) (hy.1 r)
  simp only [Finset.sum_sub_distrib] at hsum
  rw [M.sum_routePrice_mul_eq_sum_price_mul_linkLoad p y,
    M.sum_routePrice_mul_eq_sum_price_mul_linkLoad p x] at hsum
  have hcap : ∑ l, p l * M.linkLoad y l ≤ ∑ l, p l * M.linkLoad x l := by
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 : p l * M.linkLoad y l ≤ p l * M.capacity l :=
      mul_le_mul_of_nonneg_left (hy.2 l) (hp l)
    have h2 : p l * M.linkLoad x l = p l * M.capacity l := by linarith [hcs l]
    linarith
  change ∑ r, M.utility r (y r) ≤ ∑ r, M.utility r (x r)
  linarith

/-- Price-taking optimality from the KKT stationarity conditions for one source: a concave utility
`u` differentiable on `[0, ∞)` with `u'(x) ≤ q`, and `u'(x) = q` when `x > 0`, has
`u t - q t ≤ u x - q x` for all `t ≥ 0`. -/
private theorem priceTaking_optimal_of_derivWithin {u : ℝ → ℝ} {x q t : ℝ}
    (hconc : ConcaveOn ℝ (Ici 0) u) (hdiff : DifferentiableOn ℝ u (Ici 0)) (hx : 0 ≤ x)
    (hle : derivWithin u (Ici 0) x ≤ q) (heq : 0 < x → derivWithin u (Ici 0) x = q)
    (ht : 0 ≤ t) :
    u t - q * t ≤ u x - q * x := by
  have htan := hconc.le_add_mul_of_hasDerivWithinAt hx ht (hdiff x hx).hasDerivWithinAt
  have hprod : (derivWithin u (Ici 0) x - q) * (t - x) ≤ 0 := by
    rcases eq_or_lt_of_le hx with hx0 | hxpos
    · rw [← hx0, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx0 ▸ hle)) ht
    · rw [heq hxpos, sub_self, zero_mul]
  linarith

/-- **Price-taking decentralization** ([OzdaglarSrikant2007], §22.1, Eqs. (22.6)–(22.7),
pp. 573–574): at any KKT pair `(x, p)` for concave utilities differentiable on `[0, ∞)`, each
source `r` maximizes its price-taking net utility `U_r(t) - q_r t` over `t ≥ 0` at `t = x_r`. -/
theorem IsKKT.priceTaking_optimal [Fintype R] [DecidableEq L] {M : NetworkUtilityModel R L}
    {x : R → ℝ} {p : L → ℝ} (hkkt : M.IsKKT x p)
    (hconc : ∀ r, ConcaveOn ℝ (Ici 0) (M.utility r))
    (hdiff : ∀ r, DifferentiableOn ℝ (M.utility r) (Ici 0))
    (r : R) {t : ℝ} (ht : 0 ≤ t) :
    M.utility r t - M.routePrice p r * t ≤ M.utility r (x r) - M.routePrice p r * x r :=
  priceTaking_optimal_of_derivWithin (hconc r) (hdiff r) (hkkt.feasible.1 r) (hkkt.deriv_le r)
    (hkkt.deriv_eq_of_pos r) ht

/-- **KKT sufficiency** ([OzdaglarSrikant2007], §22.1, Eqs. (22.1)–(22.5), p. 573): every KKT pair
`(x, p)` for concave differentiable utilities is socially optimal. -/
theorem IsKKT.isSocialOptimum [Fintype R] [Finite L] [DecidableEq L] {M : NetworkUtilityModel R L}
    {x : R → ℝ} {p : L → ℝ} (hkkt : M.IsKKT x p)
    (hconc : ∀ r, ConcaveOn ℝ (Ici 0) (M.utility r))
    (hdiff : ∀ r, DifferentiableOn ℝ (M.utility r) (Ici 0)) :
    M.IsSocialOptimum x :=
  M.isSocialOptimum_of_priceTaking hkkt.feasible hkkt.price_nonneg hkkt.comp_slack
    fun r _ ht => hkkt.priceTaking_optimal hconc hdiff r ht

/-- The constraints `R x ≤ c` and `x ≥ 0` of multi-link NUM as one linear map: the link loads
`R x` followed by the negated rates `-x`, so that `M.IsFeasible x ↔ M.constraintMap x ≤ (c, 0)`. -/
private def constraintMap [Fintype R] [DecidableEq L] : (R → ℝ) →ₗ[ℝ] (L ⊕ R → ℝ) where
  toFun x := Sum.elim (M.linkLoad x) (-x)
  map_add' x y := by ext (l | r) <;> simp [linkLoad, Finset.sum_add_distrib, add_comm]
  map_smul' c x := by ext (l | r) <;> simp [linkLoad, Finset.mul_sum]

private theorem isFeasible_iff_constraintMap_le [Fintype R] [DecidableEq L] {x : R → ℝ} :
    M.IsFeasible x ↔ M.constraintMap x ≤ Sum.elim M.capacity 0 := by
  simp [IsFeasible, constraintMap, Pi.le_def, and_comm]

/-- Rate stationarity read off a multiplier identity `p ⬝ᵥ R d - ν ⬝ᵥ d = g ⬝ᵥ d` (tested on
the unit directions `d = Pi.single r 1`): with `ν ≥ 0` and `ν r * x r = 0`, `g r ≤ q_r`, with
equality when `x r > 0`. -/
private theorem le_routePrice_of_forall_dotProduct [Fintype R] [Fintype L] [DecidableEq L]
    {x g ν : R → ℝ} {p : L → ℝ} (hν : ∀ r, 0 ≤ ν r) (hνx : ∀ r, ν r * x r = 0)
    (h : ∀ d, ∑ l, p l * M.linkLoad d l - ν ⬝ᵥ d = g ⬝ᵥ d) :
    (∀ r, g r ≤ M.routePrice p r) ∧ ∀ r, 0 < x r → g r = M.routePrice p r := by
  classical
  have hg : ∀ r, g r = M.routePrice p r - ν r := fun r => by
    simpa [← M.sum_routePrice_mul_eq_sum_price_mul_linkLoad, dotProduct_single, Pi.single_apply]
      using (h (Pi.single r 1)).symm
  exact ⟨fun r => by linarith [hg r, hν r], fun r hr => by
    rw [hg r, (mul_eq_zero.1 (hνx r)).resolve_right hr.ne', sub_zero]⟩

/-- Polyhedral KKT multipliers on `{x ≥ 0 | R x ≤ c}`: if every direction `d` keeping `x + t • d`
feasible for small `t ≥ 0` has `g ⬝ᵥ d ≤ 0`, then nonnegative link prices `p` exist satisfying
complementary slackness and `g_r ≤ q_r` (with equality whenever `x_r > 0`). -/
private theorem exists_prices_of_forall_eventually_le [Fintype R] [Finite L] [DecidableEq L]
    {x g : R → ℝ} (hx : M.IsFeasible x)
    (h : ∀ d, (∀ᶠ t in 𝓝[≥] (0 : ℝ), M.IsFeasible (x + t • d)) → g ⬝ᵥ d ≤ 0) :
    ∃ p : L → ℝ, (∀ l, 0 ≤ p l) ∧
      (∀ l, p l * (M.linkLoad x l - M.capacity l) = 0) ∧
      (∀ r, g r ≤ M.routePrice p r) ∧
      (∀ r, 0 < x r → g r = M.routePrice p r) := by
  let : Fintype L := Fintype.ofFinite L
  obtain ⟨μ, hμ0, hcs, hμ⟩ := M.constraintMap.exists_kkt_of_forall_eventually_le
    (M.isFeasible_iff_constraintMap_le.1 hx) fun d hd =>
      h d (hd.mono fun _ => M.isFeasible_iff_constraintMap_le.2)
  refine ⟨μ ∘ Sum.inl, fun l => hμ0 _, fun l => hcs (.inl l),
    M.le_routePrice_of_forall_dotProduct (fun r => hμ0 (.inr r))
      (fun r => by simpa [constraintMap] using hcs (.inr r)) fun d => ?_⟩
  simpa [constraintMap, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg] using hμ d

/-- First-order condition for welfare maximization along a direction `d` keeping the rates
nonnegative: if `x + t • d` is nonnegative and no better than `x` for small `t ≥ 0`, then the
directional derivative `∑_r U'_r(x_r) d_r` is nonpositive. -/
private theorem derivWithin_dotProduct_nonpos [Fintype R] {x d : R → ℝ}
    (hdiff : ∀ r, DifferentiableOn ℝ (M.utility r) (Ici 0)) (hx : ∀ r, 0 ≤ x r)
    (hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      (∀ r, 0 ≤ (x + t • d) r) ∧ M.welfare (x + t • d) ≤ M.welfare x) :
    (fun r => derivWithin (M.utility r) (Ici 0) (x r)) ⬝ᵥ d ≤ 0 :=
  hasDerivWithinAt_nonpos_of_eventually_le
    (HasDerivWithinAt.fun_sum fun r _ => hasDerivWithinAt_comp_add_mul
      (hdiff r (x r) (hx r)).hasDerivWithinAt (hev.mono fun t ht => by simpa using ht.1 r))
    (hev.mono fun t ht => by simpa [welfare] using ht.2)

/-- **KKT necessity** ([OzdaglarSrikant2007], §22.1, Eqs. (22.2)–(22.5), p. 573): every socially
optimal rate vector `x` for utilities differentiable on `[0, ∞)` admits nonnegative link Lagrange
multipliers `p` satisfying `M.IsKKT x p`. -/
theorem IsSocialOptimum.exists_isKKT [Fintype R] [Finite L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x : R → ℝ} (hopt : M.IsSocialOptimum x)
    (hdiff : ∀ r, DifferentiableOn ℝ (M.utility r) (Ici 0)) :
    ∃ p : L → ℝ, M.IsKKT x p := by
  obtain ⟨p, hp0, hcs, hle, heq⟩ := M.exists_prices_of_forall_eventually_le hopt.1 fun d hd =>
    M.derivWithin_dotProduct_nonpos hdiff hopt.1.1 (hd.mono fun _ ht => ⟨ht.1, hopt.2 _ ht⟩)
  exact ⟨p, hopt.1, hp0, hcs, hle, heq⟩

/-- **KKT characterization of multi-link NUM** ([OzdaglarSrikant2007], §22.1, Eqs. (22.1)–(22.5),
p. 573): for concave utilities differentiable on `[0, ∞)`, a rate vector `x` is socially optimal
if and only if it admits nonnegative link Lagrange multipliers `p` satisfying `M.IsKKT x p`. -/
theorem isSocialOptimum_iff_exists_isKKT [Fintype R] [Finite L] [DecidableEq L]
    (hconc : ∀ r, ConcaveOn ℝ (Ici 0) (M.utility r))
    (hdiff : ∀ r, DifferentiableOn ℝ (M.utility r) (Ici 0)) {x : R → ℝ} :
    M.IsSocialOptimum x ↔ ∃ p : L → ℝ, M.IsKKT x p :=
  ⟨fun hopt => hopt.exists_isKKT hdiff, fun ⟨_, hkkt⟩ => hkkt.isSocialOptimum hconc hdiff⟩

/-- On nonempty routes with nonnegative capacities, a nonnegative rate vector within the link
capacities sends at most `∑_{l ∈ r} c_l` on each route `r`. -/
private theorem le_sum_capacity_of_linkLoad_le [Fintype R] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 ≤ M.capacity l) {x : R → ℝ}
    (hx0 : ∀ r, 0 ≤ x r) (hload : ∀ l, M.linkLoad x l ≤ M.capacity l) (r : R) :
    x r ≤ ∑ l ∈ M.route r, M.capacity l := by
  obtain ⟨l, hl⟩ := hroute r
  have h1 : x r ≤ M.linkLoad x l :=
    Finset.single_le_sum (f := x) (fun r' _ => hx0 r')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hl⟩)
  exact (h1.trans (hload l)).trans (Finset.single_le_sum (fun l' _ => hcap l') hl)

private theorem isCompact_isFeasible [Fintype R] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 ≤ M.capacity l) :
    IsCompact {x : R → ℝ | M.IsFeasible x} :=
  (isCompact_univ_pi fun r : R => isCompact_Icc (a := (0 : ℝ))
    (b := ∑ l ∈ M.route r, M.capacity l)).of_isClosed_subset
    (by simpa only [M.isFeasible_iff_constraintMap_le] using
      isClosed_le M.constraintMap.continuous_of_finiteDimensional continuous_const)
    fun x hx r _ => ⟨hx.1 r, M.le_sum_capacity_of_linkLoad_le hroute hcap hx.1 hx.2 r⟩

/-- Existence of a socially optimal rate allocation when every source uses at least one link, link
capacities are nonnegative, and utilities are continuous on `[0, ∞)`. -/
theorem exists_isSocialOptimum [Fintype R] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 ≤ M.capacity l)
    (hcont : ∀ r, ContinuousOn (M.utility r) (Ici 0)) :
    ∃ x, M.IsSocialOptimum x := by
  have hne : ({x : R → ℝ | M.IsFeasible x}).Nonempty :=
    ⟨0, fun _ => le_rfl, fun l => by simp [linkLoad, hcap l]⟩
  have hcont_w : ContinuousOn M.welfare {x : R → ℝ | M.IsFeasible x} :=
    continuousOn_finsetSum _ fun r _ =>
      (hcont r).comp (continuous_apply r).continuousOn fun x hx => hx.1 r
  obtain ⟨x, hx, hmax⟩ := (M.isCompact_isFeasible hroute hcap).exists_isMaxOn hne hcont_w
  exact ⟨x, hx, fun y hy => hmax hy⟩

/-- Existence of a KKT optimal primal-dual pair `(x, p)` solving multi-link NUM
([OzdaglarSrikant2007], §22.1, Eqs. (22.1)–(22.5), p. 573). -/
theorem exists_isKKT [Fintype R] [Finite L] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 ≤ M.capacity l)
    (hdiff : ∀ r, DifferentiableOn ℝ (M.utility r) (Ici 0)) :
    ∃ x p, M.IsKKT x p ∧ M.IsSocialOptimum x := by
  obtain ⟨x, hopt⟩ := M.exists_isSocialOptimum hroute hcap fun r => (hdiff r).continuousOn
  obtain ⟨p, hkkt⟩ := hopt.exists_isKKT hdiff
  exact ⟨x, p, hkkt, hopt⟩

/-- **Uniqueness of the socially optimal rate vector** ([OzdaglarSrikant2007], §22.1, p. 573):
when every utility function is strictly concave on `[0, ∞)`, any two social optima coincide. -/
theorem IsSocialOptimum.eq_of_strictConcaveOn [Fintype R] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x₁ x₂ : R → ℝ}
    (h₁ : M.IsSocialOptimum x₁) (h₂ : M.IsSocialOptimum x₂)
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (M.utility r)) :
    x₁ = x₂ := by
  by_contra hne
  obtain ⟨r₀, hr₀⟩ : ∃ r, x₁ r ≠ x₂ r := Function.ne_iff.mp hne
  let m : R → ℝ := fun r => (1 / 2 : ℝ) * x₁ r + (1 / 2 : ℝ) * x₂ r
  have hm : M.IsFeasible m := by
    refine ⟨fun r => by dsimp only [m]; linarith [h₁.1.1 r, h₂.1.1 r], fun l => ?_⟩
    have hload : M.linkLoad m l =
        (1 / 2 : ℝ) * M.linkLoad x₁ l + (1 / 2 : ℝ) * M.linkLoad x₂ l := by
      simp only [m, M.linkLoad_add, M.linkLoad_smul]
    linarith [h₁.1.2 l, h₂.1.2 l]
  have hle : ∀ r, (1 / 2 : ℝ) * M.utility r (x₁ r) + (1 / 2 : ℝ) * M.utility r (x₂ r) ≤
      M.utility r (m r) := fun r =>
    (hstrict r).concaveOn.2 (h₁.1.1 r) (h₂.1.1 r) (by norm_num) (by norm_num) (by norm_num)
  have hlt : (1 / 2 : ℝ) * M.utility r₀ (x₁ r₀) + (1 / 2 : ℝ) * M.utility r₀ (x₂ r₀) <
      M.utility r₀ (m r₀) :=
    (hstrict r₀).2 (h₁.1.1 r₀) (h₂.1.1 r₀) hr₀ (by norm_num) (by norm_num) (by norm_num)
  have hsum := Finset.sum_lt_sum (fun r _ => hle r) ⟨r₀, Finset.mem_univ r₀, hlt⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hopt1 := h₁.2 m hm
  have hopt2 := h₂.2 m hm
  change ∑ r, M.utility r (m r) ≤ ∑ r, M.utility r (x₁ r) at hopt1
  change ∑ r, M.utility r (m r) ≤ ∑ r, M.utility r (x₂ r) at hopt2
  linarith

/-- **Uniqueness of link Lagrange multipliers** ([OzdaglarSrikant2007], §22.1, p. 575): when the
routing matrix has full row rank (`Function.Injective M.routePrice`), any two KKT multiplier
vectors at a strictly positive optimal rate vector `x > 0` are equal. -/
theorem IsKKT.price_eq_of_injective_routePrice [Fintype R] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x : R → ℝ} {p₁ p₂ : L → ℝ}
    (h₁ : M.IsKKT x p₁) (h₂ : M.IsKKT x p₂) (hx : ∀ r, 0 < x r)
    (hinj : Function.Injective M.routePrice) :
    p₁ = p₂ :=
  hinj <| funext fun r =>
    (h₁.deriv_eq_of_pos r (hx r)).symm.trans (h₂.deriv_eq_of_pos r (hx r))

/-! ### Part 2: Weighted Proportional Fairness and Myopic Bid Alignment (Eqs. (22.8)–(22.12)) -/

/-- A strictly positive feasible rate vector `x` is **weighted proportionally fair** for positive
bids `w` if `∑_r w_r (y_r - x_r) / x_r ≤ 0` for every feasible rate vector `y`
([OzdaglarSrikant2007], §22.1, p. 574; [Vazirani2007], §5.13, p. 125; [Kelly1997]). -/
@[expose] def IsWeightedPropFair [Fintype R] [DecidableEq L] (w x : R → ℝ) : Prop :=
  M.IsFeasible x ∧ (∀ r, 0 < x r) ∧
    ∀ y, M.IsFeasible y → ∑ r, w r * (y r - x r) / x r ≤ 0

/-- KKT conditions for the weighted proportionally fair optimization problem `max ∑_r w_r log x_r`
([OzdaglarSrikant2007], §22.1, Eqs. (22.9)–(22.12), p. 574). -/
structure IsWeightedPropFairKKT [Fintype R] [DecidableEq L]
    (w x : R → ℝ) (p : L → ℝ) : Prop where
  /-- Primal feasibility (Eqs. (22.11)–(22.12)). -/
  feasible : M.IsFeasible x
  /-- Strict positivity of equilibrium rates `x* > 0` (so `w_r / x*_r` is finite). -/
  rate_pos : ∀ r, 0 < x r
  /-- Dual nonnegativity: `p* ≥ 0` (Eq. (22.12)). -/
  price_nonneg : ∀ l, 0 ≤ p l
  /-- Complementary slackness: `p*_l (y*_l - c_l) = 0` for every link `l` (Eq. (22.10)). -/
  comp_slack : ∀ l, p l * (M.linkLoad x l - M.capacity l) = 0
  /-- Rate-price equation `w_r / x*_r = ∑_{l ∈ r} p*_l` (Eq. (22.9)). -/
  rate_eq : ∀ r, w r / x r = M.routePrice p r

/-- Uniqueness of the weighted proportionally fair allocation for positive bids `w > 0`. -/
theorem IsWeightedPropFair.eq_of_isWeightedPropFair [Fintype R] [DecidableEq L]
    {M : NetworkUtilityModel R L} {w x₁ x₂ : R → ℝ} (hw : ∀ r, 0 < w r)
    (h₁ : M.IsWeightedPropFair w x₁) (h₂ : M.IsWeightedPropFair w x₂) :
    x₁ = x₂ := by
  have hsum_le : ∑ r, w r * (x₂ r - x₁ r) ^ 2 / (x₁ r * x₂ r) ≤ 0 := by
    have heq : ∀ r, w r * (x₂ r - x₁ r) ^ 2 / (x₁ r * x₂ r) =
        w r * (x₂ r - x₁ r) / x₁ r + w r * (x₁ r - x₂ r) / x₂ r := fun r => by
      have h1 : x₁ r ≠ 0 := (h₁.2.1 r).ne'
      have h2 : x₂ r ≠ 0 := (h₂.2.1 r).ne'
      field_simp [h1, h2]
      ring
    simp_rw [heq, Finset.sum_add_distrib]
    linarith [h₁.2.2 x₂ h₂.1, h₂.2.2 x₁ h₁.1]
  have hterm_nonneg : ∀ r ∈ (Finset.univ : Finset R),
      0 ≤ w r * (x₂ r - x₁ r) ^ 2 / (x₁ r * x₂ r) := fun r _ =>
    div_nonneg (mul_nonneg (hw r).le (sq_nonneg _)) (mul_nonneg (h₁.2.1 r).le (h₂.2.1 r).le)
  have hsum_zero : ∑ r, w r * (x₂ r - x₁ r) ^ 2 / (x₁ r * x₂ r) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg hterm_nonneg)
  funext r
  have hr := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero r (Finset.mem_univ r)
  have hden : 0 < x₁ r * x₂ r := mul_pos (h₁.2.1 r) (h₂.2.1 r)
  have hnum : w r * (x₂ r - x₁ r) ^ 2 = 0 := (div_eq_zero_iff.mp hr).resolve_right hden.ne'
  have hsq : (x₂ r - x₁ r) ^ 2 = 0 := (mul_eq_zero.mp hnum).resolve_left (hw r).ne'
  linarith [sq_eq_zero_iff.mp hsq]

/-- Equivalence between weighted proportional fairness (`∑_r w_r (y_r - x_r) / x_r ≤ 0`) and
maximizing `∑_r w_r log x_r` over positive feasible rate vectors ([OzdaglarSrikant2007], §22.1,
Eq. (22.8), p. 574; [Vazirani2007], §5.13, p. 125). -/
theorem isWeightedPropFair_iff_max_log [Fintype R] [DecidableEq L]
    {w x : R → ℝ} (hw : ∀ r, 0 < w r) :
    M.IsWeightedPropFair w x ↔
      M.IsFeasible x ∧ (∀ r, 0 < x r) ∧
        ∀ y, M.IsFeasible y → (∀ r, 0 < y r) →
          ∑ r, w r * Real.log (y r) ≤ ∑ r, w r * Real.log (x r) := by
  constructor
  · rintro ⟨hx, hxpos, hpf⟩
    refine ⟨hx, hxpos, fun y hy hypos => ?_⟩
    have hlog : ∀ r, w r * Real.log (y r) ≤
        w r * Real.log (x r) + w r * (y r - x r) / x r := fun r => by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hypos r) (hxpos r))
      rw [Real.log_div (hypos r).ne' (hxpos r).ne'] at h1
      have h2 : y r / x r - 1 = (y r - x r) / x r := by field_simp [(hxpos r).ne']
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (hw r).le
      linarith [show w r * ((y r - x r) / x r) = w r * (y r - x r) / x r by ring]
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hlog r
    rw [Finset.sum_add_distrib] at hsum
    linarith [hpf y hy]
  · rintro ⟨hx, hxpos, hmax⟩
    refine ⟨hx, hxpos, fun y hy => ?_⟩
    let φ : ℝ → ℝ := fun t => ∑ r, w r * Real.log ((1 - t) * x r + t * y r)
    have hderiv_r : ∀ r : R, HasDerivWithinAt
        (fun t => w r * Real.log ((1 - t) * x r + t * y r))
        (w r * (y r - x r) / x r) (Ici 0) 0 := fun r => by
      have haff : HasDerivAt (fun t : ℝ => (1 - t) * x r + t * y r) (y r - x r) 0 := by
        have h1 : (fun t : ℝ => (1 - t) * x r + t * y r) = fun t => x r + t * (y r - x r) := by
          ext t; ring
        rw [h1]
        simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (y r - x r)).const_add (x r)
      have hval : (1 - (0 : ℝ)) * x r + 0 * y r = x r := by ring
      have hlog : HasDerivAt Real.log (x r)⁻¹ ((1 - (0 : ℝ)) * x r + 0 * y r) := by
        rw [hval]
        exact Real.hasDerivAt_log (hxpos r).ne'
      have hcomp := (hlog.comp (0 : ℝ) haff).const_mul (w r)
      have hder_eq : w r * ((x r)⁻¹ * (y r - x r)) = w r * (y r - x r) / x r := by
        field_simp [(hxpos r).ne']
      rw [← hder_eq]
      exact hcomp.hasDerivWithinAt
    have hderiv : HasDerivWithinAt φ (∑ r, w r * (y r - x r) / x r) (Ici 0) 0 :=
      HasDerivWithinAt.fun_sum fun r _ => hderiv_r r
    have hle_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), φ t ≤ φ 0 := by
      filter_upwards [Ico_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with t ht
      let z : R → ℝ := fun r => (1 - t) * x r + t * y r
      have hz_pos : ∀ r, 0 < z r := fun r => by
        dsimp only [z]
        have h1 : 0 < (1 - t) * x r := mul_pos (sub_pos.mpr ht.2) (hxpos r)
        have h2 : 0 ≤ t * y r := mul_nonneg ht.1 (hy.1 r)
        linarith
      have hz_feas : M.IsFeasible z := by
        refine ⟨fun r => (hz_pos r).le, fun l => ?_⟩
        have hload : M.linkLoad z l = (1 - t) * M.linkLoad x l + t * M.linkLoad y l := by
          simp only [z, M.linkLoad_add, M.linkLoad_smul]
        rw [hload]
        nlinarith [ht.1, ht.2, hx.2 l, hy.2 l]
      simpa only [φ, sub_zero, one_mul, zero_mul, add_zero] using hmax z hz_feas hz_pos
    exact hasDerivWithinAt_nonpos_of_eventually_le hderiv hle_ev

/-- **KKT characterization of weighted proportional fairness** ([OzdaglarSrikant2007], §22.1,
Eqs. (22.8)–(22.12), p. 574): `x` is weighted proportionally fair for bids `w` if and only if there
exist link prices `p` satisfying Eqs. (22.9)–(22.12). -/
theorem isWeightedPropFair_iff_exists_kkt [Fintype R] [Finite L] [DecidableEq L]
    {w x : R → ℝ} :
    M.IsWeightedPropFair w x ↔ ∃ p : L → ℝ, M.IsWeightedPropFairKKT w x p := by
  let : Fintype L := Fintype.ofFinite L
  constructor
  · intro hpf
    have hno : ∀ d, (∀ᶠ t in 𝓝[≥] (0 : ℝ), M.IsFeasible (x + t • d)) →
        (fun r => w r / x r) ⬝ᵥ d ≤ 0 := by
      intro d hfeas_ev
      obtain ⟨t, ht_feas, ht_pos⟩ :=
        ((hfeas_ev.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)).and
          self_mem_nhdsWithin).exists
      have hpf_t := hpf.2.2 _ ht_feas
      have hfactor : ∑ r, w r * ((x + t • d) r - x r) / x r =
          t * ∑ r, (w r / x r) * d r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfactor] at hpf_t
      exact nonpos_of_mul_nonpos_right hpf_t (mem_Ioi.mp ht_pos)
    obtain ⟨p, hp0, hcs, _, heq⟩ := M.exists_prices_of_forall_eventually_le hpf.1 hno
    exact ⟨p, hpf.1, hpf.2.1, hp0, hcs, fun r => heq r (hpf.2.1 r)⟩
  · rintro ⟨p, hkkt⟩
    refine ⟨hkkt.feasible, hkkt.rate_pos, fun y hy => ?_⟩
    have heq : ∑ r, w r * (y r - x r) / x r = ∑ r, M.routePrice p r * (y r - x r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hkkt.rate_eq r]
      ring
    rw [heq]
    have hdiff : ∑ r, M.routePrice p r * (y r - x r) =
        ∑ l, p l * (M.linkLoad y l - M.linkLoad x l) := by
      simpa only [M.linkLoad_sub] using
        M.sum_routePrice_mul_eq_sum_price_mul_linkLoad p (fun r => y r - x r)
    rw [hdiff]
    refine Finset.sum_nonpos fun l _ => ?_
    have h1 : p l * M.linkLoad y l ≤ p l * M.capacity l :=
      mul_le_mul_of_nonneg_left (hy.2 l) (hkkt.price_nonneg l)
    have h2 : p l * M.linkLoad x l = p l * M.capacity l := by linarith [hkkt.comp_slack l]
    linarith

/-- **Existence and uniqueness of weighted proportionally fair allocation** ([OzdaglarSrikant2007],
§22.1, Eqs. (22.8)–(22.12), p. 574): for positive bids `w`, positive link capacities, and nonempty
routes, there is a unique weighted proportionally fair rate vector `x*`, together with link
Lagrange multipliers `p*` satisfying Eqs. (22.9)–(22.12). -/
theorem existsUnique_isWeightedPropFair [Fintype R] [Finite L] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 < M.capacity l)
    {w : R → ℝ} (hw : ∀ r, 0 < w r) :
    (∃! x, M.IsWeightedPropFair w x) ∧
      ∃ x p, M.IsWeightedPropFair w x ∧ M.IsWeightedPropFairKKT w x p := by
  classical
  let : Fintype L := Fintype.ofFinite L
  have hex : ∃ x, M.IsWeightedPropFair w x := by
    by_cases hR : Nonempty R
    · have : Nonempty R := hR
      obtain ⟨r₀⟩ := hR
      obtain ⟨l₀, _⟩ := hroute r₀
      have hL : (Finset.univ : Finset L).Nonempty := ⟨l₀, Finset.mem_univ l₀⟩
      have hRne : (Finset.univ : Finset R).Nonempty := ⟨r₀, Finset.mem_univ r₀⟩
      let cMin : ℝ := Finset.univ.inf' hL M.capacity
      let cMax : ℝ := Finset.univ.sup' hL M.capacity
      have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff hL).mpr fun l _ => hcap l
      have hcMax_pos : 0 < cMax :=
        lt_of_lt_of_le (hcap l₀) (Finset.le_sup' M.capacity (Finset.mem_univ l₀))
      have hcard_pos : (0 : ℝ) < (Fintype.card R : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      let x₀ : R → ℝ := fun _ => cMin / (Fintype.card R : ℝ)
      have hx₀_pos : ∀ r, 0 < x₀ r := fun _ => div_pos hcMin_pos hcard_pos
      have hx₀_feas : M.IsFeasible x₀ := by
        refine ⟨fun r => (hx₀_pos r).le, fun l => ?_⟩
        have h1 : M.linkLoad x₀ l ≤ ∑ _r : R, cMin / (Fintype.card R : ℝ) := by
          rw [linkLoad]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => (div_pos hcMin_pos hcard_pos).le
        have h2 : ∑ _r : R, cMin / (Fintype.card R : ℝ) = cMin := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_div_cancel₀ _ hcard_pos.ne']
        exact (h1.trans h2.le).trans (Finset.inf'_le M.capacity (Finset.mem_univ l))
      have hfeas_le_cMax : ∀ x, M.IsFeasible x → ∀ r, x r ≤ cMax := fun x hx r => by
        obtain ⟨l, hl⟩ := hroute r
        have h1 : x r ≤ M.linkLoad x l :=
          Finset.single_le_sum (f := x) (fun r' _ => hx.1 r')
            (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hl⟩)
        exact (h1.trans (hx.2 l)).trans (Finset.le_sup' M.capacity (Finset.mem_univ l))
      let wMin : ℝ := Finset.univ.inf' hRne w
      have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff hRne).mpr fun r _ => hw r
      let B : ℝ := ∑ r, w r * (|Real.log cMax| + |Real.log (x₀ r)|) + 1
      have hB_pos : 0 < B := by
        have hsum0 : 0 ≤ ∑ r, w r * (|Real.log cMax| + |Real.log (x₀ r)|) :=
          Finset.sum_nonneg fun r _ => mul_nonneg (hw r).le (by positivity)
        linarith
      let ε : ℝ := min (cMin / (Fintype.card R : ℝ)) (Real.exp (-(B / wMin)))
      have hε_pos : 0 < ε := lt_min (div_pos hcMin_pos hcard_pos) (Real.exp_pos _)
      have hε_le_x₀ : ∀ r, ε ≤ x₀ r := fun _ => min_le_left _ _
      have hlog_ε : Real.log ε ≤ -(B / wMin) := by
        calc Real.log ε ≤ Real.log (Real.exp (-(B / wMin))) :=
              Real.log_le_log hε_pos (min_le_right _ _)
          _ = -(B / wMin) := Real.log_exp _
      let K : Set (R → ℝ) := {x | M.IsFeasible x ∧ ∀ r, ε ≤ x r}
      have hK_compact : IsCompact K := by
        have hclosed : IsClosed {x : R → ℝ | ∀ r, ε ≤ x r} := by
          simpa only [Set.ofPred_forall] using
            isClosed_iInter fun r => isClosed_le continuous_const (continuous_apply r)
        exact (M.isCompact_isFeasible hroute fun l => (hcap l).le).inter_right hclosed
      have hK_ne : K.Nonempty := ⟨x₀, hx₀_feas, hε_le_x₀⟩
      have hcont_log : ContinuousOn (fun x : R → ℝ => ∑ r, w r * Real.log (x r)) K :=
        continuousOn_finsetSum _ fun r _ => continuousOn_const.mul <|
          Real.continuousOn_log.comp (continuous_apply r).continuousOn
            fun x hx => ne_of_gt (lt_of_lt_of_le hε_pos (hx.2 r))
      obtain ⟨xStar, hxStar_K, hxStar_max⟩ := hK_compact.exists_isMaxOn hK_ne hcont_log
      refine ⟨xStar, (M.isWeightedPropFair_iff_max_log hw).mpr
        ⟨hxStar_K.1, fun r => lt_of_lt_of_le hε_pos (hxStar_K.2 r), fun y hy hypos => ?_⟩⟩
      by_cases hyK : ∀ r, ε ≤ y r
      · exact hxStar_max ⟨hy, hyK⟩
      · push Not at hyK
        obtain ⟨r₁, hr₁⟩ := hyK
        have hlt_x₀ : ∑ r, w r * Real.log (y r) < ∑ r, w r * Real.log (x₀ r) := by
          have h1 : w r₁ * Real.log (y r₁) ≤ -B := by
            have hly : Real.log (y r₁) ≤ -(B / wMin) :=
              (Real.log_le_log (hypos r₁) hr₁.le).trans hlog_ε
            have hneg_w : w r₁ * (-(B / wMin)) ≤ wMin * (-(B / wMin)) := by
              have hwm : wMin ≤ w r₁ := Finset.inf'_le w (Finset.mem_univ r₁)
              have hdiv : 0 ≤ B / wMin := div_nonneg hB_pos.le hwMin_pos.le
              nlinarith
            have hcancel : wMin * (-(B / wMin)) = -B := by
              field_simp [hwMin_pos.ne']
            exact (mul_le_mul_of_nonneg_left hly (hw r₁).le).trans (hneg_w.trans hcancel.le)
          have h2 : ∑ r ∈ Finset.univ.erase r₁, w r * Real.log (y r) ≤
              ∑ r, w r * |Real.log cMax| := by
            calc ∑ r ∈ Finset.univ.erase r₁, w r * Real.log (y r)
                ≤ ∑ r ∈ Finset.univ.erase r₁, w r * |Real.log cMax| := by
                  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hw r).le
                  exact (Real.log_le_log (hypos r) (hfeas_le_cMax y hy r)).trans (le_abs_self _)
              _ ≤ ∑ r, w r * |Real.log cMax| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                    fun r _ _ => mul_nonneg (hw r).le (abs_nonneg _)
          have h3 : -(∑ r, w r * |Real.log (x₀ r)|) ≤ ∑ r, w r * Real.log (x₀ r) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun r _ => ?_
            have := neg_abs_le (Real.log (x₀ r))
            nlinarith [hw r]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁)]
          have hB_exp : B = ∑ r, w r * |Real.log cMax| + ∑ r, w r * |Real.log (x₀ r)| + 1 := by
            simp only [B, mul_add, Finset.sum_add_distrib]
          linarith
        exact hlt_x₀.le.trans (hxStar_max ⟨hx₀_feas, hε_le_x₀⟩)
    · have : IsEmpty R := not_nonempty_iff.mp hR
      refine ⟨isEmptyElim, ⟨fun r => isEmptyElim r, fun l => by
        simp only [linkLoad, Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty]
        exact (hcap l).le⟩, fun r => isEmptyElim r, fun _ _ => by simp⟩
  obtain ⟨x, hx⟩ := hex
  obtain ⟨p, hkkt⟩ := M.isWeightedPropFair_iff_exists_kkt.mp hx
  exact ⟨⟨x, hx, fun y hy => hy.eq_of_isWeightedPropFair hw hx⟩, ⟨x, p, hx, hkkt⟩⟩

/-- **Alignment of social optimality with weighted proportional fairness** ([OzdaglarSrikant2007],
§22.1, p. 574): if `(x̂, p̂)` satisfies KKT for general utilities with `x̂ > 0` and positive
marginal utilities, setting `w_r = x̂_r U'_r(x̂_r)` makes `(x̂, p̂)` satisfy Eqs. (22.9)–(22.12)
and makes `x̂` the unique weighted proportionally fair allocation for `w`. -/
theorem IsKKT.isWeightedPropFairKKT_of_myopicBids [Fintype R] [Finite L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x : R → ℝ} {p : L → ℝ}
    (hkkt : M.IsKKT x p) (hx : ∀ r, 0 < x r)
    (hderiv_pos : ∀ r, 0 < derivWithin (M.utility r) (Ici 0) (x r)) :
    let w : R → ℝ := fun r => x r * derivWithin (M.utility r) (Ici 0) (x r)
    (∀ r, 0 < w r) ∧ M.IsWeightedPropFairKKT w x p ∧ M.IsWeightedPropFair w x := by
  intro w
  have hw : ∀ r, 0 < w r := fun r => mul_pos (hx r) (hderiv_pos r)
  have hwpf_kkt : M.IsWeightedPropFairKKT w x p :=
    ⟨hkkt.feasible, hx, hkkt.price_nonneg, hkkt.comp_slack, fun r => by
      dsimp only [w]
      rw [mul_div_cancel_left₀ _ (hx r).ne']
      exact hkkt.deriv_eq_of_pos r (hx r)⟩
  exact ⟨hw, hwpf_kkt, M.isWeightedPropFair_iff_exists_kkt.mpr ⟨p, hwpf_kkt⟩⟩

/-! ### Part 3: Dual Congestion Control Lyapunov Stability and Convergence (Eqs. (22.13)–(22.15)) -/

/-- Shared route-price lower barrier for any Carathéodory projected excess-demand trajectory with
time-varying service rate `svc t l ≤ M.capacity l` (covering both wireline and wireless models). -/
theorem routePrice_ge_of_barrier [Fintype R] [DecidableEq L]
    {x : ℝ → R → ℝ} {svc : ℝ → L → ℝ} {p : ℝ → L → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (M.linkLoad (x s) l - svc s l) (p s l)) volume 0 t ∧
        p t l = p 0 l +
          ∫ s in (0 : ℝ)..t, projDrift (M.linkLoad (x s) l - svc s l) (p s l))
    (hsvc : ∀ t ∈ Ici (0 : ℝ), ∀ l, svc t l ≤ M.capacity l)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    {r : R} {qMin : ℝ} (hq0 : qMin ≤ M.routePrice (p 0) r)
    (hbarrier : ∀ s ∈ Ici (0 : ℝ), M.routePrice (p s) r < qMin →
      ∀ l ∈ M.route r, M.capacity l < x s r) :
    ∀ t ∈ Ici (0 : ℝ), qMin ≤ M.routePrice (p t) r := by
  intro t ht
  by_contra hlt
  push Not at hlt
  let g : ℝ → ℝ := fun s => M.routePrice (p s) r
  let g' : ℝ → ℝ := fun s =>
    ∑ l ∈ M.route r, projDrift (M.linkLoad (x s) l - svc s l) (p s l)
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    refine continuousOn_finsetSum _ fun l _ => ?_
    simpa only [uIcc_of_le (mem_Ici.mp ht)] using continuousOn_of_integral_traj (hp l) le_rfl ht
  let S : Set ℝ := {s ∈ Icc 0 t | qMin ≤ g s}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hq0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs => hs.1.2⟩
  have hS_closed : IsClosed S :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq => by
    have : qMin ≤ g t := heq ▸ hs₀_mem.2
    linarith
  have hsub_l : ∀ l ∈ M.route r,
      IntervalIntegrable (fun s => projDrift (M.linkLoad (x s) l - svc s l) (p s l)) volume s₀ t ∧
        p t l - p s₀ l = ∫ s in s₀..t, projDrift (M.linkLoad (x s) l - svc s l) (p s l) :=
    fun l _ => integral_traj_sub (hp l) hs₀_mem.1.1 ht
  have hg_sub : g t - g s₀ = ∫ s in s₀..t, g' s := by
    calc g t - g s₀
        = ∑ l ∈ M.route r, (p t l - p s₀ l) := by
            simp only [g, routePrice, Finset.sum_sub_distrib]
      _ = ∑ l ∈ M.route r, ∫ s in s₀..t, projDrift (M.linkLoad (x s) l - svc s l) (p s l) :=
            Finset.sum_congr rfl fun l hl => (hsub_l l hl).2
      _ = ∫ s in s₀..t, g' s :=
            (intervalIntegral.integral_finsetSum fun l hl => (hsub_l l hl).1).symm
  have hg_nonneg : 0 ≤ ∫ s in s₀..t, g' s := by
    rw [intervalIntegral.integral_of_le hs₀_lt.le]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
    have hs0 : 0 ≤ s := hs₀_mem.1.1.trans hs.1.le
    have hs_lt_qMin : g s < qMin := by
      by_contra hge
      push Not at hge
      have hsS : s ∈ S := ⟨⟨hs0, hs.2⟩, hge⟩
      linarith [le_csSup hS_bdd hsS, hs.1]
    refine Finset.sum_nonneg fun l hl => ?_
    have hcap_lt : M.capacity l < x s r := hbarrier s hs0 hs_lt_qMin l hl
    have hload_ge : x s r ≤ M.linkLoad (x s) l :=
      Finset.single_le_sum (f := x s) (fun r' _ => hx0 s hs0 r')
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hl⟩)
    have hexcess : 0 ≤ M.linkLoad (x s) l - svc s l := by linarith [hsvc s hs0 l]
    exact hexcess.trans (le_projDrift _ _)
  linarith [hs₀_mem.2]

/-- Route prices `t ↦ M.routePrice (p t) r` are uniformly continuous (indeed Lipschitz) on
`[0, ∞)` when rates and service rates are uniformly bounded there. -/
private theorem uniformContinuousOn_routePrice_of_bounded [Fintype R] [Finite L] [DecidableEq L]
    {x : ℝ → R → ℝ} {svc : ℝ → L → ℝ} {p : ℝ → L → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (M.linkLoad (x s) l - svc s l) (p s l)) volume 0 t ∧
        p t l = p 0 l +
          ∫ s in (0 : ℝ)..t, projDrift (M.linkLoad (x s) l - svc s l) (p s l))
    {X : R → ℝ} (hx : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r ∧ x t r ≤ X r)
    (hsvc : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ svc t l ∧ svc t l ≤ M.capacity l) :
    ∀ r, UniformContinuousOn (fun t => M.routePrice (p t) r) (Ici 0) := by
  let : Fintype L := Fintype.ofFinite L
  let B : ℝ := (∑ r : R, max (X r) 0) + ∑ l : L, max (M.capacity l) 0
  have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _)
    (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have hlink_lip : ∀ l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      |p s l - p t l| ≤ B * |s - t| := by
    intro l s hs t ht
    have hsub := (integral_traj_sub (hp l) ht hs).2
    rw [hsub, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    have hu0 : 0 ≤ u := (le_min ht hs).trans hu.1.le
    have hload_nn : 0 ≤ M.linkLoad (x u) l := Finset.sum_nonneg fun r _ => (hx u hu0 r).1
    have hload_le : M.linkLoad (x u) l ≤ ∑ r : R, max (X r) 0 := by
      calc M.linkLoad (x u) l
          ≤ ∑ r ∈ Finset.univ.filter (fun r => l ∈ M.route r), max (X r) 0 :=
            Finset.sum_le_sum fun r _ => (hx u hu0 r).2.trans (le_max_left _ _)
        _ ≤ ∑ r : R, max (X r) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => le_max_right _ _
    have hsvc_le : svc u l ≤ ∑ l' : L, max (M.capacity l') 0 :=
      (hsvc u hu0 l).2.trans ((le_max_left _ _).trans
        (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ l)))
    have habs_le : |M.linkLoad (x u) l - svc u l| ≤ B := by
      rw [abs_le]
      exact ⟨by linarith [(hsvc u hu0 l).1], by linarith [(hsvc u hu0 l).1]⟩
    rw [Real.norm_eq_abs]
    exact (abs_projDrift_le _ _).trans habs_le
  refine fun r => (LipschitzOnWith.of_dist_le_mul
    (K := ⟨(Fintype.card L : ℝ) * B, mul_nonneg (Nat.cast_nonneg _) hB0⟩)
    fun s hs t ht => ?_).uniformContinuousOn
  rw [Real.dist_eq, Real.dist_eq, ← M.routePrice_sub, routePrice]
  calc |∑ l ∈ M.route r, (p s l - p t l)|
      ≤ ∑ l ∈ M.route r, |p s l - p t l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ M.route r, B * |s - t| := Finset.sum_le_sum fun l _ => hlink_lip l s hs t ht
    _ = ((M.route r).card : ℝ) * (B * |s - t|) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card L : ℝ) * (B * |s - t|) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB0 (abs_nonneg _))
        exact_mod_cast Finset.card_le_univ (M.route r)
    _ = (Fintype.card L : ℝ) * B * |s - t| := by ring

/-- When `M.routePrice` is injective (full row rank of `R`), convergence of route prices
`M.routePrice (p t) → M.routePrice pStar` implies convergence of link prices `p t → pStar`. -/
private theorem tendsto_price_of_tendsto_routePrice [Finite R]
    {p : ℝ → L → ℝ} {pStar : L → ℝ} (hinj : Function.Injective M.routePrice)
    (hq : Tendsto (fun t => M.routePrice (p t)) atTop (𝓝 (M.routePrice pStar))) :
    Tendsto p atTop (𝓝 pStar) := by
  let f : (L → ℝ) →ₗ[ℝ] (R → ℝ) :=
    { toFun := M.routePrice
      map_add' := fun a b => funext fun r => M.routePrice_add a b r
      map_smul' := fun c a => funext fun r => M.routePrice_smul c a r }
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hker
  have hg_cont : Continuous g := g.continuous_of_finiteDimensional
  have hleft : ∀ q : L → ℝ, g (M.routePrice q) = q := fun q => by
    have := LinearMap.congr_fun hg q
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, f, LinearMap.coe_mk, AddHom.coe_mk]
      using this
  have hlim : Tendsto (fun t => g (M.routePrice (p t))) atTop (𝓝 (g (M.routePrice pStar))) :=
    hg_cont.continuousAt.tendsto.comp hq
  simpa only [hleft] using hlim

private theorem myopic_derivWithin_eq_min {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {x q : ℝ} (hx : 0 ≤ x)
    (hle : derivWithin u (Ici 0) x ≤ q)
    (heq : 0 < x → derivWithin u (Ici 0) x = q) :
    derivWithin u (Ici 0) x = min q (derivWithin u (Ici 0) 0) := by
  apply le_antisymm
  · exact le_min hle (hu.derivWithin_antitoneOn le_rfl hx hx)
  · rcases eq_or_lt_of_le hx with rfl | hxpos
    · exact min_le_right _ _
    · rw [heq hxpos]; exact min_le_left _ _

/-- Monotonicity of an admissible utility's marginal: `(U'(x) - U'(y)) (x - y) ≤ 0` on `[0, ∞)`. -/
private theorem derivWithin_sub_mul_sub_nonpos {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (derivWithin u (Ici 0) x - derivWithin u (Ici 0) y) * (x - y) ≤ 0 := by
  rcases le_total x y with h | h
  · exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hu.derivWithin_antitoneOn hx hy h)) (sub_nonpos.mpr h)
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hu.derivWithin_antitoneOn hy hx h)) (sub_nonneg.mpr h)

theorem myopic_rate_term_le {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {x xStar q qStar : ℝ} (hx : 0 ≤ x) (hxStar : 0 ≤ xStar)
    (hle : derivWithin u (Ici 0) x ≤ q) (heq : 0 < x → derivWithin u (Ici 0) x = q)
    (hleStar : derivWithin u (Ici 0) xStar ≤ qStar)
    (heqStar : 0 < xStar → derivWithin u (Ici 0) xStar = qStar) :
    (q - qStar) * (x - xStar) ≤
        (derivWithin u (Ici 0) x - derivWithin u (Ici 0) xStar) * (x - xStar) ∧
      (derivWithin u (Ici 0) x - derivWithin u (Ici 0) xStar) * (x - xStar) ≤ 0 := by
  have hcs1 : (q - derivWithin u (Ici 0) x) * x = 0 := by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · ring
    · rw [heq hxpos, sub_self, zero_mul]
  have hcs2 : (qStar - derivWithin u (Ici 0) xStar) * xStar = 0 := by
    rcases eq_or_lt_of_le hxStar with rfl | hxpos
    · ring
    · rw [heqStar hxpos, sub_self, zero_mul]
  have hnn1 : 0 ≤ (q - derivWithin u (Ici 0) x) * xStar :=
    mul_nonneg (sub_nonneg.mpr hle) hxStar
  have hnn2 : 0 ≤ (qStar - derivWithin u (Ici 0) xStar) * x :=
    mul_nonneg (sub_nonneg.mpr hleStar) hx
  exact ⟨by linarith, derivWithin_sub_mul_sub_nonpos hu hx hxStar⟩

/-- Shared global convergence engine for myopic price-taking rate control (`U'_r(x_r(t)) ≤ q_r(t)`
with equality whenever `0 < x_r(t)`) under any Carathéodory projected price trajectory satisfying
the pointwise Lyapunov drift bound (used for both wireline Eqs. (22.13)+(22.15) and wireless
relaxed Max-Weight Eqs. (22.15)+(22.21)). -/
private theorem tendsto_of_myopic_drift [Fintype R] [Fintype L] [DecidableEq L]
    {x : ℝ → R → ℝ} {svc : ℝ → L → ℝ} {p : ℝ → L → ℝ} {xStar : R → ℝ} {pStar : L → ℝ}
    (hcap : ∀ l, 0 ≤ M.capacity l)
    (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (M.utility r))
    (hxStar0 : ∀ r, 0 ≤ xStar r)
    (hxStar_le : ∀ r, derivWithin (M.utility r) (Ici 0) (xStar r) ≤ M.routePrice pStar r)
    (hxStar_eq : ∀ r, 0 < xStar r →
      derivWithin (M.utility r) (Ici 0) (xStar r) = M.routePrice pStar r)
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (M.linkLoad (x s) l - svc s l) (p s l)) volume 0 t ∧
        p t l = p 0 l +
          ∫ s in (0 : ℝ)..t, projDrift (M.linkLoad (x s) l - svc s l) (p s l))
    (hsvc : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ svc t l ∧ svc t l ≤ M.capacity l)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    (hctrl_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (M.utility r) (Ici 0) (x t r) ≤ M.routePrice (p t) r)
    (hctrl_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x t r → derivWithin (M.utility r) (Ici 0) (x t r) = M.routePrice (p t) r)
    (hdrift : ∀ t ∈ Ici (0 : ℝ),
      ∑ l, (p t l - pStar l) * projDrift (M.linkLoad (x t) l - svc t l) (p t l) ≤
        ∑ r, (M.routePrice (p t) r - M.routePrice pStar r) * (x t r - xStar r)) :
    Tendsto x atTop (𝓝 xStar) ∧
      (∀ r, 0 < xStar r →
        Tendsto (fun t => M.routePrice (p t) r) atTop (𝓝 (M.routePrice pStar r))) ∧
      ((∀ r, 0 < xStar r) → Function.Injective M.routePrice → Tendsto p atTop (𝓝 pStar)) := by
  have hanti : ∀ r, StrictAntiOn (derivWithin (M.utility r) (Ici 0)) (Ici 0) :=
    fun r => (hstrict r).strictAntiOn_derivWithin (hU r).differentiableOn
  -- Step 1: automatic uniform upper bound `X r` on `x t r` via the route-price barrier.
  let X : R → ℝ := fun r => max (x 0 r) ((∑ l ∈ M.route r, M.capacity l) + 1)
  have hX_nonneg : ∀ r, 0 ≤ X r := fun r =>
    le_trans (hx0 0 le_rfl r) (le_max_left _ _)
  have hx_le_X : ∀ t ∈ Ici (0 : ℝ), ∀ r, x t r ≤ X r := by
    intro t ht r
    have hq0 : derivWithin (M.utility r) (Ici 0) (X r) ≤ M.routePrice (p 0) r :=
      ((hU r).derivWithin_antitoneOn (hx0 0 le_rfl r) (hX_nonneg r) (le_max_left _ _)).trans
        (hctrl_le 0 le_rfl r)
    have hq_ge : derivWithin (M.utility r) (Ici 0) (X r) ≤ M.routePrice (p t) r := by
      refine M.routePrice_ge_of_barrier hp (fun s hs l => (hsvc s hs l).2) hx0 hq0 ?_ t ht
      intro s hs hlt l hl
      have hderiv_lt : derivWithin (M.utility r) (Ici 0) (x s r) <
          derivWithin (M.utility r) (Ici 0) (X r) :=
        (hctrl_le s hs r).trans_lt hlt
      have hX_lt : X r < x s r := ((hanti r).lt_iff_gt (hx0 s hs r) (hX_nonneg r)).mp hderiv_lt
      have hcap_le : M.capacity l ≤ ∑ l' ∈ M.route r, M.capacity l' :=
        Finset.single_le_sum (fun l' _ => hcap l') hl
      exact ((hcap_le.trans_lt (lt_add_one _)).trans_le (le_max_right _ _)).trans hX_lt
    by_contra hgt
    push Not at hgt
    linarith [hctrl_eq t ht r ((hX_nonneg r).trans_lt hgt), hanti r (hX_nonneg r) (hx0 t ht r) hgt]
  -- Step 2: uniformly continuous route prices `q_r`, marginal utilities
  -- `U'_r(x_r) = min q_r (U'_r 0)`, and hence rates `x_r` (inverting `U'_r` on `[0, X r]`).
  have hq_uc := M.uniformContinuousOn_routePrice_of_bounded hp
    (fun t ht r => ⟨hx0 t ht r, hx_le_X t ht r⟩) hsvc
  have hx_uc : UniformContinuousOn x (Ici 0) := uniformContinuousOn_pi fun r => by
    have hg_uc : UniformContinuousOn (fun t => derivWithin (M.utility r) (Ici 0) (x t r))
        (Ici 0) :=
      ((LipschitzWith.id.min_const _).uniformContinuous.comp_uniformContinuousOn
        (hq_uc r)).congr fun t ht =>
          (myopic_derivWithin_eq_min (hU r) (hx0 t ht r) (hctrl_le t ht r) (hctrl_eq t ht r)).symm
    rw [Metric.uniformContinuousOn_iff] at hg_uc ⊢
    intro ε hε
    obtain ⟨η, hη, hmod⟩ := uniform_modulus_of_strictAntiOn (hanti r) (hX_nonneg r) hε
    obtain ⟨δ, hδ, hδg⟩ := hg_uc η hη
    exact ⟨δ, hδ, fun s hs t ht hst => hmod (x s r) ⟨hx0 s hs r, hx_le_X s hs r⟩
      (x t r) ⟨hx0 t ht r, hx_le_X t ht r⟩ (hδg s hs t ht hst)⟩
  -- Step 3: apply integral Barbalat to `φ = Φ ∘ x`, where
  -- `Φ(y) = ∑_r (U'_r(y_r) - U'_r(x*_r)) (x*_r - y_r) ≥ 0` vanishes on `y ≥ 0` only at `x*`.
  let Φ : (R → ℝ) → ℝ := fun y =>
    ∑ r, (derivWithin (M.utility r) (Ici 0) (y r) -
      derivWithin (M.utility r) (Ici 0) (xStar r)) * (xStar r - y r)
  have hterm_nn : ∀ r, ∀ y, 0 ≤ y →
      0 ≤ (derivWithin (M.utility r) (Ici 0) y -
        derivWithin (M.utility r) (Ici 0) (xStar r)) * (xStar r - y) := fun r y hy => by
    linarith [derivWithin_sub_mul_sub_nonpos (hU r) hy (hxStar0 r)]
  have hK : IsCompact (Icc 0 X) := isCompact_Icc
  have hxK : MapsTo x (Ici 0) (Icc 0 X) := fun t ht =>
    ⟨fun r => hx0 t ht r, fun r => hx_le_X t ht r⟩
  have hΦ_cont : ContinuousOn Φ (Icc 0 X) := continuousOn_finsetSum _ fun r _ =>
    (((hU r).continuousOn_derivWithin.comp (continuous_apply r).continuousOn
      fun _ (hy : _ ∈ Icc 0 X) => hy.1 r).sub continuousOn_const).mul (by fun_prop)
  have hΦ_zero : ∀ y ∈ Icc 0 X, Φ y = 0 → y = xStar := by
    intro y hy hΦy
    funext r
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hterm_nn r (y r) (hy.1 r)).mp hΦy r
      (Finset.mem_univ r)
    rcases mul_eq_zero.mp hr with h | h
    · exact (hanti r).injOn (hy.1 r) (hxStar0 r) (sub_eq_zero.mp h)
    · exact (sub_eq_zero.mp h).symm
  have hφ_lim : Tendsto (fun t => Φ (x t)) atTop (𝓝 0) := by
    refine tendsto_zero_of_lyapunov_pointwise_le_neg (pStar := pStar) hp
      (fun t ht => Finset.sum_nonneg fun r _ => hterm_nn r _ (hx0 t ht r)) (fun s hs0 => ?_)
      ((hK.uniformContinuousOn_of_continuous hΦ_cont).comp hx_uc hxK)
    refine (hdrift s hs0).trans ?_
    simp only [Φ, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have h := (myopic_rate_term_le (hU r) (hx0 s hs0 r) (hxStar0 r) (hctrl_le s hs0 r)
      (hctrl_eq s hs0 r) (hxStar_le r) (hxStar_eq r)).1
    linarith
  -- Step 4: deduce `x t → xStar`, `routePrice (p t) r → routePrice pStar r` for `0 < xStar r`,
  -- and `p t → pStar` when `0 < xStar` and `M.routePrice` is injective.
  have hx_lim : Tendsto x atTop (𝓝 xStar) :=
    tendsto_of_tendsto_comp_zero hK hΦ_cont hΦ_zero
      (eventually_atTop.mpr ⟨0, fun t ht => hxK ht⟩) hφ_lim
  have hq_lim : ∀ r, 0 < xStar r →
      Tendsto (fun t => M.routePrice (p t) r) atTop (𝓝 (M.routePrice pStar r)) := by
    intro r hxStar_pos
    have hxr : Tendsto (fun t => x t r) atTop (𝓝[Ici 0] (xStar r)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_pi_nhds.mp hx_lim r, eventually_atTop.mpr ⟨0, fun t ht => hx0 t ht r⟩⟩
    have hcomp := ((hU r).continuousOn_derivWithin _ (hxStar0 r)).tendsto.comp hxr
    rw [hxStar_eq r hxStar_pos] at hcomp
    have hxpos_ev : ∀ᶠ t in atTop, 0 < x t r :=
      (tendsto_pi_nhds.mp hx_lim r).eventually (Ioi_mem_nhds hxStar_pos)
    refine hcomp.congr' ?_
    filter_upwards [eventually_atTop.mpr ⟨0, fun _ ht => ht⟩, hxpos_ev] with t ht hxpos
    exact hctrl_eq t ht r hxpos
  exact ⟨hx_lim, hq_lim, fun hxpos hinj =>
    M.tendsto_price_of_tendsto_routePrice hinj (tendsto_pi_nhds.mpr fun r => hq_lim r (hxpos r))⟩

/-- A dual congestion-control price trajectory `p : ℝ → L → ℝ` driven by source rates
`x : ℝ → R → ℝ` on `[0, ∞)`: prices stay nonnegative and satisfy the Carathéodory integral form of
the projected excess-demand ODE `ṗ_l(t) = (y_l(t) - c_l)^+_{p_l(t)}`
([OzdaglarSrikant2007], §22.1, Eq. (22.13), p. 575). Using the integral (absolutely continuous)
formulation accommodates corners where a positive link price hits the projection boundary `p_l = 0`
under negative excess demand. -/
@[expose] def IsDualPriceTrajectory [Fintype R] [DecidableEq L]
    (x : ℝ → R → ℝ) (p : ℝ → L → ℝ) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p t l) ∧
  ∀ l, ∀ t ∈ Ici (0 : ℝ),
    IntervalIntegrable
      (fun s => projDrift (M.linkLoad (x s) l - M.capacity l) (p s l)) volume 0 t ∧
    p t l = p 0 l +
      ∫ s in (0 : ℝ)..t, projDrift (M.linkLoad (x s) l - M.capacity l) (p s l)

private theorem dual_lyapunov_integrand_le [Fintype R] [Fintype L] [DecidableEq L]
    {x xStar : R → ℝ} {p pStar : L → ℝ}
    (hxStar : M.IsFeasible xStar) (hp : ∀ l, 0 ≤ p l) (hpStar : ∀ l, 0 ≤ pStar l)
    (hcs : ∀ l, pStar l * (M.linkLoad xStar l - M.capacity l) = 0) :
    ∑ l, (p l - pStar l) * projDrift (M.linkLoad x l - M.capacity l) (p l) ≤
      ∑ r, (M.routePrice p r - M.routePrice pStar r) * (x r - xStar r) := by
  calc ∑ l, (p l - pStar l) * projDrift (M.linkLoad x l - M.capacity l) (p l)
      ≤ ∑ l, (p l - pStar l) * (M.linkLoad x l - M.capacity l) :=
        Finset.sum_le_sum fun l _ => mul_projDrift_le (hp l) (hpStar l)
    _ ≤ ∑ l, (p l - pStar l) * (M.linkLoad x l - M.linkLoad xStar l) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have h1 : p l * (M.linkLoad xStar l - M.capacity l) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hp l) (sub_nonpos.mpr (hxStar.2 l))
        have h2 := hcs l
        linarith
    _ = ∑ r, (M.routePrice p r - M.routePrice pStar r) * (x r - xStar r) := by
        simpa only [M.routePrice_sub, M.linkLoad_sub] using
          (M.sum_routePrice_mul_eq_sum_price_mul_linkLoad
            (fun l => p l - pStar l) (fun r => x r - xStar r)).symm

private theorem lyapunov_sub_le_integral_of_pointwise [Fintype R] [Fintype L]
    {x : ℝ → R → ℝ} {p d : ℝ → L → ℝ} {xStar : R → ℝ} {pStar : L → ℝ}
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hab : a ≤ b)
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => d s l) volume 0 t ∧
        p t l = p 0 l + ∫ s in (0 : ℝ)..t, d s l)
    (hx_int : ∀ r, IntervalIntegrable (fun s => x s r) volume a b)
    (hpoint : ∀ s ∈ Icc a b,
      ∑ l, (p s l - pStar l) * d s l ≤
        ∑ r, (M.routePrice (p s) r - M.routePrice pStar r) * (x s r - xStar r)) :
    lyapunov pStar (p b) - lyapunov pStar (p a) ≤
      ∫ s in a..b, ∑ r, (M.routePrice (p s) r - M.routePrice pStar r) * (x s r - xStar r) := by
  have hb : b ∈ Ici (0 : ℝ) := ha.trans hab
  obtain ⟨hint, heq⟩ := lyapunov_sub_eq_integral (pStar := pStar) hp ha hb
  rw [heq]
  have hrhs_int : IntervalIntegrable
      (fun s => ∑ r, (M.routePrice (p s) r - M.routePrice pStar r) * (x s r - xStar r))
      volume a b := by
    have hfun : (fun s => ∑ r, (M.routePrice (p s) r - M.routePrice pStar r) * (x s r - xStar r)) =
        ∑ r : R, fun s => (M.routePrice (p s) r - M.routePrice pStar r) * (x s r - xStar r) := by
      ext s; simp only [Finset.sum_apply]
    rw [hfun]
    refine IntervalIntegrable.sum Finset.univ fun r _ => ?_
    have hq_cont : ContinuousOn (fun s => M.routePrice (p s) r - M.routePrice pStar r) (uIcc a b) :=
      (continuousOn_finsetSum _ fun l _ => continuousOn_of_integral_traj (hp l) ha hb).sub
        continuousOn_const
    exact ((hx_int r).sub (intervalIntegrable_const (c := xStar r))).continuousOn_mul hq_cont
  exact intervalIntegral.integral_mono_on hab hint hrhs_int hpoint

/-- **Dual congestion-control integral Lyapunov drift inequality** ([OzdaglarSrikant2007], §22.1,
pp. 575–576, steps (a)–(b)): along any Carathéodory dual price trajectory `p` with locally
integrable rates `x`, for all `0 ≤ a ≤ b`,
`lyapunov pStar (p b) - lyapunov pStar (p a)` is bounded above by
`∫ s in a..b, ∑ r, (q_r(s) - q*_r) (x_r(s) - x*_r)`. -/
theorem IsDualPriceTrajectory.lyapunov_sub_le_integral [Fintype R] [Fintype L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x : ℝ → R → ℝ} {p : ℝ → L → ℝ}
    (htraj : M.IsDualPriceTrajectory x p) {xStar : R → ℝ} {pStar : L → ℝ}
    (hxStar : M.IsFeasible xStar) (hpStar : ∀ l, 0 ≤ pStar l)
    (hcs : ∀ l, pStar l * (M.linkLoad xStar l - M.capacity l) = 0)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hab : a ≤ b)
    (hx_int : ∀ r, IntervalIntegrable (fun s => x s r) volume a b) :
    lyapunov pStar (p b) - lyapunov pStar (p a) ≤
      ∫ s in a..b, ∑ r, (M.routePrice (p s) r - M.routePrice pStar r) * (x s r - xStar r) :=
  M.lyapunov_sub_le_integral_of_pointwise ha hab htraj.2 hx_int fun s hs =>
    M.dual_lyapunov_integrand_le hxStar (htraj.1 s (ha.trans hs.1)) hpStar hcs

private theorem IsWeightedPropFairKKT.routePrice_pos [Fintype R] [DecidableEq L]
    {M : NetworkUtilityModel R L} {w xStar : R → ℝ} {pStar : L → ℝ} (hw : ∀ r, 0 < w r)
    (hkkt : M.IsWeightedPropFairKKT w xStar pStar) (r : R) : 0 < M.routePrice pStar r := by
  rw [← hkkt.rate_eq r]; exact div_pos (hw r) (hkkt.rate_pos r)

private theorem IsWeightedPropFairKKT.rate_eq_div [Fintype R] [DecidableEq L]
    {M : NetworkUtilityModel R L} {w xStar : R → ℝ} {pStar : L → ℝ} (hw : ∀ r, 0 < w r)
    (hkkt : M.IsWeightedPropFairKKT w xStar pStar) (r : R) :
    xStar r = w r / M.routePrice pStar r := by
  rw [← hkkt.rate_eq r, div_div_cancel₀ (hw r).ne']

/-- Per-route Lyapunov drift term under fixed bids `x_r = w_r / q_r`:
`(q_r - q*_r) (w_r / q_r - x*_r) = -(w_r / (q_r q*_r)) (q_r - q*_r)^2`. -/
private theorem IsWeightedPropFairKKT.fixedBid_drift_eq [Fintype R] [DecidableEq L]
    {M : NetworkUtilityModel R L} {w xStar : R → ℝ} {pStar : L → ℝ} (hw : ∀ r, 0 < w r)
    (hkkt : M.IsWeightedPropFairKKT w xStar pStar) {q : ℝ} (hq : 0 < q) (r : R) :
    (q - M.routePrice pStar r) * (w r / q - xStar r) =
      -(w r / (q * M.routePrice pStar r) * (q - M.routePrice pStar r) ^ 2) := by
  rw [hkkt.rate_eq_div hw r]
  field_simp [hq.ne', (hkkt.routePrice_pos hw r).ne']
  ring

/-- **Lyapunov stability for fixed-bid dual congestion control** ([OzdaglarSrikant2007], §22.1,
Eqs. (22.13)–(22.14), pp. 575–576): under `x_r(t) = w_r / q_r(t)`, `lyapunov pStar ∘ p` is
nonincreasing on `[0, ∞)`. -/
theorem IsDualPriceTrajectory.antitoneOn_lyapunov_of_fixedBids [Fintype R] [Fintype L]
    [DecidableEq L] {M : NetworkUtilityModel R L} {w : R → ℝ} {x : ℝ → R → ℝ} {p : ℝ → L → ℝ}
    {xStar : R → ℝ} {pStar : L → ℝ}
    (hw : ∀ r, 0 < w r) (hkkt : M.IsWeightedPropFairKKT w xStar pStar)
    (htraj : M.IsDualPriceTrajectory x p)
    (hqpos : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < M.routePrice (p t) r)
    (hctrl : ∀ t ∈ Ici (0 : ℝ), ∀ r, x t r = w r / M.routePrice (p t) r) :
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) := by
  refine antitoneOn_lyapunov_of_pointwise_nonpos htraj.2 fun t ht => ?_
  refine (M.dual_lyapunov_integrand_le hkkt.feasible (htraj.1 t ht) hkkt.price_nonneg
    hkkt.comp_slack).trans (Finset.sum_nonpos fun r _ => ?_)
  rw [hctrl t ht r, hkkt.fixedBid_drift_eq hw (hqpos t ht r)]
  exact neg_nonpos.mpr (mul_nonneg (div_nonneg (hw r).le
    (mul_nonneg (hqpos t ht r).le (hkkt.routePrice_pos hw r).le)) (sq_nonneg _))

/-- **Global asymptotic convergence of fixed-bid dual congestion control** ([OzdaglarSrikant2007],
§22.1, Eqs. (22.13)–(22.14), pp. 575–576): along any Carathéodory trajectory of
`ṗ_l = (y_l - c_l)^+_{p_l}` with `x_r = w_r / q_r`, route prices converge to `q*`, rates converge
to the unique weighted proportionally fair allocation `x*`, and under full row rank
(`Function.Injective M.routePrice`) link prices converge to `p*`. -/
theorem IsDualPriceTrajectory.tendsto_of_fixedBids [Fintype R] [Finite L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {w : R → ℝ} {x : ℝ → R → ℝ} {p : ℝ → L → ℝ}
    {xStar : R → ℝ} {pStar : L → ℝ}
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 < M.capacity l)
    (hw : ∀ r, 0 < w r) (hkkt : M.IsWeightedPropFairKKT w xStar pStar)
    (htraj : M.IsDualPriceTrajectory x p)
    (hqpos : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < M.routePrice (p t) r)
    (hctrl : ∀ t ∈ Ici (0 : ℝ), ∀ r, x t r = w r / M.routePrice (p t) r) :
    Tendsto (fun t => M.routePrice (p t)) atTop (𝓝 (M.routePrice pStar)) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (Function.Injective M.routePrice → Tendsto p atTop (𝓝 pStar)) := by
  let : Fintype L := Fintype.ofFinite L
  have hqStar_pos := hkkt.routePrice_pos hw
  have hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r := fun t ht r => by
    rw [hctrl t ht r]; exact div_nonneg (hw r).le (hqpos t ht r).le
  -- Step 1: automatic positive lower bound on `q_r(t)` and hence upper bound on `x_r(t)`.
  let qMin : R → ℝ := fun r =>
    min (M.routePrice (p 0) r) (Finset.inf' (M.route r) (hroute r) fun l => w r / M.capacity l)
  have hqMin_pos : ∀ r, 0 < qMin r := fun r =>
    lt_min (hqpos 0 le_rfl r)
      ((Finset.lt_inf'_iff (hroute r)).mpr fun l _ => div_pos (hw r) (hcap l))
  have hq_ge : ∀ t ∈ Ici (0 : ℝ), ∀ r, qMin r ≤ M.routePrice (p t) r := by
    intro t ht r
    refine M.routePrice_ge_of_barrier htraj.2
      (fun _ _ _ => le_rfl) hx0 (min_le_left _ _) ?_ t ht
    intro s hs hlt l hl
    have hlt_l : M.routePrice (p s) r < w r / M.capacity l :=
      hlt.trans_le ((min_le_right _ _).trans
        (Finset.inf'_le (f := fun l' => w r / M.capacity l') hl))
    rw [hctrl s hs r]
    exact (lt_div_iff₀ (hqpos s hs r)).mpr ((lt_div_iff₀ (hcap l)).mp hlt_l |> fun h => by linarith)
  have hx_le : ∀ t ∈ Ici (0 : ℝ), ∀ r, x t r ≤ w r / qMin r := fun t ht r => by
    rw [hctrl t ht r]
    exact div_le_div_of_nonneg_left (hw r).le (hqMin_pos r) (hq_ge t ht r)
  -- Step 2: uniform upper bound on `p t l` and `q_r(t)` from Lyapunov stability.
  have hanti := htraj.antitoneOn_lyapunov_of_fixedBids hw hkkt hqpos hctrl
  have hp_le : ∀ t ∈ Ici (0 : ℝ), ∀ l, p t l ≤ pStar l + Real.sqrt (2 * lyapunov pStar (p 0)) := by
    intro t ht l
    have hVle : lyapunov pStar (p t) ≤ lyapunov pStar (p 0) := hanti (mem_Ici.mpr le_rfl) ht ht
    have hsq : (p t l - pStar l) ^ 2 ≤ 2 * lyapunov pStar (p 0) := by
      have h1 : (p t l - pStar l) ^ 2 ≤ ∑ l', (p t l' - pStar l') ^ 2 :=
        Finset.single_le_sum (f := fun l' => (p t l' - pStar l') ^ 2)
          (fun l' _ => sq_nonneg _) (Finset.mem_univ l)
      unfold lyapunov at hVle ⊢
      linarith
    have habs : |p t l - pStar l| ≤ Real.sqrt (2 * lyapunov pStar (p 0)) :=
      (Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt hsq
    linarith [(abs_le.mp habs).2]
  let Qmax : R → ℝ := fun r =>
    ∑ l ∈ M.route r, (pStar l + Real.sqrt (2 * lyapunov pStar (p 0)))
  have hq_le : ∀ t ∈ Ici (0 : ℝ), ∀ r, M.routePrice (p t) r ≤ Qmax r := fun t ht r =>
    Finset.sum_le_sum fun l _ => hp_le t ht l
  have hQmax_pos : ∀ r, 0 < Qmax r := fun r => lt_of_lt_of_le (hqpos 0 le_rfl r) (hq_le 0 le_rfl r)
  -- Step 3: uniformly continuous route prices `q` and integral Barbalat on `φ = Ψ ∘ q`, where
  -- `Ψ(z) = ∑_r c_r (z_r - q*_r)^2` vanishes only at `q*`.
  have hq_uc : UniformContinuousOn (fun t => M.routePrice (p t)) (Ici 0) :=
    uniformContinuousOn_pi (M.uniformContinuousOn_routePrice_of_bounded htraj.2
      (fun t ht r => ⟨hx0 t ht r, hx_le t ht r⟩) (fun _ _ l => ⟨(hcap l).le, le_rfl⟩))
  let c : R → ℝ := fun r => w r / (Qmax r * M.routePrice pStar r)
  have hc_pos : ∀ r, 0 < c r := fun r => div_pos (hw r) (mul_pos (hQmax_pos r) (hqStar_pos r))
  let Ψ : (R → ℝ) → ℝ := fun z => ∑ r, c r * (z r - M.routePrice pStar r) ^ 2
  have hΨ_cont : Continuous Ψ := by fun_prop
  have hK : IsCompact (Icc 0 Qmax) := isCompact_Icc
  have hqK : MapsTo (fun t => M.routePrice (p t)) (Ici 0) (Icc 0 Qmax) := fun t ht =>
    ⟨fun r => (hqpos t ht r).le, fun r => hq_le t ht r⟩
  have hΨ_zero : ∀ z ∈ Icc 0 Qmax, Ψ z = 0 → z = M.routePrice pStar := by
    intro z _ hz
    funext r
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      mul_nonneg (hc_pos r).le (sq_nonneg _)).mp hz r (Finset.mem_univ r)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp hr).resolve_left (hc_pos r).ne'))
  have hφ_lim : Tendsto (fun t => Ψ (M.routePrice (p t))) atTop (𝓝 0) := by
    refine tendsto_zero_of_lyapunov_pointwise_le_neg (pStar := pStar) htraj.2
      (fun t _ => Finset.sum_nonneg fun r _ => mul_nonneg (hc_pos r).le (sq_nonneg _))
      (fun s hs0 => ?_) ((hK.uniformContinuousOn_of_continuous hΨ_cont.continuousOn).comp hq_uc hqK)
    refine (M.dual_lyapunov_integrand_le hkkt.feasible (htraj.1 s hs0) hkkt.price_nonneg
      hkkt.comp_slack).trans ?_
    simp only [Ψ, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [hctrl s hs0 r, hkkt.fixedBid_drift_eq hw (hqpos s hs0 r)]
    have hcoef : c r ≤ w r / (M.routePrice (p s) r * M.routePrice pStar r) :=
      div_le_div_of_nonneg_left (hw r).le (mul_pos (hqpos s hs0 r) (hqStar_pos r))
        (mul_le_mul_of_nonneg_right (hq_le s hs0 r) (hqStar_pos r).le)
    nlinarith [sq_nonneg (M.routePrice (p s) r - M.routePrice pStar r)]
  have hq_lim : Tendsto (fun t => M.routePrice (p t)) atTop (𝓝 (M.routePrice pStar)) :=
    tendsto_of_tendsto_comp_zero hK hΨ_cont.continuousOn hΨ_zero
      (eventually_atTop.mpr ⟨0, fun t ht => hqK ht⟩) hφ_lim
  have hx_lim : Tendsto x atTop (𝓝 xStar) := tendsto_pi_nhds.mpr fun r => by
    rw [hkkt.rate_eq_div hw r]
    exact (tendsto_const_nhds.div (tendsto_pi_nhds.mp hq_lim r) (hqStar_pos r).ne').congr'
      (eventually_atTop.mpr ⟨0, fun t ht => (hctrl t ht r).symm⟩)
  exact ⟨hq_lim, hx_lim, fun hinj => M.tendsto_price_of_tendsto_routePrice hinj hq_lim⟩

/-- **Lyapunov stability for myopic dual congestion control** ([OzdaglarSrikant2007], §22.1,
Eqs. (22.13), (22.15), pp. 575–576): under myopic price-taking complementary slackness
(`U'_r(x_r(t)) ≤ q_r(t)` with equality whenever `0 < x_r(t)`) for admissible utilities,
`lyapunov pStar ∘ p` is nonincreasing on `[0, ∞)` along any Carathéodory dual trajectory. -/
theorem IsDualPriceTrajectory.antitoneOn_lyapunov_of_myopic [Fintype R] [Fintype L]
    [DecidableEq L] {M : NetworkUtilityModel R L} {x : ℝ → R → ℝ} {p : ℝ → L → ℝ}
    {xStar : R → ℝ} {pStar : L → ℝ}
    (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    (hkkt : M.IsKKT xStar pStar)
    (htraj : M.IsDualPriceTrajectory x p)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    (hctrl_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (M.utility r) (Ici 0) (x t r) ≤ M.routePrice (p t) r)
    (hctrl_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x t r → derivWithin (M.utility r) (Ici 0) (x t r) = M.routePrice (p t) r) :
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) :=
  antitoneOn_lyapunov_of_pointwise_nonpos htraj.2 fun t ht =>
    (M.dual_lyapunov_integrand_le hkkt.feasible (htraj.1 t ht) hkkt.price_nonneg
      hkkt.comp_slack).trans <|
      Finset.sum_nonpos fun r _ =>
        let h := myopic_rate_term_le (hU r) (hx0 t ht r) (hkkt.feasible.1 r)
          (hctrl_le t ht r) (hctrl_eq t ht r) (hkkt.deriv_le r) (hkkt.deriv_eq_of_pos r)
        h.1.trans h.2

/-- **Global asymptotic convergence of myopic dual congestion control** ([OzdaglarSrikant2007],
§22.1, Eqs. (22.13), (22.15), pp. 575–576): for strictly concave admissible utilities, any
Carathéodory trajectory of `ṗ_l = (y_l - c_l)^+_{p_l}` under myopic price-taking rate control
(`U'_r(x_r) ≤ q_r` with equality at `0 < x_r`) satisfies global rate convergence `x(t) → x*`,
route-price convergence `q_r(t) → q*_r` for every route with `0 < x*_r`, and under `0 < x*` and
full row rank (`Function.Injective M.routePrice`) link-price convergence `p(t) → p*`. -/
theorem IsDualPriceTrajectory.tendsto_of_myopic [Fintype R] [Finite L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x : ℝ → R → ℝ} {p : ℝ → L → ℝ}
    {xStar : R → ℝ} {pStar : L → ℝ}
    (hcap : ∀ l, 0 ≤ M.capacity l)
    (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (M.utility r))
    (hkkt : M.IsKKT xStar pStar)
    (htraj : M.IsDualPriceTrajectory x p)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    (hctrl_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (M.utility r) (Ici 0) (x t r) ≤ M.routePrice (p t) r)
    (hctrl_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x t r → derivWithin (M.utility r) (Ici 0) (x t r) = M.routePrice (p t) r) :
    Tendsto x atTop (𝓝 xStar) ∧
      (∀ r, 0 < xStar r →
        Tendsto (fun t => M.routePrice (p t) r) atTop (𝓝 (M.routePrice pStar r))) ∧
      ((∀ r, 0 < xStar r) → Function.Injective M.routePrice → Tendsto p atTop (𝓝 pStar)) := by
  let : Fintype L := Fintype.ofFinite L
  exact M.tendsto_of_myopic_drift hcap hU hstrict hkkt.feasible.1 hkkt.deriv_le
    hkkt.deriv_eq_of_pos htraj.2 (fun _ _ l => ⟨hcap l, le_rfl⟩) hx0 hctrl_le hctrl_eq
    fun t ht => M.dual_lyapunov_integrand_le hkkt.feasible (htraj.1 t ht) hkkt.price_nonneg
      hkkt.comp_slack

end NetworkUtilityModel

/-! ### Part 4: Wireless NUM and Max-Weight Scheduling (Eqs. (22.16)–(22.21)) -/

/-- A valid schedule time-sharing distribution on a finite schedule set `S`: `f ≥ 0` and
`∑_s f_s ≤ 1` ([OzdaglarSrikant2007], Eqs. (22.17)–(22.18), p. 577). -/
@[expose] def IsScheduleDist {S : Type*} [Fintype S] (f : S → ℝ) : Prop :=
  (∀ s, 0 ≤ f s) ∧ ∑ s, f s ≤ 1

/-- A wireless network utility maximization model with routes `R`, links `L`, and interference-free
schedules `S` ([OzdaglarSrikant2007], §22.1, pp. 577–578). Schedule `s : S` simultaneously activates
the links in `schedule s`, serving `capacity l` packets per unit time on each `l ∈ schedule s`. -/
structure WirelessNetworkModel (R L S : Type*) extends NetworkUtilityModel R L where
  /-- Subset of links `M_s` activated simultaneously under schedule `s`. -/
  schedule : S → Finset L

namespace WirelessNetworkModel

variable {R L S : Type*} (W : WirelessNetworkModel R L S)

/-- Effective service rate `∑_{s : l ∈ M_s} f_s c_l` of link `l` under schedule time-sharing
fractions `f : S → ℝ` ([OzdaglarSrikant2007], Eq. (22.16), p. 577). -/
@[expose] def scheduledCapacity [Fintype S] [DecidableEq L] (f : S → ℝ) (l : L) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => l ∈ W.schedule s), f s * W.capacity l

/-- Weighted price `∑_{l ∈ M_s} p_l c_l` of schedule `s` under link prices `p`
([OzdaglarSrikant2007], §22.1, p. 578). -/
@[expose] def scheduleWeight (p : L → ℝ) (s : S) : ℝ :=
  ∑ l ∈ W.schedule s, p l * W.capacity l

/-- Primal feasibility of `(x, f)` for wireless network utility maximization
([OzdaglarSrikant2007], Eqs. (22.16)–(22.18), p. 577). -/
@[expose] def IsWirelessFeasible [Fintype R] [Fintype S] [DecidableEq L]
    (x : R → ℝ) (f : S → ℝ) : Prop :=
  (∀ r, 0 ≤ x r) ∧ IsScheduleDist f ∧ ∀ l, W.linkLoad x l ≤ W.scheduledCapacity f l

/-- Joint rate-and-schedule social optimality for wireless NUM
([OzdaglarSrikant2007], §22.1, pp. 577–578). -/
@[expose] def IsWirelessOptimum [Fintype R] [Fintype S] [DecidableEq L]
    (x : R → ℝ) (f : S → ℝ) : Prop :=
  W.IsWirelessFeasible x f ∧ ∀ x' f', W.IsWirelessFeasible x' f' → W.welfare x' ≤ W.welfare x

/-- Wireless KKT optimality conditions for joint rate control and scheduling
([OzdaglarSrikant2007], §22.1, Eqs. (22.16)–(22.20), pp. 577–578). -/
structure IsWirelessKKT [Fintype R] [Fintype L] [Fintype S] [DecidableEq L]
    (x : R → ℝ) (f : S → ℝ) (p : L → ℝ) : Prop where
  /-- Primal feasibility (Eqs. (22.16)–(22.18)). -/
  feasible : W.IsWirelessFeasible x f
  /-- Dual nonnegativity of link congestion prices. -/
  price_nonneg : ∀ l, 0 ≤ p l
  /-- Complementary slackness between link prices and scheduled capacity slack. -/
  comp_slack : ∀ l, p l * (W.linkLoad x l - W.scheduledCapacity f l) = 0
  /-- Rate-control stationarity: `U'_r(x_r) ≤ q_r`. -/
  deriv_le : ∀ r, derivWithin (W.utility r) (Ici 0) (x r) ≤ W.routePrice p r
  /-- Interior rate-control equality: `U'_r(x_r) = q_r` whenever `0 < x_r`. -/
  deriv_eq_of_pos : ∀ r, 0 < x r → derivWithin (W.utility r) (Ici 0) (x r) = W.routePrice p r
  /-- Scheduling dual optimality: `f` maximizes `∑_l p_l ∑_{s : l ∈ M_s} f_s c_l` over all
  schedule distributions (Eq. (22.20)). -/
  schedule_opt : ∀ f', IsScheduleDist f' →
    ∑ l, p l * W.scheduledCapacity f' l ≤ ∑ l, p l * W.scheduledCapacity f l

/-- Wireless dual-congestion-control and scheduling price trajectory on `[0, ∞)` in the
Carathéodory integral model with relaxed scheduling: prices stay nonnegative and satisfy
`p_l(t) = p_l(0) + ∫_0^t (y_l(s) - ∑_{s' : l ∈ M_{s'}} f_{s'}(s) c_l)^+_{p_l(s)} ds`
([OzdaglarSrikant2007], §22.1, Eq. (22.21), p. 578). Unlike p. 578, which selects a single
maximizing schedule at each instant and interprets fractional allocations as long-run time
fractions, this formulation takes a supplied fractional schedule allocation `f(t)`
(`IsScheduleDist`) at each instant. The integral (absolutely continuous) equation accommodates
corners at the projection boundary `p_l = 0` and at schedule switches or fractional time-sharing
(a Filippov sliding-mode interpretation), without identifying solutions with the Filippov
regularization of a single-schedule controller, establishing trajectory existence, or providing
the source's approximate distributed scheduler. -/
@[expose] def IsWirelessDualTrajectory [Fintype R] [Fintype S] [DecidableEq L]
    (x : ℝ → R → ℝ) (f : ℝ → S → ℝ) (p : ℝ → L → ℝ) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p t l) ∧
  ∀ l, ∀ t ∈ Ici (0 : ℝ),
    IntervalIntegrable
      (fun s => projDrift (W.linkLoad (x s) l - W.scheduledCapacity (f s) l) (p s l)) volume 0 t ∧
    p t l = p 0 l +
      ∫ s in (0 : ℝ)..t, projDrift (W.linkLoad (x s) l - W.scheduledCapacity (f s) l) (p s l)

/-- Sum-interchange identity for the wireless scheduling dual subproblem
([OzdaglarSrikant2007], §22.1, p. 578, first equality):
`∑_l p_l ∑_{s : l ∈ M_s} f_s c_l = ∑_s f_s ∑_{l ∈ M_s} p_l c_l`. -/
theorem sum_price_mul_scheduledCapacity_eq [Fintype L] [Fintype S] [DecidableEq L]
    (p : L → ℝ) (f : S → ℝ) :
    ∑ l, p l * W.scheduledCapacity f l = ∑ s, f s * W.scheduleWeight p s := by
  classical
  calc ∑ l, p l * W.scheduledCapacity f l
      = ∑ l, ∑ s ∈ Finset.univ.filter (fun s => l ∈ W.schedule s), p l * (f s * W.capacity l) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [scheduledCapacity, Finset.mul_sum]
    _ = ∑ l : L, ∑ s : S, if l ∈ W.schedule s then p l * (f s * W.capacity l) else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ s : S, ∑ l : L, if l ∈ W.schedule s then f s * (p l * W.capacity l) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
    _ = ∑ s : S, ∑ l ∈ W.schedule s, f s * (p l * W.capacity l) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext l
          simp
    _ = ∑ s, f s * W.scheduleWeight p s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [scheduleWeight, Finset.mul_sum]

theorem scheduledCapacity_nonneg [Fintype S] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ W.capacity l) {f : S → ℝ} (hf : IsScheduleDist f) (l : L) :
    0 ≤ W.scheduledCapacity f l :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hf.1 s) (hcap l)

theorem scheduledCapacity_le_capacity [Fintype S] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ W.capacity l) {f : S → ℝ} (hf : IsScheduleDist f) (l : L) :
    W.scheduledCapacity f l ≤ W.capacity l := by
  calc W.scheduledCapacity f l
      = (∑ s ∈ Finset.univ.filter (fun s => l ∈ W.schedule s), f s) * W.capacity l := by
          rw [scheduledCapacity, Finset.sum_mul]
    _ ≤ (∑ s : S, f s) * W.capacity l :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => hf.1 s)
            (hcap l)
    _ ≤ 1 * W.capacity l := mul_le_mul_of_nonneg_right hf.2 (hcap l)
    _ = W.capacity l := one_mul _

/-- **Max-Weight upper bound** ([OzdaglarSrikant2007], §22.1, p. 578, Eq. (22.20)): for
nonnegative link prices and capacities, every schedule distribution `f` has weighted service rate
at most the maximum-weighted-price schedule `max_s ∑_{l ∈ M_s} p_l c_l`. -/
theorem sum_price_mul_scheduledCapacity_le_maxWeight [Fintype L] [Fintype S] [DecidableEq L]
    [Nonempty S] {p : L → ℝ} (hp : ∀ l, 0 ≤ p l) (hcap : ∀ l, 0 ≤ W.capacity l)
    {f : S → ℝ} (hf : IsScheduleDist f) :
    ∑ l, p l * W.scheduledCapacity f l ≤
      Finset.univ.sup' Finset.univ_nonempty (W.scheduleWeight p) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (W.scheduleWeight p)
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hM0 : 0 ≤ M :=
    (Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (hcap l)).trans
      (Finset.le_sup' (W.scheduleWeight p) (Finset.mem_univ s₀))
  calc ∑ l, p l * W.scheduledCapacity f l
      = ∑ s, f s * W.scheduleWeight p s := W.sum_price_mul_scheduledCapacity_eq p f
    _ ≤ ∑ s, f s * M := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (Finset.le_sup' (W.scheduleWeight p) (Finset.mem_univ s)) (hf.1 s)
    _ = (∑ s, f s) * M := (Finset.sum_mul ..).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hf.2 hM0
    _ = M := one_mul M

/-- **Max-Weight corner-point attainment** ([OzdaglarSrikant2007], §22.1, p. 578, Eq. (22.20)):
there exists a pure schedule `s*` whose corner distribution `Pi.single s* 1` attains the exact
maximum `max_s ∑_{l ∈ M_s} p_l c_l` over all schedule distributions `IsScheduleDist`. -/
theorem exists_maxWeight_corner [Fintype L] [Fintype S] [DecidableEq L] [DecidableEq S]
    [Nonempty S] {p : L → ℝ} (hp : ∀ l, 0 ≤ p l) (hcap : ∀ l, 0 ≤ W.capacity l) :
    ∃ sStar : S, IsScheduleDist (Pi.single sStar 1) ∧
      ∑ l, p l * W.scheduledCapacity (Pi.single sStar 1) l =
        Finset.univ.sup' Finset.univ_nonempty (W.scheduleWeight p) ∧
      ∀ f, IsScheduleDist f →
        ∑ l, p l * W.scheduledCapacity f l ≤
          ∑ l, p l * W.scheduledCapacity (Pi.single sStar 1) l := by
  obtain ⟨sStar, _, hsStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (W.scheduleWeight p)
  have hdist : IsScheduleDist (Pi.single sStar (1 : ℝ)) := by
    refine ⟨fun s => ?_, ?_⟩
    · rcases eq_or_ne s sStar with rfl | hne
      · simp
      · simp [Pi.single_eq_of_ne hne]
    · simp
  have heq : ∑ l, p l * W.scheduledCapacity (Pi.single sStar 1) l =
      Finset.univ.sup' Finset.univ_nonempty (W.scheduleWeight p) := by
    rw [W.sum_price_mul_scheduledCapacity_eq, Finset.sum_eq_single sStar]
    · simpa only [Pi.single_eq_same, one_mul] using hsStar.symm
    · intro s _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ sStar) h
  refine ⟨sStar, hdist, heq, fun f hf => ?_⟩
  rw [heq]
  exact W.sum_price_mul_scheduledCapacity_le_maxWeight hp hcap hf

/-- **Wireless KKT sufficiency and dual decomposition** ([OzdaglarSrikant2007], §22.1,
Eqs. (22.16)–(22.20), pp. 577–578): every wireless KKT triple `(x, f, p)` for concave
differentiable utilities maximizes aggregate utility over all wireless-feasible `(x', f')`. -/
theorem IsWirelessKKT.isWirelessOptimum [Fintype R] [Fintype L] [Fintype S] [DecidableEq L]
    {W : WirelessNetworkModel R L S} {x : R → ℝ} {f : S → ℝ} {p : L → ℝ}
    (hkkt : W.IsWirelessKKT x f p)
    (hconc : ∀ r, ConcaveOn ℝ (Ici 0) (W.utility r))
    (hdiff : ∀ r, DifferentiableOn ℝ (W.utility r) (Ici 0)) :
    W.IsWirelessOptimum x f := by
  refine ⟨hkkt.feasible, fun x' f' hfeas' => ?_⟩
  have hpt : ∀ r, W.utility r (x' r) - W.routePrice p r * x' r ≤
      W.utility r (x r) - W.routePrice p r * x r := fun r =>
    NetworkUtilityModel.priceTaking_optimal_of_derivWithin (hconc r) (hdiff r) (hkkt.feasible.1 r)
      (hkkt.deriv_le r) (hkkt.deriv_eq_of_pos r) (hfeas'.1 r)
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
  simp only [Finset.sum_sub_distrib] at hsum
  rw [W.toNetworkUtilityModel.sum_routePrice_mul_eq_sum_price_mul_linkLoad p x',
    W.toNetworkUtilityModel.sum_routePrice_mul_eq_sum_price_mul_linkLoad p x] at hsum
  have hcap : ∑ l, p l * W.linkLoad x' l ≤ ∑ l, p l * W.linkLoad x l := by
    calc ∑ l, p l * W.linkLoad x' l
        ≤ ∑ l, p l * W.scheduledCapacity f' l :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (hfeas'.2.2 l) (hkkt.price_nonneg l)
      _ ≤ ∑ l, p l * W.scheduledCapacity f l := hkkt.schedule_opt f' hfeas'.2.1
      _ = ∑ l, p l * W.linkLoad x l :=
          Finset.sum_congr rfl fun l _ => by linarith [hkkt.comp_slack l]
  change ∑ r, W.utility r (x' r) ≤ ∑ r, W.utility r (x r)
  linarith

/-- The wireless constraints on `z = (x, f)` as one linear map: the link slack `R x - C f`, the
total schedule time `∑_s f_s`, and the negated coordinates `-z`, so that
`W.IsWirelessFeasible x f ↔ W.constraintMap (x, f) ≤ (0, 1, 0)`. -/
private def constraintMap [Fintype R] [Fintype S] [DecidableEq L] :
    (R ⊕ S → ℝ) →ₗ[ℝ] (L ⊕ Unit ⊕ (R ⊕ S) → ℝ) where
  toFun z := Sum.elim (fun l => W.linkLoad (z ∘ Sum.inl) l - W.scheduledCapacity (z ∘ Sum.inr) l)
    (Sum.elim (fun _ => ∑ s, z (Sum.inr s)) (-z))
  map_add' z z' := by
    ext (l | _ | i) <;>
      simp [NetworkUtilityModel.linkLoad, scheduledCapacity, Finset.sum_add_distrib, add_mul] <;>
      ring
  map_smul' c z := by
    ext (l | _ | i) <;>
      simp [NetworkUtilityModel.linkLoad, scheduledCapacity, Finset.mul_sum, mul_assoc, mul_sub]

private theorem isWirelessFeasible_iff_constraintMap_le [Fintype R] [Fintype S] [DecidableEq L]
    {x : R → ℝ} {f : S → ℝ} :
    W.IsWirelessFeasible x f ↔
      W.constraintMap (Sum.elim x f) ≤ (Sum.elim 0 (Sum.elim 1 0) : L ⊕ Unit ⊕ (R ⊕ S) → ℝ) := by
  simp [IsWirelessFeasible, IsScheduleDist, constraintMap, Pi.le_def]
  tauto

/-- **Wireless KKT necessity via Farkas' lemma** ([OzdaglarSrikant2007], §22.1,
Eqs. (22.16)–(22.20), pp. 577–578): every wireless optimum `(x, f)` for utilities differentiable on
`[0, ∞)` admits nonnegative link prices `p` satisfying `W.IsWirelessKKT x f p`. -/
theorem IsWirelessOptimum.exists_isWirelessKKT [Fintype R] [Fintype L] [Fintype S] [DecidableEq L]
    {W : WirelessNetworkModel R L S} {x : R → ℝ} {f : S → ℝ}
    (hopt : W.IsWirelessOptimum x f)
    (hdiff : ∀ r, DifferentiableOn ℝ (W.utility r) (Ici 0)) :
    ∃ p : L → ℝ, W.IsWirelessKKT x f p := by
  classical
  obtain ⟨μ, hμ0, hcs, hμ⟩ := W.constraintMap.exists_kkt_of_forall_eventually_le
    (g := Sum.elim (fun r => derivWithin (W.utility r) (Ici 0) (x r)) 0)
    (W.isWirelessFeasible_iff_constraintMap_le.1 hopt.1) fun d hd => by
      rw [← Sum.elim_comp_inl_inr d, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]
      refine W.derivWithin_dotProduct_nonpos hdiff hopt.1.1 (hd.mono fun t ht => ?_)
      have hfeas : W.IsWirelessFeasible (x + t • (d ∘ Sum.inl)) (f + t • (d ∘ Sum.inr)) :=
        W.isWirelessFeasible_iff_constraintMap_le.2 <| by
          convert ht using 2
          ext (r | s) <;> rfl
      exact ⟨hfeas.1, hopt.2 _ _ hfeas⟩
  -- `μ = (p, λ, ν)`: link prices `p`, total-time multiplier `λ`, nonnegativity multipliers `ν`
  have hcs_s : ∀ s, μ (.inr (.inr (.inr s))) * f s = 0 := fun s => by
    simpa [constraintMap] using hcs (.inr (.inr (.inr s)))
  have hlam : μ (.inr (.inl ())) * ∑ s, f s = μ (.inr (.inl ())) := by
    linarith [show μ (.inr (.inl ())) * (∑ s, f s - 1) = 0 by
      simpa [constraintMap] using hcs (.inr (.inl ()))]
  -- testing the multiplier identity on schedule directions `(0, f')`
  have hsched : ∀ f' : S → ℝ, ∑ l, μ (.inl l) * W.scheduledCapacity f' l =
      μ (.inr (.inl ())) * ∑ s, f' s - ∑ s, μ (.inr (.inr (.inr s))) * f' s := fun f' => by
    have := hμ (Sum.elim 0 f')
    simp [constraintMap, dotProduct, Fintype.sum_sum_type, NetworkUtilityModel.linkLoad] at this
    linarith
  obtain ⟨hle, heq⟩ := W.le_routePrice_of_forall_dotProduct (fun r => hμ0 (.inr (.inr (.inl r))))
    (fun r => by simpa [constraintMap] using hcs (.inr (.inr (.inl r)))) fun dx => by
      simpa [constraintMap, dotProduct, Fintype.sum_sum_type, scheduledCapacity, sub_eq_add_neg]
        using hμ (Sum.elim dx 0)
  refine ⟨fun l => μ (.inl l), hopt.1, fun l => hμ0 _,
    fun l => by simpa [constraintMap] using hcs (.inl l), hle, heq,
    fun f' hf' => ?_⟩
  have hν : 0 ≤ ∑ s, μ (.inr (.inr (.inr s))) * f' s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hμ0 _) (hf'.1 s)
  rw [hsched f', hsched f, Finset.sum_eq_zero fun s _ => hcs_s s, hlam]
  linarith [mul_le_mul_of_nonneg_left hf'.2 (hμ0 (.inr (.inl ())))]

/-- Existence of a wireless KKT primal-dual optimal triple `(x, f, p)` when every route is
nonempty, capacities are nonnegative, and utilities are differentiable on `[0, ∞)`
([OzdaglarSrikant2007], §22.1, Eqs. (22.16)–(22.20), pp. 577–578). -/
theorem exists_isWirelessKKT [Fintype R] [Fintype L] [Fintype S] [DecidableEq L]
    (hroute : ∀ r, (W.route r).Nonempty) (hcap : ∀ l, 0 ≤ W.capacity l)
    (hdiff : ∀ r, DifferentiableOn ℝ (W.utility r) (Ici 0)) :
    ∃ x f p, W.IsWirelessKKT x f p ∧ W.IsWirelessOptimum x f := by
  let K := {z : R ⊕ S → ℝ |
    W.constraintMap z ≤ (Sum.elim 0 (Sum.elim 1 0) : L ⊕ Unit ⊕ (R ⊕ S) → ℝ)}
  have hfeas : ∀ z ∈ K, W.IsWirelessFeasible (z ∘ Sum.inl) (z ∘ Sum.inr) := fun z hz =>
    W.isWirelessFeasible_iff_constraintMap_le.2 (by rwa [Sum.elim_comp_inl_inr])
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun i => isCompact_Icc (a := 0)
      (b := Sum.elim (fun r => ∑ l ∈ W.route r, W.capacity l) 1 i)).of_isClosed_subset
      (isClosed_le W.constraintMap.continuous_of_finiteDimensional continuous_const)
      fun z hz => ?_
    obtain ⟨hx0, hf, hload⟩ := hfeas z hz
    rintro (r | s) -
    · exact ⟨hx0 r, W.le_sum_capacity_of_linkLoad_le hroute hcap hx0
        (fun l => (hload l).trans (W.scheduledCapacity_le_capacity hcap hf l)) r⟩
    · exact ⟨hf.1 s, (Finset.single_le_sum (fun s' _ => hf.1 s') (Finset.mem_univ s)).trans hf.2⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn (f := fun z => W.welfare (z ∘ Sum.inl))
    ⟨0, by simp [K, Pi.le_def]⟩ <| continuousOn_finsetSum _ fun r _ =>
      (hdiff r).continuousOn.comp (continuous_apply (Sum.inl r)).continuousOn
        fun z hz => (hfeas z hz).1 r
  have hopt : W.IsWirelessOptimum (z ∘ Sum.inl) (z ∘ Sum.inr) := ⟨hfeas z hz, fun x' f' h' =>
    hmax (show Sum.elim x' f' ∈ K from W.isWirelessFeasible_iff_constraintMap_le.1 h')⟩
  obtain ⟨p, hkkt⟩ := hopt.exists_isWirelessKKT hdiff
  exact ⟨_, _, p, hkkt, hopt⟩

private theorem wireless_lyapunov_integrand_le [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L] {x xStar : R → ℝ} {f fStar : S → ℝ} {p pStar : L → ℝ}
    (hkkt : W.IsWirelessKKT xStar fStar pStar)
    (hp : ∀ l, 0 ≤ p l) (hf_dist : IsScheduleDist f)
    (hf_max : ∀ f', IsScheduleDist f' →
      ∑ l, p l * W.scheduledCapacity f' l ≤ ∑ l, p l * W.scheduledCapacity f l) :
    ∑ l, (p l - pStar l) * projDrift (W.linkLoad x l - W.scheduledCapacity f l) (p l) ≤
      ∑ r, (W.routePrice p r - W.routePrice pStar r) * (x r - xStar r) := by
  have hsched_term : ∑ l, (p l - pStar l) *
      (W.scheduledCapacity fStar l - W.scheduledCapacity f l) ≤ 0 := by
    have hsplit : ∑ l, (p l - pStar l) *
        (W.scheduledCapacity fStar l - W.scheduledCapacity f l) =
        (∑ l, p l * W.scheduledCapacity fStar l - ∑ l, p l * W.scheduledCapacity f l) +
        (∑ l, pStar l * W.scheduledCapacity f l -
          ∑ l, pStar l * W.scheduledCapacity fStar l) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsplit]
    linarith [hf_max fStar hkkt.feasible.2.1, hkkt.schedule_opt f hf_dist]
  have hcs_term : ∑ l, (p l - pStar l) *
      (W.linkLoad xStar l - W.scheduledCapacity fStar l) ≤ 0 := by
    refine Finset.sum_nonpos fun l _ => ?_
    have h1 : p l * (W.linkLoad xStar l - W.scheduledCapacity fStar l) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hp l) (sub_nonpos.mpr (hkkt.feasible.2.2 l))
    linarith [hkkt.comp_slack l]
  calc ∑ l, (p l - pStar l) *
          projDrift (W.linkLoad x l - W.scheduledCapacity f l) (p l)
      ≤ ∑ l, (p l - pStar l) * (W.linkLoad x l - W.scheduledCapacity f l) :=
        Finset.sum_le_sum fun l _ => mul_projDrift_le (hp l) (hkkt.price_nonneg l)
    _ = (∑ l, (p l - pStar l) * (W.linkLoad x l - W.linkLoad xStar l)) +
        (∑ l, (p l - pStar l) * (W.linkLoad xStar l - W.scheduledCapacity fStar l)) +
        (∑ l, (p l - pStar l) * (W.scheduledCapacity fStar l - W.scheduledCapacity f l)) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ ≤ ∑ l, (p l - pStar l) * (W.linkLoad x l - W.linkLoad xStar l) := by linarith
    _ = ∑ r, (W.routePrice p r - W.routePrice pStar r) * (x r - xStar r) := by
        simpa only [W.toNetworkUtilityModel.routePrice_sub,
          W.toNetworkUtilityModel.linkLoad_sub] using
          (W.toNetworkUtilityModel.sum_routePrice_mul_eq_sum_price_mul_linkLoad
            (fun l => p l - pStar l) (fun r => x r - xStar r)).symm

/-- **Wireless integral Lyapunov drift inequality under relaxed Max-Weight scheduling**
([OzdaglarSrikant2007], §22.1, Eq. (22.21), p. 578): along any trajectory of the Carathéodory
integral model with relaxed Max-Weight scheduling (`IsWirelessDualTrajectory`) with locally
integrable rates `x`, where `f s` is a supplied maximizing fractional schedule allocation
(`IsScheduleDist`) at each `s ∈ [a, b]` (rather than choosing a single maximizing schedule at
each instant as on p. 578; admitting a Filippov sliding-mode interpretation),
`lyapunov pStar (p b) - lyapunov pStar (p a)` is bounded above by
`∫ s in a..b, ∑ r, (q_r(s) - q*_r) (x_r(s) - x*_r)`. This statement does not identify its
solutions with the Filippov regularization of a single-schedule controller, establish trajectory
existence, or provide the source's approximate distributed scheduler. -/
theorem IsWirelessDualTrajectory.lyapunov_sub_le_integral [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L] {W : WirelessNetworkModel R L S}
    {x : ℝ → R → ℝ} {f : ℝ → S → ℝ} {p : ℝ → L → ℝ}
    (htraj : W.IsWirelessDualTrajectory x f p)
    {xStar : R → ℝ} {fStar : S → ℝ} {pStar : L → ℝ}
    (hkkt : W.IsWirelessKKT xStar fStar pStar)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hab : a ≤ b)
    (hf_dist : ∀ s ∈ Icc a b, IsScheduleDist (f s))
    (hf_max : ∀ s ∈ Icc a b, ∀ f', IsScheduleDist f' →
      ∑ l, p s l * W.scheduledCapacity f' l ≤ ∑ l, p s l * W.scheduledCapacity (f s) l)
    (hx_int : ∀ r, IntervalIntegrable (fun s => x s r) volume a b) :
    lyapunov pStar (p b) - lyapunov pStar (p a) ≤
      ∫ s in a..b, ∑ r, (W.routePrice (p s) r - W.routePrice pStar r) * (x s r - xStar r) :=
  W.toNetworkUtilityModel.lyapunov_sub_le_integral_of_pointwise ha hab htraj.2 hx_int fun s hs =>
    W.wireless_lyapunov_integrand_le hkkt (htraj.1 s (ha.trans hs.1)) (hf_dist s hs) (hf_max s hs)

/-- **Lyapunov stability of wireless dual congestion control with relaxed Max-Weight scheduling**
([OzdaglarSrikant2007], §22.1, Eqs. (22.15), (22.21), p. 578): `lyapunov pStar ∘ p` is
nonincreasing on `[0, ∞)` along any trajectory of the Carathéodory integral model with relaxed
Max-Weight scheduling (`IsWirelessDualTrajectory`, taking a supplied maximizing fractional
schedule allocation `IsScheduleDist` at each instant rather than choosing a single maximizing
schedule as on p. 578; admitting a Filippov sliding-mode interpretation) under myopic
price-taking rate control. This statement does not identify its solutions with the Filippov
regularization of a single-schedule controller, establish trajectory existence, or provide the
source's approximate distributed scheduler. -/
theorem IsWirelessDualTrajectory.antitoneOn_lyapunov_of_myopic [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L] {W : WirelessNetworkModel R L S}
    {x : ℝ → R → ℝ} {f : ℝ → S → ℝ} {p : ℝ → L → ℝ}
    {xStar : R → ℝ} {fStar : S → ℝ} {pStar : L → ℝ}
    (hU : ∀ r, IsAdmissibleUtility (W.utility r))
    (hkkt : W.IsWirelessKKT xStar fStar pStar)
    (htraj : W.IsWirelessDualTrajectory x f p)
    (hf_dist : ∀ t ∈ Ici (0 : ℝ), IsScheduleDist (f t))
    (hf_max : ∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
      ∑ l, p t l * W.scheduledCapacity f' l ≤ ∑ l, p t l * W.scheduledCapacity (f t) l)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    (hctrl_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (W.utility r) (Ici 0) (x t r) ≤ W.routePrice (p t) r)
    (hctrl_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x t r → derivWithin (W.utility r) (Ici 0) (x t r) = W.routePrice (p t) r) :
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) :=
  antitoneOn_lyapunov_of_pointwise_nonpos htraj.2 fun t ht =>
    (W.wireless_lyapunov_integrand_le hkkt (htraj.1 t ht) (hf_dist t ht) (hf_max t ht)).trans <|
      Finset.sum_nonpos fun r _ =>
        let h := NetworkUtilityModel.myopic_rate_term_le (hU r) (hx0 t ht r) (hkkt.feasible.1 r)
          (hctrl_le t ht r) (hctrl_eq t ht r) (hkkt.deriv_le r) (hkkt.deriv_eq_of_pos r)
        h.1.trans h.2

/-- **Global asymptotic convergence of wireless dual congestion control with relaxed Max-Weight
scheduling** ([OzdaglarSrikant2007], §22.1, Eqs. (22.15), (22.21), p. 578): for strictly concave
admissible utilities, any trajectory of the Carathéodory integral model with relaxed Max-Weight
scheduling (`IsWirelessDualTrajectory`, taking a supplied maximizing fractional schedule
allocation `IsScheduleDist` at each instant rather than choosing a single maximizing schedule as
on p. 578; admitting a Filippov sliding-mode interpretation) under myopic price-taking rate
control (`U'_r(x_r) ≤ q_r` with equality at `0 < x_r`) satisfies global rate convergence
`x(t) → x*`, route-price convergence `q_r(t) → q*_r` for every route with `0 < x*_r`, and under
`0 < x*` and full row rank (`Function.Injective W.routePrice`) link-price convergence
`p(t) → p*`. This statement does not identify its solutions with the Filippov regularization of
a single-schedule controller, establish trajectory existence, or provide the source's approximate
distributed scheduler. -/
theorem IsWirelessDualTrajectory.tendsto_of_myopic [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L] {W : WirelessNetworkModel R L S}
    {x : ℝ → R → ℝ} {f : ℝ → S → ℝ} {p : ℝ → L → ℝ}
    {xStar : R → ℝ} {fStar : S → ℝ} {pStar : L → ℝ}
    (hcap : ∀ l, 0 ≤ W.capacity l)
    (hU : ∀ r, IsAdmissibleUtility (W.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (W.utility r))
    (hkkt : W.IsWirelessKKT xStar fStar pStar)
    (htraj : W.IsWirelessDualTrajectory x f p)
    (hf_dist : ∀ t ∈ Ici (0 : ℝ), IsScheduleDist (f t))
    (hf_max : ∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
      ∑ l, p t l * W.scheduledCapacity f' l ≤ ∑ l, p t l * W.scheduledCapacity (f t) l)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    (hctrl_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (W.utility r) (Ici 0) (x t r) ≤ W.routePrice (p t) r)
    (hctrl_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x t r → derivWithin (W.utility r) (Ici 0) (x t r) = W.routePrice (p t) r) :
    Tendsto x atTop (𝓝 xStar) ∧
      (∀ r, 0 < xStar r →
        Tendsto (fun t => W.routePrice (p t) r) atTop (𝓝 (W.routePrice pStar r))) ∧
      ((∀ r, 0 < xStar r) → Function.Injective W.routePrice → Tendsto p atTop (𝓝 pStar)) :=
  W.toNetworkUtilityModel.tendsto_of_myopic_drift hcap hU hstrict hkkt.feasible.1 hkkt.deriv_le
    hkkt.deriv_eq_of_pos htraj.2
    (fun t ht l => ⟨W.scheduledCapacity_nonneg hcap (hf_dist t ht) l,
      W.scheduledCapacity_le_capacity hcap (hf_dist t ht) l⟩)
    hx0 hctrl_le hctrl_eq
    fun t ht => W.wireless_lyapunov_integrand_le hkkt (htraj.1 t ht) (hf_dist t ht) (hf_max t ht)

end WirelessNetworkModel

end Cslib.GameTheory
