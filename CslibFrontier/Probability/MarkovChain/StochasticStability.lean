/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Basic
public import CslibFrontier.Probability.MarkovChain.HittingTime
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds
import CslibFrontier.Probability.PMF.Simplex
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic stability of regularly perturbed finite Markov chains

This module develops the general theory of **stochastic stability** for regularly perturbed
finite Markov chains ([Young1993], [Ellison2000]), completely independent of any game-theoretic or
oligopoly model.

Given an unperturbed chain `P0 : MarkovChain S` on a finite state space `S`, a family
`P : ℝ → MarkovChain S` is a **regular perturbation** with step resistance `cost : S → S → ℕ∞`
(`IsRegularPerturbation P P0 cost`) if:

* `P ε x y → P0 x y` as `ε → 0⁺`;
* `cost x y = 0 ↔ P0 x y ≠ 0`;
* for finite `cost x y = k`, `(P ε x y).toReal / ε ^ k` converges to a positive limit as `ε → 0⁺`,
  while transitions with `cost x y = ⊤` vanish for all sufficiently small `ε > 0`.

A state `x` is **stochastically stable** (`IsStochasticallyStable π x`) under stationary
distributions `π ε` if `(π ε x).toReal` converges to a positive limit as `ε → 0⁺`.

Using Ellison's **radius** (`radius cost B w`, minimum resistance of any path from `w` exiting
`B`) and **coradius** (`coradius cost w`, worst-case minimum resistance from any state to `w`),
the main theorem (`stochasticallyStable_of_coradius_lt_radius` and
`tendsto_stationary_one_of_coradius_lt_radius`) proves via Kac's formula
(`IsStationary.mul_returnTime_eq_one`) and finite-horizon exit decompositions that whenever `w` is
`P0`-absorbing, every state in `B` reaches `w` along a zero-resistance path inside `B`, and
`coradius cost w < radius cost B w`, the stationary mass on `w` converges to `1` as `ε → 0⁺`, so
`w` is the unique stochastically stable state.

## Main definitions

* `Cslib.Probability.MarkovChain.pathLast`, `Cslib.Probability.MarkovChain.pathResistance`:
  endpoints and total resistance of finite transition paths.
* `Cslib.Probability.MarkovChain.minResistance`: minimum path resistance between two states.
* `Cslib.Probability.MarkovChain.coradius`, `Cslib.Probability.MarkovChain.radius`:
  Ellison's coradius and basin exit radius ([Ellison2000]).
* `Cslib.Probability.MarkovChain.IsRegularPerturbation`: regular perturbation of a Markov chain
  with resistance `cost : S → S → ℕ∞` ([Young1993]; [Ellison2000]).
* `Cslib.Probability.MarkovChain.IsStochasticallyStable`: positive limiting stationary
  probability as `ε → 0⁺` ([Young1993]; [Ellison2000]).

## Main results

* `Cslib.Probability.MarkovChain.exists_unique_isStationary_of_pow_pos`: a finite Markov chain
  whose `K`-step transition matrix is strictly positive has a unique stationary distribution.
* `Cslib.Probability.MarkovChain.tendsto_stationary_one_of_coradius_lt_radius`,
  `Cslib.Probability.MarkovChain.tendsto_stationary_zero_of_ne`,
  `Cslib.Probability.MarkovChain.stochasticallyStable_of_coradius_lt_radius`: **Ellison's
  Radius–Coradius Theorem** ([Ellison2000]) for absorbing limit sets.

## References

* [G. Ellison, *Basins of Attraction, Long-Run Stochastic Stability, and the Speed of Step-by-Step
  Evolution*][Ellison2000]
* [H. P. Young, *The Evolution of Conventions*][Young1993]
-/

public section

namespace Cslib.Probability.MarkovChain

open Finset Filter
open scoped ENNReal Topology Cslib.Probability.PMF

/-! ### Path resistance, radius, and coradius -/

section Resistance

variable {S : Type*}

/-- The final state reached from `x` along a finite list of successor states `xs`. -/
@[expose] def pathLast (x : S) : List S → S
  | [] => x
  | y :: ys => pathLast y ys

/-- Total resistance of traversing the path from `x` through `xs` under edge resistance
`cost`. -/
@[expose] def pathResistance (cost : S → S → ℕ∞) (x : S) : List S → ℕ∞
  | [] => 0
  | y :: ys => cost x y + pathResistance cost y ys

@[simp] theorem pathLast_nil (x : S) : pathLast x [] = x := rfl

@[simp] theorem pathLast_cons (x y : S) (ys : List S) :
    pathLast x (y :: ys) = pathLast y ys := rfl

@[simp] theorem pathResistance_nil (cost : S → S → ℕ∞) (x : S) :
    pathResistance cost x [] = 0 := rfl

@[simp] theorem pathResistance_cons (cost : S → S → ℕ∞) (x y : S) (ys : List S) :
    pathResistance cost x (y :: ys) = cost x y + pathResistance cost y ys := rfl

theorem pathLast_append (x : S) (xs ys : List S) :
    pathLast x (xs ++ ys) = pathLast (pathLast x xs) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons z zs ih => exact ih z

theorem pathResistance_append (cost : S → S → ℕ∞) (x : S) (xs ys : List S) :
    pathResistance cost x (xs ++ ys) =
      pathResistance cost x xs + pathResistance cost (pathLast x xs) ys := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
    simp only [List.cons_append, pathResistance_cons, pathLast_cons, ih, add_assoc]

/-- Minimum path resistance from `x` to `y` under `cost`. -/
noncomputable def minResistance (cost : S → S → ℕ∞) (x y : S) : ℕ∞ :=
  ⨅ (xs : List S) (_ : pathLast x xs = y), pathResistance cost x xs

theorem minResistance_le_of_path {cost : S → S → ℕ∞} {x y : S} {xs : List S}
    (h : pathLast x xs = y) : minResistance cost x y ≤ pathResistance cost x xs :=
  iInf₂_le xs h

@[simp] theorem minResistance_self (cost : S → S → ℕ∞) (x : S) : minResistance cost x x = 0 :=
  le_antisymm ((minResistance_le_of_path (pathLast_nil x)).trans_eq (pathResistance_nil cost x))
    zero_le

theorem minResistance_le_cost (cost : S → S → ℕ∞) (x y : S) :
    minResistance cost x y ≤ cost x y := by
  refine (minResistance_le_of_path (xs := [y]) (pathLast_cons x y [] ▸ pathLast_nil y)).trans_eq ?_
  simp

theorem minResistance_triangle (cost : S → S → ℕ∞) (x y z : S) :
    minResistance cost x z ≤ minResistance cost x y + minResistance cost y z := by
  simp only [minResistance, ENat.iInf₂_add, ENat.add_iInf₂]
  refine le_iInf₂ fun ys hys => le_iInf₂ fun xs hxs => ?_
  refine (iInf₂_le (xs ++ ys) (by rw [pathLast_append, hxs, hys])).trans_eq ?_
  rw [pathResistance_append, hxs]

/-- Ellison's **coradius** of state `w`: the worst-case minimum resistance from any state `x` to
`w` ([Ellison2000]). -/
noncomputable def coradius (cost : S → S → ℕ∞) (w : S) : ℕ∞ :=
  ⨆ x : S, minResistance cost x w

theorem minResistance_le_coradius (cost : S → S → ℕ∞) (x w : S) :
    minResistance cost x w ≤ coradius cost w :=
  le_iSup (fun y => minResistance cost y w) x

theorem coradius_le_iff {cost : S → S → ℕ∞} {w : S} {r : ℕ∞} :
    coradius cost w ≤ r ↔ ∀ x : S, minResistance cost x w ≤ r :=
  iSup_le_iff

/-- Minimum resistance of any path starting at `x` and ending outside `B`; when `x = w ∈ B`, this
is Ellison's **radius** of the basin `B` ([Ellison2000]). -/
noncomputable def radius (cost : S → S → ℕ∞) (B : Set S) (x : S) : ℕ∞ :=
  ⨅ (xs : List S) (_ : pathLast x xs ∉ B), pathResistance cost x xs

theorem radius_le_of_path {cost : S → S → ℕ∞} {B : Set S} {x : S} {xs : List S}
    (h : pathLast x xs ∉ B) : radius cost B x ≤ pathResistance cost x xs :=
  iInf₂_le xs h

theorem le_radius_iff {cost : S → S → ℕ∞} {B : Set S} {x : S} {r : ℕ∞} :
    r ≤ radius cost B x ↔ ∀ xs : List S, pathLast x xs ∉ B → r ≤ pathResistance cost x xs :=
  le_iInf₂_iff

theorem radius_le_cost_of_notMem {cost : S → S → ℕ∞} {B : Set S} {x y : S} (hy : y ∉ B) :
    radius cost B x ≤ cost x y := by
  refine (radius_le_of_path (xs := [y]) (by simpa using hy)).trans_eq ?_
  simp

theorem radius_le_add_radius (cost : S → S → ℕ∞) (B : Set S) (x : S) (xs : List S) :
    radius cost B x ≤ pathResistance cost x xs + radius cost B (pathLast x xs) := by
  simp only [radius, ENat.add_iInf₂]
  refine le_iInf₂ fun ys hys => ?_
  refine (iInf₂_le (xs ++ ys) (by
    rw [pathLast_append]
    exact hys)).trans_eq ?_
  rw [pathResistance_append]

theorem radius_le_cost_add_radius (cost : S → S → ℕ∞) (B : Set S) (x y : S) :
    radius cost B x ≤ cost x y + radius cost B y := by
  simpa using radius_le_add_radius cost B x [y]

end Resistance

/-! ### Regular perturbations and stochastic stability -/

section Definitions

variable {S : Type*}

/-- A family of Markov chains `P ε` is a **regular perturbation** of `P0` with transition
resistance `cost : S → S → ℕ∞` ([Young1993]; [Ellison2000]) if `P ε → P0` as `ε → 0⁺`,
`cost x y = 0 ↔ P0 x y ≠ 0`, each finite-resistance transition scales as `Θ(ε ^ k)`,
and infinite-resistance transitions vanish for all sufficiently small `ε > 0`. -/
structure IsRegularPerturbation (P : ℝ → MarkovChain S) (P0 : MarkovChain S)
    (cost : S → S → ℕ∞) : Prop where
  /-- Transition probabilities converge to `P0` as `ε → 0⁺`. -/
  tendsto_zero : ∀ x y, Tendsto (fun ε => (P ε x y).toReal) (𝓝[>] 0) (𝓝 (P0 x y).toReal)
  /-- Unperturbed positive-probability transitions are precisely those of resistance `0`. -/
  cost_zero_iff : ∀ x y, cost x y = 0 ↔ P0 x y ≠ 0
  /-- Finite-resistance transitions scale asymptotically as `L * ε ^ k` with `L > 0`. -/
  scaling_finite : ∀ x y (k : ℕ), cost x y = k →
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun ε => (P ε x y).toReal / ε ^ k) (𝓝[>] 0) (𝓝 L)
  /-- Infinite-resistance transitions have probability `0` near `0⁺`. -/
  scaling_top : ∀ x y, cost x y = ⊤ → ∀ᶠ ε in 𝓝[>] 0, P ε x y = 0

/-- A state `x` is **stochastically stable** under stationary distributions `π ε` if its
stationary mass converges to a strictly positive limit as `ε → 0⁺` ([Young1993]; [Ellison2000]). -/
@[expose] def IsStochasticallyStable (π : ℝ → PMF S) (x : S) : Prop :=
  ∃ p : ℝ, 0 < p ∧ Tendsto (fun ε => (π ε x).toReal) (𝓝[>] 0) (𝓝 p)

theorem IsStochasticallyStable.not_tendsto_zero {π : ℝ → PMF S} {x : S}
    (h : IsStochasticallyStable π x) :
    ¬ Tendsto (fun ε => (π ε x).toReal) (𝓝[>] 0) (𝓝 0) := by
  rintro h0
  obtain ⟨p, hp, hp_tend⟩ := h
  exact hp.ne' (tendsto_nhds_unique hp_tend h0)

end Definitions

/-! ### Existence and uniqueness of stationary distributions for positive-power chains -/

section StationaryExistence

open Cslib.Probability.PMF

private theorem dist_row_le_one_sub_min {S : Type*} [Fintype S] [Nonempty S]
    (Q : MarkovChain S) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : ∀ x y : S, δ ≤ (Q x y).toReal) (x₁ x₂ : S) :
    dist (Q x₁) (Q x₂) ≤ 1 - δ := by
  have hcard : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hsum : ∑ y : S, |(Q x₁ y).toReal - (Q x₂ y).toReal| ≤
      2 - 2 * (Fintype.card S : ℝ) * δ := by
    calc ∑ y : S, |(Q x₁ y).toReal - (Q x₂ y).toReal|
        ≤ ∑ y : S, (((Q x₁ y).toReal - δ) + ((Q x₂ y).toReal - δ)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h1 := sub_nonneg.2 (hδ_le x₁ y)
          have h2 := sub_nonneg.2 (hδ_le x₂ y)
          rw [show (Q x₁ y).toReal - (Q x₂ y).toReal =
            ((Q x₁ y).toReal - δ) - ((Q x₂ y).toReal - δ) by ring]
          exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
      _ = (∑ y : S, (Q x₁ y).toReal) + (∑ y : S, (Q x₂ y).toReal) -
            2 * (Fintype.card S : ℝ) * δ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = 2 - 2 * (Fintype.card S : ℝ) * δ := by
          rw [sum_toReal, sum_toReal]
          ring
  rw [dist_eq]
  have hle1 : 2 - 2 * (Fintype.card S : ℝ) * δ ≤ 2 * (1 - δ) := by
    nlinarith [hδ_pos.le]
  linarith

private theorem cauchySeq_iterate_bind {S : Type*} [Fintype S] (Q : MarkovChain S)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcontract : ∀ μ ν : PMF S, dist (μ.bind Q) (ν.bind Q) ≤ c * dist μ ν)
    (x₀ y : S) :
    CauchySeq (fun n => ((fun μ => μ.bind Q)^[n] (PMF.pure x₀) y).toReal) := by
  let step : PMF S → PMF S := fun μ => μ.bind Q
  let μ : ℕ → PMF S := fun n => step^[n] (PMF.pure x₀)
  have hstep_dist (n : ℕ) : dist (μ n) (μ (n + 1)) ≤ c ^ n := by
    induction n with
    | zero => exact dist_le_one _ _
    | succ n ih =>
      calc dist (μ (n + 1)) (μ (n + 2))
          = dist ((μ n).bind Q) ((μ (n + 1)).bind Q) := by
            simp only [μ, Function.iterate_succ_apply']
            rfl
        _ ≤ c * dist (μ n) (μ (n + 1)) := hcontract (μ n) (μ (n + 1))
        _ ≤ c * c ^ n := mul_le_mul_of_nonneg_left ih hc0
        _ = c ^ (n + 1) := (pow_succ' c n).symm
  refine cauchySeq_of_le_geometric c 2 hc1 fun n => ?_
  rw [Real.dist_eq]
  have hterm : |(μ n y).toReal - (μ (n + 1) y).toReal| ≤
      ∑ z : S, |(μ n z).toReal - (μ (n + 1) z).toReal| :=
    Finset.single_le_sum
      (f := fun z : S => |(μ n z).toReal - (μ (n + 1) z).toReal|)
      (fun z _ => abs_nonneg _) (Finset.mem_univ y)
  have hdist2 : ∑ z : S, |(μ n z).toReal - (μ (n + 1) z).toReal| =
      2 * dist (μ n) (μ (n + 1)) := by
    rw [dist_eq]
    ring
  linarith [hstep_dist n]

private theorem isStationary_of_iterate_tendsto {S : Type*} [Fintype S] (Q : MarkovChain S)
    (x₀ : S) (w : S → ℝ)
    (hw : ∀ y : S,
      Tendsto (fun n => ((fun μ => μ.bind Q)^[n] (PMF.pure x₀) y).toReal) atTop (𝓝 (w y))) :
    ∃ π : PMF S, Q.IsStationary π := by
  let step : PMF S → PMF S := fun μ => μ.bind Q
  let μ : ℕ → PMF S := fun n => step^[n] (PMF.pure x₀)
  have hw0 (y : S) : 0 ≤ w y :=
    ge_of_tendsto (hw y) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have hw1 : ∑ y : S, w y = 1 := by
    have hsum_tend : Tendsto (fun n => ∑ y : S, (μ n y).toReal) atTop (𝓝 (∑ y : S, w y)) :=
      tendsto_finsetSum Finset.univ fun y _ => hw y
    have hsum_one : (fun n => ∑ y : S, (μ n y).toReal) = fun _ => (1 : ℝ) :=
      funext fun n => sum_toReal (μ n)
    rw [hsum_one] at hsum_tend
    exact tendsto_nhds_unique hsum_tend tendsto_const_nhds
  let π : PMF S := ofRealWeights ⟨hw0, hw1⟩
  refine ⟨π, ?_⟩
  ext y
  refine (ENNReal.toReal_eq_toReal_iff'
    (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ y)).mp ?_
  have hlimL : Tendsto (fun n => (μ (n + 1) y).toReal) atTop (𝓝 (π y).toReal) := by
    rw [ofRealWeights_toReal]
    exact (hw y).comp (tendsto_add_atTop_nat 1)
  have hlimR : Tendsto (fun n => ∑ x : S, (μ n x).toReal * (Q x y).toReal) atTop
      (𝓝 (∑ x : S, w x * (Q x y).toReal)) :=
    tendsto_finsetSum Finset.univ fun x _ => (hw x).mul_const (Q x y).toReal
  have heq_n (n : ℕ) : (μ (n + 1) y).toReal = ∑ x : S, (μ n x).toReal * (Q x y).toReal := by
    have hsucc : μ (n + 1) = (μ n).bind Q :=
      Function.iterate_succ_apply' step n (PMF.pure x₀)
    rw [hsucc]
    exact bind_apply_toReal (μ n) Q y
  simp_rw [← heq_n] at hlimR
  have hwy : (π y).toReal = ∑ x : S, w x * (Q x y).toReal :=
    tendsto_nhds_unique hlimL hlimR
  rw [bind_apply_toReal]
  calc ∑ x : S, (π x).toReal * (Q x y).toReal
      = ∑ x : S, w x * (Q x y).toReal :=
        Finset.sum_congr rfl fun x _ => by rw [ofRealWeights_toReal]
    _ = (π y).toReal := hwy.symm

/-- **Existence and uniqueness of a stationary distribution**: if some power `P ^ K` of a Markov
chain on a nonempty finite state space has strictly positive entries everywhere, then `P` has a
unique stationary distribution. -/
theorem exists_unique_isStationary_of_pow_pos {S : Type*} [Finite S] [Nonempty S]
    (P : MarkovChain S) {K : ℕ} (hpos : ∀ x y : S, 0 < (P ^ K) x y) :
    ∃! π : PMF S, P.IsStationary π := by
  classical
  have := Fintype.ofFinite S
  let Q : MarkovChain S := P ^ K
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : S × S => (Q p.1 p.2).toReal)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ =>
    ENNReal.toReal_pos (hpos p.1 p.2).ne' (PMF.apply_ne_top (Q p.1) p.2)
  have hδ_le (x y : S) : δ ≤ (Q x y).toReal :=
    Finset.inf'_le (f := fun p : S × S => (Q p.1 p.2).toReal) (Finset.mem_univ (x, y))
  have hdist_row : ∀ x₁ x₂ : S, dist (Q x₁) (Q x₂) ≤ 1 - δ :=
    dist_row_le_one_sub_min Q hδ_pos hδ_le
  let c : ℝ := 1 - δ
  have hc_nonneg : 0 ≤ c := by
    obtain ⟨x₀⟩ := ‹Nonempty S›
    exact dist_nonneg.trans (hdist_row x₀ x₀)
  have hc_lt : c < 1 := by linarith
  have hcontract (μ ν : PMF S) : dist (μ.bind Q) (ν.bind Q) ≤ c * dist μ ν := by
    rw [mul_comm]
    exact dist_bind_le_mul μ ν Q hdist_row
  have huniq : ∀ μ ν : PMF S, Q.IsStationary μ → Q.IsStationary ν → μ = ν := by
    intro μ ν hμ hν
    have hle : dist μ ν ≤ c * dist μ ν := by
      simpa only [show μ.bind Q = μ from hμ, show ν.bind Q = ν from hν] using hcontract μ ν
    have h0 : dist μ ν = 0 := by nlinarith [dist_nonneg (x := μ) (y := ν)]
    exact eq_of_dist_eq_zero h0
  obtain ⟨x₀⟩ := ‹Nonempty S›
  choose w hw using fun y =>
    cauchySeq_tendsto_of_complete (cauchySeq_iterate_bind Q hc_nonneg hc_lt hcontract x₀ y)
  obtain ⟨π, hπQ⟩ := isStationary_of_iterate_tendsto Q x₀ w hw
  have hπP : P.IsStationary π := by
    have hPQ : (P * Q) = (Q * P) := by
      change P * P ^ K = P ^ K * P
      rw [← pow_succ', ← pow_succ]
    have hbind : (π.bind P).bind Q = π.bind P := by
      calc (π.bind P).bind Q = π.bind (P * Q) := PMF.bind_bind π P Q
        _ = π.bind (Q * P) := by rw [hPQ]
        _ = (π.bind Q).bind P := (PMF.bind_bind π Q P).symm
        _ = π.bind P := by rw [show π.bind Q = π from hπQ]
    exact huniq (π.bind P) π hbind hπQ
  exact ⟨π, hπP, fun π' hπ' => huniq π' π (hπ'.bind_pow K) hπQ⟩

end StationaryExistence

/-! ### Finite-horizon exit decomposition and Ellison's Radius–Coradius Theorem -/

section RadiusCoradius

section Helpers

variable {S : Type*}

private noncomputable def pathProb (P : MarkovChain S) : S → List S → ℝ≥0∞
  | _, [] => 1
  | x, y :: ys => P x y * pathProb P y ys

private theorem pathProb_le_one (P : MarkovChain S) (x : S) (xs : List S) :
    pathProb P x xs ≤ 1 := by
  induction xs generalizing x with
  | nil => simp [pathProb]
  | cons y ys ih =>
    exact (mul_le_mul' (PMF.coe_le_one (P x) y) (ih y)).trans_eq (one_mul 1)

variable [Fintype S] [DecidableEq S]

private theorem pathProb_add_survival_le_one (P : MarkovChain S) (w x : S) (xs : List S)
    (hlast : pathLast x xs = w) : pathProb P x xs + survival P w xs.length x ≤ 1 := by
  induction xs generalizing x with
  | nil =>
    have hx : x = w := hlast
    subst hx
    simp [pathProb]
  | cons y ys ih =>
    rcases eq_or_ne x w with rfl | hxw
    · simp only [List.length_cons, survival_self, add_zero]
      exact pathProb_le_one P x (y :: ys)
    · have hle : pathProb P y ys ≤ 1 - survival P w ys.length y :=
        ENNReal.le_sub_of_add_le_right (survival_ne_top w ys.length y) (ih y hlast)
      calc pathProb P x (y :: ys) + survival P w (y :: ys).length x
          = survival P w (ys.length + 1) x + P x y * pathProb P y ys := by
            rw [add_comm]
            rfl
        _ ≤ survival P w (ys.length + 1) x + P x y * (1 - survival P w ys.length y) := by
            gcongr
        _ ≤ 1 := survival_succ_add_le hxw y ys.length

private noncomputable def inBSurvival (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w : S) : ℕ → S → ℝ≥0∞
  | 0, x => if x ∈ B ∧ x ≠ w then 1 else 0
  | t + 1, x => if x ∈ B ∧ x ≠ w then ∑ y, P x y * inBSurvival P B w t y else 0

private noncomputable def zeroBSurvival (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (cost : S → S → ℕ∞) [DecidableRel fun x y => cost x y = 0] (w : S) : ℕ → S → ℝ≥0∞
  | 0, x => if x ∈ B ∧ x ≠ w then 1 else 0
  | t + 1, x =>
    if x ∈ B ∧ x ≠ w then ∑ y, (if cost x y = 0 then P x y else 0) * zeroBSurvival P B cost w t y
    else 0

private noncomputable def firstExit (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w : S) : ℕ → S → ℝ≥0∞
  | 0, x => if x ∉ B then 1 else 0
  | t + 1, x => if x ∈ B ∧ x ≠ w then ∑ y, P x y * firstExit P B w t y else 0

private noncomputable def exitPartialSum (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w : S) (t : ℕ) (x : S) : ℝ≥0∞ :=
  ∑ j ∈ range (t + 1), firstExit P B w j x

private theorem inBSurvival_zero (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w x : S) : inBSurvival P B w 0 x = if x ∈ B ∧ x ≠ w then 1 else 0 := rfl

private theorem inBSurvival_succ (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w : S) (t : ℕ) (x : S) :
    inBSurvival P B w (t + 1) x =
      if x ∈ B ∧ x ≠ w then ∑ y, P x y * inBSurvival P B w t y else 0 := rfl

private theorem zeroBSurvival_zero (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (cost : S → S → ℕ∞) [DecidableRel fun x y => cost x y = 0] (w x : S) :
    zeroBSurvival P B cost w 0 x = if x ∈ B ∧ x ≠ w then 1 else 0 := rfl

private theorem zeroBSurvival_succ (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (cost : S → S → ℕ∞) [DecidableRel fun x y => cost x y = 0] (w : S) (t : ℕ) (x : S) :
    zeroBSurvival P B cost w (t + 1) x =
      if x ∈ B ∧ x ≠ w then
        ∑ y, (if cost x y = 0 then P x y else 0) * zeroBSurvival P B cost w t y
      else 0 := rfl

private theorem firstExit_zero (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w x : S) : firstExit P B w 0 x = if x ∉ B then 1 else 0 := rfl

private theorem firstExit_succ (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w : S) (t : ℕ) (x : S) :
    firstExit P B w (t + 1) x =
      if x ∈ B ∧ x ≠ w then ∑ y, P x y * firstExit P B w t y else 0 := rfl

private noncomputable def maxSurvival (P : MarkovChain S) (w : S) (t : ℕ) : ℝ≥0∞ :=
  Finset.univ.sup fun z : S => survival P w t z

private theorem zeroBSurvival_le_inBSurvival (P : MarkovChain S) (B : Set S)
    [DecidablePred (· ∈ B)] (cost : S → S → ℕ∞) [DecidableRel fun x y => cost x y = 0]
    (w : S) : ∀ t x, zeroBSurvival P B cost w t x ≤ inBSurvival P B w t x
  | 0, _ => le_rfl
  | t + 1, x => by
    rw [zeroBSurvival_succ, inBSurvival_succ]
    split_ifs with hx
    · refine sum_le_sum fun y _ => ?_
      refine mul_le_mul' ?_ (zeroBSurvival_le_inBSurvival P B cost w t y)
      split_ifs <;> simp only [le_rfl, zero_le]
    · exact le_rfl

private theorem inBSurvival_le_one (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w : S) : ∀ t x, inBSurvival P B w t x ≤ 1
  | 0, x => by rw [inBSurvival_zero]; split_ifs <;> simp only [le_rfl, zero_le]
  | t + 1, x => by
    rw [inBSurvival_succ]
    split_ifs with hx
    · calc ∑ y, P x y * inBSurvival P B w t y ≤ ∑ y, P x y * 1 :=
            sum_le_sum fun y _ => mul_le_mul_right (inBSurvival_le_one P B w t y) _
        _ = 1 := by simp only [mul_one, sum_apply]
    · exact zero_le

private theorem inBSurvival_eq_zero_of_not (P : MarkovChain S) (B : Set S)
    [DecidablePred (· ∈ B)] (w : S) :
    ∀ (m : ℕ) {x : S}, ¬(x ∈ B ∧ x ≠ w) → inBSurvival P B w m x = 0
  | 0, _, hx => by rw [inBSurvival_zero, ite_eq_right hx]
  | _ + 1, _, hx => by rw [inBSurvival_succ, ite_eq_right hx]

private theorem inBSurvival_succ_le (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w : S) : ∀ t x, inBSurvival P B w (t + 1) x ≤ inBSurvival P B w t x
  | 0, x => by
    rw [inBSurvival_succ, inBSurvival_zero]
    split_ifs with hx
    · calc ∑ y, P x y * (if y ∈ B ∧ y ≠ w then (1 : ℝ≥0∞) else 0)
          ≤ ∑ y, P x y * 1 := by
            refine sum_le_sum fun y _ => mul_le_mul_right ?_ _
            split_ifs <;> simp only [le_rfl, zero_le]
        _ = 1 := by simp only [mul_one, sum_apply]
    · exact le_rfl
  | t + 1, x => by
    rw [inBSurvival_succ, inBSurvival_succ]
    split_ifs with hx
    · exact sum_le_sum fun y _ => mul_le_mul_right (inBSurvival_succ_le P B w t y) _
    · exact le_rfl

private theorem inBSurvival_antitone (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w x : S) : Antitone fun t => inBSurvival P B w t x :=
  antitone_nat_of_succ_le fun t => inBSurvival_succ_le P B w t x

private theorem inBSurvival_add_le (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w : S) {m : ℕ} {c : ℝ≥0∞} (hc : ∀ y ∈ B, inBSurvival P B w m y ≤ c) :
    ∀ t x, inBSurvival P B w (t + m) x ≤ c * inBSurvival P B w t x
  | 0, x => by
    rw [inBSurvival_zero, Nat.zero_add]
    split_ifs with hx
    · rw [mul_one]
      exact hc x hx.1
    · rw [inBSurvival_eq_zero_of_not P B w m hx, mul_zero]
  | t + 1, x => by
    rw [Nat.add_right_comm t 1 m, inBSurvival_succ, inBSurvival_succ]
    split_ifs with hx
    · rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      calc P x y * inBSurvival P B w (t + m) y
          ≤ P x y * (c * inBSurvival P B w t y) :=
            mul_le_mul_right (inBSurvival_add_le P B w hc t y) _
        _ = c * (P x y * inBSurvival P B w t y) := mul_left_comm _ _ _
    · rw [mul_zero]

private theorem pathProb_add_inBSurvival_le_one (P : MarkovChain S) (B : Set S)
    [DecidablePred (· ∈ B)] (w x : S) (xs : List S) (hxB : x ∈ B) (hxsB : ∀ z ∈ xs, z ∈ B)
    (hlast : pathLast x xs = w) : pathProb P x xs + inBSurvival P B w xs.length x ≤ 1 := by
  induction xs generalizing x with
  | nil =>
    have hx : x = w := hlast
    subst hx
    simp [pathProb, inBSurvival_zero]
  | cons y ys ih =>
    rcases eq_or_ne x w with rfl | hxw
    · simp only [List.length_cons, inBSurvival_succ, ne_eq, not_true_eq_false, and_false,
        ↓reduceIte, add_zero]
      exact pathProb_le_one P x (y :: ys)
    · have hyB : y ∈ B := hxsB y List.mem_cons_self
      have hysB : ∀ z ∈ ys, z ∈ B := fun z hz => hxsB z (List.mem_cons_of_mem y hz)
      have hne_top : inBSurvival P B w ys.length y ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (inBSurvival_le_one P B w ys.length y)
      have hle : pathProb P y ys ≤ 1 - inBSurvival P B w ys.length y :=
        ENNReal.le_sub_of_add_le_right hne_top (ih y hyB hysB hlast)
      have hsucc : inBSurvival P B w (ys.length + 1) x +
          P x y * (1 - inBSurvival P B w ys.length y) ≤ 1 := by
        rw [inBSurvival_succ]
        simp only [hxB, hxw, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [← add_sum_erase _ _ (mem_univ y)]
        calc P x y * inBSurvival P B w ys.length y +
              ∑ z ∈ univ.erase y, P x z * inBSurvival P B w ys.length z +
              P x y * (1 - inBSurvival P B w ys.length y)
            ≤ P x y * inBSurvival P B w ys.length y + ∑ z ∈ univ.erase y, P x z +
              P x y * (1 - inBSurvival P B w ys.length y) := by
              gcongr with z
              exact (mul_le_mul_right (inBSurvival_le_one P B w ys.length z) _).trans_eq
                (mul_one _)
          _ = P x y * (inBSurvival P B w ys.length y + (1 - inBSurvival P B w ys.length y)) +
              ∑ z ∈ univ.erase y, P x z := by ring
          _ = 1 := by
              rw [add_tsub_cancel_of_le (inBSurvival_le_one P B w ys.length y), mul_one,
                add_sum_erase _ _ (mem_univ y), sum_apply P x]
      calc pathProb P x (y :: ys) + inBSurvival P B w (y :: ys).length x
          = inBSurvival P B w (ys.length + 1) x + P x y * pathProb P y ys := by
            rw [add_comm]
            rfl
        _ ≤ inBSurvival P B w (ys.length + 1) x +
              P x y * (1 - inBSurvival P B w ys.length y) := by
            gcongr
        _ ≤ 1 := hsucc

private theorem tsum_geometric_le_of_add_le {f : ℕ → ℝ≥0∞} {M : ℕ} (hM : 1 ≤ M) {c : ℝ≥0∞}
    (hf : ∀ k r : ℕ, f (k * M + r) ≤ c ^ k) :
    ∑' t, f t ≤ (M : ℝ≥0∞) * (1 - c)⁻¹ := by
  have : NeZero M := ⟨by omega⟩
  rw [← (Nat.divModEquiv M).symm.tsum_eq, tsum_prod']
  calc ∑' k : ℕ, ∑' r : Fin M, f ((Nat.divModEquiv M).symm (k, r))
      ≤ ∑' k : ℕ, (M : ℝ≥0∞) * c ^ k := by
        refine tsum_le_tsum fun k => ?_
        rw [tsum_fintype]
        calc ∑ r : Fin M, f (k * M + r) ≤ ∑ _r : Fin M, c ^ k :=
              sum_le_sum fun r _ => hf k r
          _ = M * c ^ k := by simp
    _ = (M : ℝ≥0∞) * (1 - c)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

private theorem exitPartialSum_zero (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w x : S) : exitPartialSum P B w 0 x = if x ∉ B then 1 else 0 := by
  simp [exitPartialSum, firstExit_zero]

private theorem exitPartialSum_le_one (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w : S) : ∀ t x, exitPartialSum P B w t x ≤ 1
  | 0, x => by
    rw [exitPartialSum_zero]
    split_ifs <;> simp only [le_rfl, zero_le]
  | t + 1, x => by
    unfold exitPartialSum
    rw [sum_range_succ']
    by_cases hx : x ∈ B ∧ x ≠ w
    · have h0 : firstExit P B w 0 x = 0 := by simp [firstExit_zero, hx.1]
      rw [h0, add_zero]
      calc ∑ j ∈ range (t + 1), firstExit P B w (j + 1) x
          = ∑ j ∈ range (t + 1), ∑ y, P x y * firstExit P B w j y := by
            refine sum_congr rfl fun j _ => ?_
            simp [firstExit_succ, hx]
        _ = ∑ y, P x y * exitPartialSum P B w t y := by
            rw [sum_comm]
            refine sum_congr rfl fun y _ => ?_
            rw [← mul_sum]
            rfl
        _ ≤ ∑ y, P x y * 1 :=
            sum_le_sum fun y _ => mul_le_mul_right (exitPartialSum_le_one P B w t y) _
        _ = 1 := by simp only [mul_one, sum_apply]
    · have hrest : ∀ j ∈ range (t + 1), firstExit P B w (j + 1) x = 0 := fun j _ => by
        simp [firstExit_succ, hx]
      rw [sum_eq_zero hrest, zero_add, firstExit_zero]
      split_ifs <;> simp only [le_rfl, zero_le]

private theorem exitPartialSum_mono (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w x : S) : Monotone fun t => exitPartialSum P B w t x :=
  monotone_nat_of_le_succ fun t => by
    calc exitPartialSum P B w t x
        = ∑ j ∈ range (t + 1), firstExit P B w j x := rfl
      _ ≤ (∑ j ∈ range (t + 1), firstExit P B w j x) + firstExit P B w (t + 1) x := le_self_add
      _ = exitPartialSum P B w (t + 1) x :=
          (sum_range_succ (fun j => firstExit P B w j x) (t + 1)).symm

private theorem exitPartialSum_succ_of_mem (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    {w x : S} (hx : x ∈ B ∧ x ≠ w) (t : ℕ) :
    exitPartialSum P B w (t + 1) x = ∑ y, P x y * exitPartialSum P B w t y := by
  unfold exitPartialSum
  rw [sum_range_succ', show firstExit P B w 0 x = 0 from by simp [firstExit_zero, hx.1], add_zero]
  calc ∑ j ∈ range (t + 1), firstExit P B w (j + 1) x
      = ∑ j ∈ range (t + 1), ∑ y, P x y * firstExit P B w j y :=
        sum_congr rfl fun j _ => by simp [firstExit_succ, hx]
    _ = ∑ y, P x y * exitPartialSum P B w t y := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ => by
          rw [← mul_sum]
          rfl

private theorem exitPartialSum_self (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    {w : S} (hw : w ∈ B) (t : ℕ) : exitPartialSum P B w t w = 0 := by
  unfold exitPartialSum
  refine sum_eq_zero fun j _ => ?_
  cases j with
  | zero => simp [firstExit_zero, hw]
  | succ j => simp [firstExit_succ]

private theorem survival_le_inBSurvival_add_sum_firstExit (P : MarkovChain S) (B : Set S)
    [DecidablePred (· ∈ B)] (w : S) :
    ∀ t x, survival P w t x ≤
      inBSurvival P B w t x + ∑ j ∈ range (t + 1), firstExit P B w j x * maxSurvival P w (t - j)
  | 0, x => by
    rcases eq_or_ne x w with rfl | hxw
    · simp
    · by_cases hxB : x ∈ B
      · simp [inBSurvival_zero, hxB, hxw, survival_zero_of_ne hxw]
      · rw [inBSurvival_zero]
        simp only [hxB, false_and, ↓reduceIte, zero_add, range_one, sum_singleton, Nat.sub_zero,
          firstExit_zero, not_false_eq_true, one_mul, survival_zero_of_ne hxw]
        simpa [maxSurvival, survival_zero_of_ne hxw] using
          le_sup (f := fun z : S => survival P w 0 z) (mem_univ x)
  | t + 1, x => by
    rcases eq_or_ne x w with rfl | hxw
    · simp
    · by_cases hxB : x ∈ B
      · rw [survival_succ_of_ne hxw, sum_range_succ',
          show firstExit P B w 0 x = 0 from by simp [firstExit_zero, hxB], zero_mul, add_zero,
          inBSurvival_succ]
        have hx : x ∈ B ∧ x ≠ w := ⟨hxB, hxw⟩
        rw [ite_eq_left hx]
        have hstep (j : ℕ) : firstExit P B w (j + 1) x = ∑ y, P x y * firstExit P B w j y := by
          simp [firstExit_succ, hx]
        simp_rw [hstep, Nat.add_sub_add_right, sum_mul]
        rw [sum_comm, ← sum_add_distrib]
        refine sum_le_sum fun y _ => ?_
        simp_rw [mul_assoc, ← mul_sum, ← mul_add]
        exact mul_le_mul_right (survival_le_inBSurvival_add_sum_firstExit P B w t y) _
      · have hmax : survival P w (t + 1) x ≤ maxSurvival P w (t + 1) :=
          le_sup (f := fun z : S => survival P w (t + 1) z) (mem_univ x)
        rw [sum_range_succ']
        have h0 : firstExit P B w 0 x = 1 := by simp [firstExit_zero, hxB]
        rw [h0, Nat.sub_zero, one_mul]
        refine hmax.trans ?_
        rw [← add_assoc]
        have hzero_rest :
            (0 : ℝ≥0∞) ≤ inBSurvival P B w (t + 1) x +
              ∑ j ∈ range (t + 1),
                firstExit P B w (j + 1) x * maxSurvival P w (t + 1 - (j + 1)) := zero_le
        exact (zero_add (maxSurvival P w (t + 1))).symm.trans_le
          (add_le_add_left hzero_rest (maxSurvival P w (t + 1)))

private theorem hittingTime_le_inBTime_add_exit_mul (P : MarkovChain S) (B : Set S)
    [DecidablePred (· ∈ B)] (w x : S) :
    hittingTime P w x ≤
      (∑' t, inBSurvival P B w t x) +
        (∑' j, firstExit P B w j x) * ∑' m, maxSurvival P w m := by
  rw [hittingTime_eq_tsum_survival, tsum_mul_tsum_eq_tsum_sum_range, ← tsum_add]
  exact tsum_le_tsum fun t => survival_le_inBSurvival_add_sum_firstExit P B w t x

private theorem tsum_firstExit_eq_iSup (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (w x : S) : ∑' j, firstExit P B w j x = ⨆ t, exitPartialSum P B w t x := by
  rw [tsum_eq_iSup_sum]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun s => ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · let N := s.max' hs
      have hsub : s ⊆ range (N + 1) :=
        fun a ha => mem_range.2 (Nat.lt_succ_of_le (le_max' s a ha))
      exact (sum_le_sum_of_subset hsub).trans (le_iSup (fun t => exitPartialSum P B w t x) N)
  · refine iSup_le fun t =>
      le_iSup (fun s : Finset ℕ => ∑ j ∈ s, firstExit P B w j x) (range (t + 1))

omit [Fintype S] [DecidableEq S] in
private theorem exists_regular_bounds [Finite S] [Nonempty S] {P : ℝ → MarkovChain S}
    {P0 : MarkovChain S} {cost : S → S → ℕ∞} (hreg : IsRegularPerturbation P P0 cost) :
    ∃ a₀ b₀ δ₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 1 ≤ b₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ ε ∈ Set.Ioo 0 δ₀, ∀ x y : S,
        (cost x y = ⊤ → P ε x y = 0) ∧
        (∀ k : ℕ, cost x y = k →
          a₀ * ε ^ k ≤ (P ε x y).toReal ∧ (P ε x y).toReal ≤ b₀ * ε ^ k) := by
  classical
  have := Fintype.ofFinite S
  have hpair : ∀ p : S × S, ∃ a b : ℝ, 0 < a ∧ 1 ≤ b ∧
      ∀ᶠ ε in 𝓝[>] 0,
        (cost p.1 p.2 = ⊤ → P ε p.1 p.2 = 0) ∧
        (∀ k : ℕ, cost p.1 p.2 = k →
          a * ε ^ k ≤ (P ε p.1 p.2).toReal ∧ (P ε p.1 p.2).toReal ≤ b * ε ^ k) := by
    intro ⟨x, y⟩
    rcases eq_or_ne (cost x y) ⊤ with htop | hne
    · refine ⟨1, 1, one_pos, le_rfl, ?_⟩
      filter_upwards [hreg.scaling_top x y htop] with ε h0
      refine ⟨fun _ => h0, fun k hk => ?_⟩
      exact absurd (htop.symm.trans hk) (ENat.natCast_ne_top k).symm
    · let k₀ := (cost x y).toNat
      have hk₀ : cost x y = k₀ := (ENat.natCast_toNat hne).symm
      obtain ⟨L, hL, hL_tend⟩ := hreg.scaling_finite x y k₀ hk₀
      refine ⟨L / 2, max 1 (2 * L), half_pos hL, le_max_left _ _, ?_⟩
      have hgt : ∀ᶠ ε in 𝓝[>] 0, L / 2 < (P ε x y).toReal / ε ^ k₀ :=
        hL_tend.eventually (lt_mem_nhds (by linarith))
      have hlt : ∀ᶠ ε in 𝓝[>] 0, (P ε x y).toReal / ε ^ k₀ < 2 * L :=
        hL_tend.eventually (gt_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, hgt, hlt] with ε (hε : 0 < ε) hlo hhi
      refine ⟨fun htop => absurd htop hne, fun k hk => ?_⟩
      have hk_eq : k = k₀ := ENat.natCast_inj.mp (hk.symm.trans hk₀)
      rw [hk_eq]
      have hpow : 0 < ε ^ k₀ := pow_pos hε k₀
      refine ⟨(le_div_iff₀ hpow).mp hlo.le, ?_⟩
      have hle2 : (P ε x y).toReal ≤ (2 * L) * ε ^ k₀ := (div_le_iff₀ hpow).mp hhi.le
      exact hle2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (2 * L)) hpow.le)
  choose a b ha hb hev using hpair
  have hfin : ∀ᶠ ε in 𝓝[>] 0, ∀ p : S × S,
      (cost p.1 p.2 = ⊤ → P ε p.1 p.2 = 0) ∧
      (∀ k : ℕ, cost p.1 p.2 = k →
        a p * ε ^ k ≤ (P ε p.1 p.2).toReal ∧ (P ε p.1 p.2).toReal ≤ b p * ε ^ k) :=
    eventually_all.2 hev
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset zero_lt_one).mp hfin
  let a₀ := min 1 (Finset.univ.inf' Finset.univ_nonempty a)
  let b₀ := max 1 (Finset.univ.sup' Finset.univ_nonempty b)
  refine ⟨a₀, b₀, δ₀,
    lt_min zero_lt_one ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ => ha p),
    min_le_left _ _, le_max_left _ _, hδ₀.1, hδ₀.2, fun ε hε x y => ?_⟩
  have hxy := hδ₀_sub hε (x, y)
  refine ⟨hxy.1, fun k hk => ?_⟩
  have hk_bounds := hxy.2 k hk
  have ha_le : a₀ ≤ a (x, y) := (min_le_right _ _).trans (Finset.inf'_le a (mem_univ (x, y)))
  have hb_le : b (x, y) ≤ b₀ := (le_sup' b (mem_univ (x, y))).trans (le_max_right _ _)
  have hpow : 0 ≤ ε ^ k := pow_nonneg hε.1.le k
  exact ⟨(mul_le_mul_of_nonneg_right ha_le hpow).trans hk_bounds.1,
    hk_bounds.2.trans (mul_le_mul_of_nonneg_right hb_le hpow)⟩

omit [Fintype S] [DecidableEq S] in
private theorem pathProb_ge_of_bounds {P : MarkovChain S} {cost : S → S → ℕ∞}
    {a₀ ε : ℝ} (ha₀ : 0 < a₀) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hlow : ∀ x y (k : ℕ), cost x y = k → a₀ * ε ^ k ≤ (P x y).toReal)
    {x : S} (xs : List S) {d : ℕ} (hd : pathResistance cost x xs ≤ d) :
    ENNReal.ofReal (a₀ ^ xs.length * ε ^ d) ≤ pathProb P x xs := by
  induction xs generalizing x d with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul, pathProb]
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ hε0 hε1)
  | cons y ys ih =>
    simp only [pathResistance_cons] at hd
    have hxy_ne : cost x y ≠ ⊤ := fun htop => by
      rw [htop, top_add] at hd
      exact not_lt_of_ge hd (ENat.natCast_lt_top d)
    have hys_ne : pathResistance cost y ys ≠ ⊤ := fun htop => by
      rw [htop, add_top] at hd
      exact not_lt_of_ge hd (ENat.natCast_lt_top d)
    let k := (cost x y).toNat
    let d' := (pathResistance cost y ys).toNat
    have hk : cost x y = k := (ENat.natCast_toNat hxy_ne).symm
    have hd' : pathResistance cost y ys = d' := (ENat.natCast_toNat hys_ne).symm
    have hsum : k + d' ≤ d := by
      have : ((k + d' : ℕ) : ℕ∞) ≤ d := by simpa [ENat.natCast_add, hk, hd'] using hd
      exact ENat.natCast_le_natCast.mp this
    have hε_pow : ε ^ d ≤ ε ^ (k + d') := pow_le_pow_of_le_one hε0 hε1 hsum
    have hprod_le : a₀ ^ (y :: ys).length * ε ^ d ≤
        (a₀ * ε ^ k) * (a₀ ^ ys.length * ε ^ d') := by
      have hpow_eq : a₀ ^ (y :: ys).length * ε ^ (k + d') =
          (a₀ * ε ^ k) * (a₀ ^ ys.length * ε ^ d') := by
        simp only [List.length_cons, pow_succ', pow_add]
        ring
      exact (mul_le_mul_of_nonneg_left hε_pow (pow_nonneg ha₀.le _)).trans_eq hpow_eq
    have hstep : ENNReal.ofReal (a₀ * ε ^ k) ≤ P x y := by
      calc ENNReal.ofReal (a₀ * ε ^ k) ≤ ENNReal.ofReal (P x y).toReal :=
            ENNReal.ofReal_le_ofReal (hlow x y k hk)
        _ = P x y := ENNReal.ofReal_toReal (PMF.apply_ne_top (P x) y)
    have htail : ENNReal.ofReal (a₀ ^ ys.length * ε ^ d') ≤ pathProb P y ys :=
      ih hd'.le
    calc ENNReal.ofReal (a₀ ^ (y :: ys).length * ε ^ d)
        ≤ ENNReal.ofReal ((a₀ * ε ^ k) * (a₀ ^ ys.length * ε ^ d')) :=
          ENNReal.ofReal_le_ofReal hprod_le
      _ = ENNReal.ofReal (a₀ * ε ^ k) * ENNReal.ofReal (a₀ ^ ys.length * ε ^ d') :=
          ENNReal.ofReal_mul (mul_nonneg ha₀.le (pow_nonneg hε0 k))
      _ ≤ P x y * pathProb P y ys := mul_le_mul' hstep htail

private theorem one_sub_ofReal {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - ENNReal.ofReal u = ENNReal.ofReal (1 - u) := by
  calc 1 - ENNReal.ofReal u
      = (ENNReal.ofReal u + ENNReal.ofReal (1 - u)) - ENNReal.ofReal u := by
        rw [← ENNReal.ofReal_add hu0 (sub_nonneg.2 hu1), add_sub_cancel, ENNReal.ofReal_one]
    _ = ENNReal.ofReal (1 - u) := ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top

private theorem step_mul_exitPartialSum_le_high (P : MarkovChain S) (B : Set S)
    [DecidablePred (· ∈ B)] (w y z : S) {b₀ ε stepC_single : ℝ} (hb₀ : 0 ≤ b₀)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hb_le : b₀ ≤ stepC_single) {k d : ℕ} (hkd : k ≤ d)
    (hP : P y z ≤ ENNReal.ofReal (b₀ * ε ^ d)) (s : ℕ) :
    P y z * exitPartialSum P B w s z ≤ ENNReal.ofReal (stepC_single * ε ^ k) := by
  have hε_pow : ε ^ d ≤ ε ^ k := pow_le_pow_of_le_one hε0 hε1 hkd
  calc P y z * exitPartialSum P B w s z
      ≤ P y z * 1 := mul_le_mul_right (exitPartialSum_le_one P B w _ _) _
    _ = P y z := mul_one _
    _ ≤ ENNReal.ofReal (b₀ * ε ^ d) := hP
    _ ≤ ENNReal.ofReal (stepC_single * ε ^ k) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hle1 : b₀ * ε ^ d ≤ b₀ * ε ^ k := mul_le_mul_of_nonneg_left hε_pow hb₀
        have hle2 : b₀ * ε ^ k ≤ stepC_single * ε ^ k :=
          mul_le_mul_of_nonneg_right hb_le (pow_nonneg hε0 k)
        exact hle1.trans hle2

private theorem step_mul_exitPartialSum_le_lt (P : MarkovChain S) (B : Set S)
    [DecidablePred (· ∈ B)] (cost : S → S → ℕ∞) (w y z : S) {b₀ ε : ℝ} (hb₀ : 0 ≤ b₀)
    (hε0 : 0 ≤ ε) {k d : ℕ} (hk1 : 1 ≤ k) (hd_pos : 1 ≤ d) (hd_eq : cost y z = d)
    (hP : P y z ≤ ENNReal.ofReal (b₀ * ε ^ d)) (M : ℕ → ℝ) (hM_nonneg : ∀ d', 0 ≤ M d')
    (hIH : ∀ d' < k, ∀ u ∈ B, (d' : ℕ∞) ≤ radius cost B u →
      ∀ s, exitPartialSum P B w s u ≤ ENNReal.ofReal (M d' * ε ^ d'))
    (hzB : z ∈ B) (hyR : (k : ℕ∞) ≤ radius cost B y) (s : ℕ) :
    P y z * exitPartialSum P B w s z ≤
      ENNReal.ofReal (b₀ * (1 + ∑ d' ∈ range k, M d') * ε ^ k) := by
  have hkd_lt : k - d < k := Nat.sub_lt hk1 hd_pos
  have hzR : ((k - d : ℕ) : ℕ∞) ≤ radius cost B z := by
    have htri := radius_le_cost_add_radius cost B y z
    rw [hd_eq] at htri
    have hadd : ((d : ℕ∞) + ((k - d : ℕ) : ℕ∞)) ≤ d + radius cost B z := by
      have hk_eq : (k : ℕ∞) = d + ((k - d : ℕ) : ℕ∞) := by
        norm_cast
        omega
      rw [← hk_eq]
      exact hyR.trans htri
    exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top d)).mp hadd
  have hE := hIH (k - d) hkd_lt z hzB hzR s
  have hM_le : M (k - d) ≤ 1 + ∑ d' ∈ range k, M d' := by
    have h1 := single_le_sum (fun d' _ => hM_nonneg d') (mem_range.2 hkd_lt)
    linarith
  have hpow_eq : (b₀ * ε ^ d) * (M (k - d) * ε ^ (k - d)) = (b₀ * M (k - d)) * ε ^ k := by
    have hε_pow : ε ^ d * ε ^ (k - d) = ε ^ k := by
      have hkd_add : d + (k - d) = k := by omega
      rw [← pow_add, hkd_add]
    calc (b₀ * ε ^ d) * (M (k - d) * ε ^ (k - d))
        = (b₀ * M (k - d)) * (ε ^ d * ε ^ (k - d)) := by ring
      _ = (b₀ * M (k - d)) * ε ^ k := by rw [hε_pow]
  calc P y z * exitPartialSum P B w s z
      ≤ ENNReal.ofReal (b₀ * ε ^ d) * ENNReal.ofReal (M (k - d) * ε ^ (k - d)) :=
        mul_le_mul' hP hE
    _ = ENNReal.ofReal ((b₀ * ε ^ d) * (M (k - d) * ε ^ (k - d))) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hb₀ (pow_nonneg hε0 d))]
    _ = ENNReal.ofReal ((b₀ * M (k - d)) * ε ^ k) := by rw [hpow_eq]
    _ ≤ ENNReal.ofReal (b₀ * (1 + ∑ d' ∈ range k, M d') * ε ^ k) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM_le hb₀) (pow_nonneg hε0 k))

private theorem step_mul_exitPartialSum_le (P : MarkovChain S) (B : Set S)
    [DecidablePred (· ∈ B)] (cost : S → S → ℕ∞) (w : S) (hwB : w ∈ B) {b₀ ε : ℝ}
    (hb₀ : 0 ≤ b₀) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hstep : ∀ x y : S, (cost x y = ⊤ → P x y = 0) ∧
      (∀ k : ℕ, cost x y = k → P x y ≤ ENNReal.ofReal (b₀ * ε ^ k)))
    (k : ℕ) (hk1 : 1 ≤ k) (M : ℕ → ℝ) (hM_nonneg : ∀ d, 0 ≤ M d)
    (hIH : ∀ d < k, ∀ u ∈ B, (d : ℕ∞) ≤ radius cost B u →
      ∀ s, exitPartialSum P B w s u ≤ ENNReal.ofReal (M d * ε ^ d))
    {t m : ℕ} {U : ℝ≥0∞} {stepC : ℝ}
    (ih : ∀ z ∈ B, (k : ℕ∞) ≤ radius cost B z →
      exitPartialSum P B w (t + m) z ≤ zeroBSurvival P B cost w m z * U +
        ENNReal.ofReal ((m : ℝ) * stepC * ε ^ k))
    {y : S} (hyR : (k : ℕ∞) ≤ radius cost B y) (z : S) :
    P y z * exitPartialSum P B w (t + m) z ≤
      (if cost y z = 0 then P y z else 0) * zeroBSurvival P B cost w m z * U +
        P y z * ENNReal.ofReal ((m : ℝ) * stepC * ε ^ k) +
        ENNReal.ofReal (b₀ * (1 + ∑ d ∈ range k, M d) * ε ^ k) := by
  have hb_le : b₀ ≤ b₀ * (1 + ∑ d ∈ range k, M d) := by
    have : 0 ≤ ∑ d ∈ range k, M d := sum_nonneg fun d _ => hM_nonneg d
    nlinarith
  rcases eq_or_ne z w with rfl | hzw
  · simp [exitPartialSum_self P B hwB (t + m)]
  · by_cases hzB : z ∈ B
    · by_cases hcost0 : cost y z = 0
      · have hzR : (k : ℕ∞) ≤ radius cost B z := by
          have htri := radius_le_cost_add_radius cost B y z
          rw [hcost0, zero_add] at htri
          exact hyR.trans htri
        calc P y z * exitPartialSum P B w (t + m) z
            ≤ P y z * (zeroBSurvival P B cost w m z * U +
                ENNReal.ofReal ((m : ℝ) * stepC * ε ^ k)) := by
              gcongr
              exact ih z hzB hzR
          _ = (if cost y z = 0 then P y z else 0) * zeroBSurvival P B cost w m z * U +
                P y z * ENNReal.ofReal ((m : ℝ) * stepC * ε ^ k) := by
                simp [hcost0, mul_add, mul_assoc]
          _ ≤ _ := le_self_add
      · rcases eq_or_ne (cost y z) ⊤ with htop | hne
        · simp [(hstep y z).1 htop]
        · let d := (cost y z).toNat
          have hd_eq : cost y z = d := (ENat.natCast_toNat hne).symm
          have hd_pos : 1 ≤ d := by
            have : d ≠ 0 := fun h0 => hcost0 (by simpa [h0] using hd_eq)
            omega
          have hP : P y z ≤ ENNReal.ofReal (b₀ * ε ^ d) := (hstep y z).2 d hd_eq
          by_cases hkd : k ≤ d
          · exact (step_mul_exitPartialSum_le_high P B w y z hb₀ hε0 hε1 hb_le hkd hP
              (t + m)).trans (le_add_left le_rfl)
          · exact (step_mul_exitPartialSum_le_lt P B cost w y z hb₀ hε0 hk1 hd_pos hd_eq hP
              M hM_nonneg hIH hzB hyR (t + m)).trans (le_add_left le_rfl)
    · rcases eq_or_ne (cost y z) ⊤ with htop | hne
      · simp [(hstep y z).1 htop]
      · let d := (cost y z).toNat
        have hd_eq : cost y z = d := (ENat.natCast_toNat hne).symm
        have hkd : k ≤ d := ENat.natCast_le_natCast.mp
          (hyR.trans ((radius_le_cost_of_notMem hzB).trans_eq hd_eq))
        exact (step_mul_exitPartialSum_le_high P B w y z hb₀ hε0 hε1 hb_le hkd
          ((hstep y z).2 d hd_eq) (t + m)).trans (le_add_left le_rfl)

private theorem exitPartialSum_add_le_zeroBSurvival (P : MarkovChain S) (B : Set S)
    [DecidablePred (· ∈ B)] (cost : S → S → ℕ∞) [DecidableRel fun x y => cost x y = 0]
    (w : S) (hwB : w ∈ B) {b₀ ε : ℝ} (hb₀ : 0 ≤ b₀) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hstep : ∀ x y : S, (cost x y = ⊤ → P x y = 0) ∧
      (∀ k : ℕ, cost x y = k → P x y ≤ ENNReal.ofReal (b₀ * ε ^ k)))
    (k : ℕ) (hk1 : 1 ≤ k) (M : ℕ → ℝ) (hM_nonneg : ∀ d, 0 ≤ M d)
    (hIH : ∀ d < k, ∀ y ∈ B, (d : ℕ∞) ≤ radius cost B y →
      ∀ t, exitPartialSum P B w t y ≤ ENNReal.ofReal (M d * ε ^ d))
    (t : ℕ) :
    let U : ℝ≥0∞ := Finset.univ.sup fun y =>
      if y ∈ B ∧ (k : ℕ∞) ≤ radius cost B y then exitPartialSum P B w t y else 0
    let stepC : ℝ := (Fintype.card S : ℝ) * b₀ * (1 + ∑ d ∈ range k, M d)
    ∀ m : ℕ, ∀ y ∈ B, (k : ℕ∞) ≤ radius cost B y →
      exitPartialSum P B w (t + m) y ≤
        zeroBSurvival P B cost w m y * U + ENNReal.ofReal ((m : ℝ) * stepC * ε ^ k) := by
  intro U stepC m
  have hstepC : 0 ≤ stepC := by
    have hsum : 0 ≤ ∑ d ∈ range k, M d := sum_nonneg fun d _ => hM_nonneg d
    positivity
  induction m with
  | zero =>
    intro y hyB hyR
    simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero, add_zero]
    rcases eq_or_ne y w with rfl | hyw
    · simp [exitPartialSum_self P B hwB t]
    · rw [zeroBSurvival_zero]
      simp only [hyB, hyw, ne_eq, not_false_eq_true, and_self, ↓reduceIte, one_mul]
      simpa [hyB, hyR] using
        le_sup (f := fun z : S =>
          if z ∈ B ∧ (k : ℕ∞) ≤ radius cost B z then exitPartialSum P B w t z else 0)
          (mem_univ y)
  | succ m ih =>
    intro y hyB hyR
    rcases eq_or_ne y w with rfl | hyw
    · simp [exitPartialSum_self P B hwB (t + (m + 1))]
    · rw [← add_assoc, exitPartialSum_succ_of_mem P B ⟨hyB, hyw⟩]
      let stepC_single : ℝ := b₀ * (1 + ∑ d ∈ range k, M d)
      have hsingle_nonneg : 0 ≤ stepC_single :=
        mul_nonneg hb₀ (add_nonneg zero_le_one (sum_nonneg fun d _ => hM_nonneg d))
      calc ∑ z : S, P y z * exitPartialSum P B w (t + m) z
          ≤ ∑ z : S, ((if cost y z = 0 then P y z else 0) * zeroBSurvival P B cost w m z * U +
              P y z * ENNReal.ofReal ((m : ℝ) * stepC * ε ^ k) +
              ENNReal.ofReal (stepC_single * ε ^ k)) :=
            sum_le_sum fun z _ => step_mul_exitPartialSum_le P B cost w hwB hb₀ hε0 hε1
              hstep k hk1 M hM_nonneg hIH ih hyR z
        _ = (∑ z : S, (if cost y z = 0 then P y z else 0) *
                zeroBSurvival P B cost w m z) * U +
              (∑ z : S, P y z) * ENNReal.ofReal ((m : ℝ) * stepC * ε ^ k) +
              (Fintype.card S : ℝ≥0∞) * ENNReal.ofReal (stepC_single * ε ^ k) := by
            simp only [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
        _ = zeroBSurvival P B cost w (m + 1) y * U +
              ENNReal.ofReal ((m : ℝ) * stepC * ε ^ k) +
              ENNReal.ofReal ((Fintype.card S : ℝ) * (stepC_single * ε ^ k)) := by
            rw [zeroBSurvival_succ]
            simp only [hyB, hyw, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
              sum_apply P y, one_mul]
            rw [← ENNReal.ofReal_natCast (Fintype.card S),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = zeroBSurvival P B cost w (m + 1) y * U +
              ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * stepC * ε ^ k) := by
            rw [add_assoc, ← ENNReal.ofReal_add
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hstepC) (pow_nonneg hε0 k))
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hsingle_nonneg (pow_nonneg hε0 k)))]
            congr 2
            simp only [Nat.cast_add, Nat.cast_one, stepC, stepC_single]
            ring

private theorem exitPartialSum_mul_step_le (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (cost : S → S → ℕ∞) [DecidableRel fun x y => cost x y = 0]
    (w : S) (hwB : w ∈ B) {b₀ ε : ℝ} (hb₀ : 0 ≤ b₀) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hstep : ∀ x y : S, (cost x y = ⊤ → P x y = 0) ∧
      (∀ k : ℕ, cost x y = k → P x y ≤ ENNReal.ofReal (b₀ * ε ^ k)))
    {K₀ : ℕ} {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hinB : ∀ y ∈ B, inBSurvival P B w K₀ y ≤ ENNReal.ofReal (1 - c₀))
    (k : ℕ) (hk1 : 1 ≤ k) (M : ℕ → ℝ) (hM_nonneg : ∀ d, 0 ≤ M d)
    (hIH : ∀ d < k, ∀ z ∈ B, (d : ℕ∞) ≤ radius cost B z →
      ∀ s, exitPartialSum P B w s z ≤ ENNReal.ofReal (M d * ε ^ d)) :
    let K₁ := K₀ + 1
    let stepC : ℝ := (Fintype.card S : ℝ) * b₀ * (1 + ∑ d ∈ range k, M d)
    let Mk : ℝ := (K₁ : ℝ) * stepC / c₀ + 1
    ∀ q : ℕ, ∀ z ∈ B, (k : ℕ∞) ≤ radius cost B z →
      exitPartialSum P B w (q * K₁) z ≤ ENNReal.ofReal (Mk * ε ^ k) := by
  intro K₁ stepC Mk q
  have hstepC_nonneg : 0 ≤ stepC := by
    have hsum : 0 ≤ ∑ d ∈ range k, M d := sum_nonneg fun d _ => hM_nonneg d
    positivity
  have hMk_pos : 0 < Mk := by positivity
  induction q with
  | zero =>
    intro z hzB _
    simp only [Nat.zero_mul, exitPartialSum_zero, hzB, not_true_eq_false, ↓reduceIte, zero_le]
  | succ q ihq =>
    intro z hzB hzR
    rw [Nat.succ_mul]
    let U : ℝ≥0∞ := Finset.univ.sup fun u =>
      if u ∈ B ∧ (k : ℕ∞) ≤ radius cost B u then exitPartialSum P B w (q * K₁) u else 0
    have hU : U ≤ ENNReal.ofReal (Mk * ε ^ k) := by
      refine Finset.sup_le fun u _ => ?_
      split_ifs with hu
      · exact ihq u hu.1 hu.2
      · exact zero_le
    have hzero_le : zeroBSurvival P B cost w K₁ z ≤ ENNReal.ofReal (1 - c₀) :=
      (zeroBSurvival_le_inBSurvival P B cost w K₁ z).trans
        ((inBSurvival_antitone P B w z (Nat.le_succ K₀)).trans (hinB z hzB))
    have hstep_q := exitPartialSum_add_le_zeroBSurvival P B cost w hwB hb₀ hε0 hε1
      hstep k hk1 M hM_nonneg hIH (q * K₁) K₁ z hzB hzR
    have harith : (1 - c₀) * Mk + (K₁ : ℝ) * stepC ≤ Mk := by
      have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
      have heq : (1 - c₀) * Mk + (K₁ : ℝ) * stepC = Mk - c₀ := by
        simp only [Mk]
        field_simp [hc₀_ne]
        ring
      linarith
    calc exitPartialSum P B w (q * K₁ + K₁) z
        ≤ zeroBSurvival P B cost w K₁ z * U + ENNReal.ofReal ((K₁ : ℝ) * stepC * ε ^ k) := hstep_q
      _ ≤ ENNReal.ofReal (1 - c₀) * ENNReal.ofReal (Mk * ε ^ k) +
            ENNReal.ofReal ((K₁ : ℝ) * stepC * ε ^ k) := by gcongr
      _ = ENNReal.ofReal (((1 - c₀) * Mk + (K₁ : ℝ) * stepC) * ε ^ k) := by
          rw [← ENNReal.ofReal_mul (sub_nonneg.2 hc₀_le),
            ← ENNReal.ofReal_add
              (mul_nonneg (sub_nonneg.2 hc₀_le) (mul_nonneg hMk_pos.le (pow_nonneg hε0 k)))
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg K₁) hstepC_nonneg) (pow_nonneg hε0 k))]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (Mk * ε ^ k) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right harith (pow_nonneg hε0 k))

private theorem exists_exitPartialSum_bound {P : ℝ → MarkovChain S} {cost : S → S → ℕ∞}
    (B : Set S) [DecidablePred (· ∈ B)]
    (w : S) (hwB : w ∈ B) {b₀ δ₀ : ℝ} (hb₀ : 0 ≤ b₀) (hδ₀ : δ₀ ≤ 1)
    (hstep : ∀ ε ∈ Set.Ioo 0 δ₀, ∀ x y : S, (cost x y = ⊤ → P ε x y = 0) ∧
      (∀ k : ℕ, cost x y = k → P ε x y ≤ ENNReal.ofReal (b₀ * ε ^ k)))
    {K₀ : ℕ} {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hinB : ∀ ε ∈ Set.Ioo 0 δ₀, ∀ y ∈ B, inBSurvival (P ε) B w K₀ y ≤ ENNReal.ofReal (1 - c₀)) :
    ∀ k : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ ε ∈ Set.Ioo 0 δ₀, ∀ y ∈ B, (k : ℕ∞) ≤ radius cost B y →
      ∀ t, exitPartialSum (P ε) B w t y ≤ ENNReal.ofReal (M * ε ^ k) := by
  intro k
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · refine ⟨1, one_pos, fun ε _ y _ _ t => ?_⟩
      simpa using exitPartialSum_le_one (P ε) B w t y
    · choose M_fn hM_fn using fun (d : ℕ) (hd : d < k) => ih d hd
      let M : ℕ → ℝ := fun d => if h : d < k then M_fn d h else 1
      have hM_nonneg (d : ℕ) : 0 ≤ M d := by
        dsimp only [M]
        split_ifs with h
        · exact (hM_fn d h).1.le
        · exact zero_le_one
      let stepC : ℝ := (Fintype.card S : ℝ) * b₀ * (1 + ∑ d ∈ range k, M d)
      have hstepC_nonneg : 0 ≤ stepC := by
        have hsum : 0 ≤ ∑ d ∈ range k, M d := sum_nonneg fun d _ => hM_nonneg d
        positivity
      let K₁ := K₀ + 1
      let Mk : ℝ := (K₁ : ℝ) * stepC / c₀ + 1
      have hMk_pos : 0 < Mk := by positivity
      refine ⟨Mk, hMk_pos, fun ε hε y hyB hyR t => ?_⟩
      have hε1 : ε ≤ 1 := hε.2.le.trans hδ₀
      have hIH_d (d : ℕ) (hd : d < k) (z : S) (hzB : z ∈ B) (hzR : (d : ℕ∞) ≤ radius cost B z)
          (s : ℕ) : exitPartialSum (P ε) B w s z ≤ ENNReal.ofReal (M d * ε ^ d) := by
        have hMeq : M d = M_fn d hd := by
          dsimp only [M]
          split_ifs
          rfl
        rw [hMeq]
        exact (hM_fn d hd).2 ε hε z hzB hzR s
      have hmult := exitPartialSum_mul_step_le (P ε) B cost w hwB hb₀ hε.1.le hε1 (hstep ε hε)
        hc₀_pos hc₀_le (hinB ε hε) k hk1 M hM_nonneg hIH_d (t + 1) y hyB hyR
      have ht_le : t ≤ (t + 1) * K₁ := by
        have h1 : 1 ≤ K₁ := Nat.le_add_left 1 K₀
        calc t ≤ t + 1 := Nat.le_succ t
          _ = (t + 1) * 1 := (mul_one _).symm
          _ ≤ (t + 1) * K₁ := Nat.mul_le_mul_left (t + 1) h1
      exact (exitPartialSum_mono (P ε) B w y ht_le).trans hmult

private theorem exists_reach_path_le (cost : S → S → ℕ∞) (w : S) {r : ℕ}
    (hcor_le : coradius cost w ≤ r) (x : S) :
    ∃ xs : List S, pathLast x xs = w ∧ pathResistance cost x xs ≤ r := by
  have hmin_le : minResistance cost x w ≤ r := (minResistance_le_coradius cost x w).trans hcor_le
  have hlt_R : minResistance cost x w < (r + 1 : ℕ∞) :=
    hmin_le.trans_lt (ENat.natCast_lt_natCast.2 (Nat.lt_succ_self r))
  unfold minResistance at hlt_R
  rw [iInf_lt_iff] at hlt_R
  obtain ⟨xs, hres⟩ := hlt_R
  rw [iInf_lt_iff] at hres
  obtain ⟨hlast, hres'⟩ := hres
  exact ⟨xs, hlast, ENat.lt_natCast_add_one_iff.1 hres'⟩

private theorem maxSurvival_tsum_le_of_step (P : MarkovChain S) (w : S) {K₁ r : ℕ}
    (hK₁_pos : 1 ≤ K₁) {c₁ ε : ℝ} (hc₁_pos : 0 < c₁) (hc₁_le : c₁ ≤ 1)
    (hε_pos : 0 < ε) (hε1 : ε ≤ 1)
    (hsurv_bound : ∀ x : S, survival P w K₁ x ≤ ENNReal.ofReal (1 - c₁ * ε ^ r)) :
    ∑' m, maxSurvival P w m ≤ ENNReal.ofReal ((K₁ : ℝ) / c₁ / ε ^ r) := by
  have hc₁ε_pos : 0 < c₁ * ε ^ r := mul_pos hc₁_pos (pow_pos hε_pos r)
  have hc₁ε_le : c₁ * ε ^ r ≤ 1 :=
    (mul_le_mul hc₁_le (pow_le_one₀ hε_pos.le hε1)
      (pow_nonneg hε_pos.le r) zero_le_one).trans_eq (one_mul 1)
  let c := ENNReal.ofReal (1 - c₁ * ε ^ r)
  have hgeom (k r' : ℕ) : maxSurvival P w (k * K₁ + r') ≤ c ^ k := by
    refine Finset.sup_le fun z _ => ?_
    induction k generalizing z with
    | zero => simpa only [Nat.zero_mul, Nat.zero_add, pow_zero] using survival_le_one w r' z
    | succ k ih =>
      calc survival P w ((k + 1) * K₁ + r') z
          = survival P w ((k * K₁ + r') + K₁) z :=
            congrArg (survival P w · z) (by ring)
        _ ≤ c * survival P w (k * K₁ + r') z :=
            survival_add_le (S := Set.univ) (by simp) (fun y _ => hsurv_bound y) _ z trivial
        _ ≤ c * c ^ k := mul_le_mul_right (ih z (mem_univ z)) _
        _ = c ^ (k + 1) := (pow_succ' c k).symm
  have hinv : (1 - c)⁻¹ = ENNReal.ofReal ((c₁ * ε ^ r)⁻¹) := by
    dsimp only [c]
    rw [one_sub_ofReal (sub_nonneg.2 hc₁ε_le) (sub_le_self 1 hc₁ε_pos.le),
      sub_sub_cancel, ENNReal.ofReal_inv_of_pos hc₁ε_pos]
  refine (tsum_geometric_le_of_add_le hK₁_pos hgeom).trans_eq ?_
  rw [hinv, ← ENNReal.ofReal_natCast K₁, ← ENNReal.ofReal_mul (Nat.cast_nonneg K₁)]
  congr 1
  field_simp [hc₁_pos.ne', (pow_pos hε_pos r).ne']

private theorem exists_maxSurvival_tsum_bound {P : ℝ → MarkovChain S} {cost : S → S → ℕ∞}
    (w : S) {a₀ δ₀ : ℝ} (ha₀_pos : 0 < a₀) (ha₀_le : a₀ ≤ 1) (hδ₀_le : δ₀ ≤ 1)
    (hlow : ∀ ε ∈ Set.Ioo 0 δ₀, ∀ x y (k : ℕ), cost x y = k → a₀ * ε ^ k ≤ (P ε x y).toReal)
    {r : ℕ} (hcor_le : coradius cost w ≤ r) :
    ∃ C_hit : ℝ, 0 < C_hit ∧ ∀ ε ∈ Set.Ioo 0 δ₀,
      (∑' m, maxSurvival (P ε) w m ≤ ENNReal.ofReal (C_hit / ε ^ r)) ∧
      (∀ x : S, hittingTime (P ε) w x ≠ ⊤) := by
  choose xs_reach hxs_last hxs_res using exists_reach_path_le cost w hcor_le
  let K₁ : ℕ := Finset.univ.sup (fun x : S => (xs_reach x).length) + 1
  have hK₁_pos : 1 ≤ K₁ := Nat.le_add_left 1 _
  let c₁ : ℝ := a₀ ^ K₁
  have hc₁_pos : 0 < c₁ := pow_pos ha₀_pos K₁
  have hc₁_le : c₁ ≤ 1 := pow_le_one₀ ha₀_pos.le ha₀_le
  refine ⟨(K₁ : ℝ) / c₁, by positivity, fun ε hε => ?_⟩
  have hε1 : ε ≤ 1 := hε.2.le.trans hδ₀_le
  have hsurv_bound (x : S) : survival (P ε) w K₁ x ≤ ENNReal.ofReal (1 - c₁ * ε ^ r) := by
    have hlen : (xs_reach x).length ≤ K₁ :=
      (le_sup (f := fun z : S => (xs_reach z).length) (mem_univ x)).trans (Nat.le_succ _)
    have hprob := pathProb_ge_of_bounds ha₀_pos hε.1.le hε1 (hlow ε hε) (xs_reach x) (hxs_res x)
    have ha_pow : c₁ ≤ a₀ ^ (xs_reach x).length := pow_le_pow_of_le_one ha₀_pos.le ha₀_le hlen
    have hprob1 : ENNReal.ofReal (c₁ * ε ^ r) ≤ pathProb (P ε) x (xs_reach x) :=
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ha_pow (pow_nonneg hε.1.le r))).trans hprob
    have hadd := pathProb_add_survival_le_one (P ε) w x (xs_reach x) (hxs_last x)
    have hne_prob : pathProb (P ε) x (xs_reach x) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pathProb_le_one (P ε) x (xs_reach x))
    have hsurv_anti : survival (P ε) w K₁ x ≤ 1 - pathProb (P ε) x (xs_reach x) :=
      (survival_antitone w x hlen).trans (ENNReal.le_sub_of_add_le_left hne_prob hadd)
    have hc₁ε : c₁ * ε ^ r ≤ 1 :=
      (mul_le_mul hc₁_le (pow_le_one₀ hε.1.le hε1)
        (pow_nonneg hε.1.le r) zero_le_one).trans_eq (one_mul 1)
    calc survival (P ε) w K₁ x ≤ 1 - pathProb (P ε) x (xs_reach x) := hsurv_anti
      _ ≤ 1 - ENNReal.ofReal (c₁ * ε ^ r) := tsub_le_tsub_left hprob1 1
      _ = ENNReal.ofReal (1 - c₁ * ε ^ r) :=
          one_sub_ofReal (mul_nonneg hc₁_pos.le (pow_nonneg hε.1.le r)) hc₁ε
  have htsum := maxSurvival_tsum_le_of_step (P ε) w hK₁_pos hc₁_pos hc₁_le hε.1 hε1 hsurv_bound
  refine ⟨htsum, fun x => ?_⟩
  have hle : hittingTime (P ε) w x ≤ ∑' m, maxSurvival (P ε) w m := by
    rw [hittingTime_eq_tsum_survival]
    exact tsum_le_tsum fun m => le_sup (f := fun z : S => survival (P ε) w m z) (mem_univ x)
  exact ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum) hle

private theorem inBSurvival_tsum_le_of_step (P : MarkovChain S) (B : Set S)
    [DecidablePred (· ∈ B)] (w : S) {K₀ : ℕ} {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hinB : ∀ y ∈ B, inBSurvival P B w K₀ y ≤ ENNReal.ofReal (1 - c₀)) (x : S) :
    ∑' t, inBSurvival P B w t x ≤ ENNReal.ofReal (((K₀ + 1 : ℕ) : ℝ) / c₀) := by
  let K₀' := K₀ + 1
  have hK₀' : 1 ≤ K₀' := Nat.le_add_left 1 K₀
  let c := ENNReal.ofReal (1 - c₀)
  have hgeom (k r' : ℕ) : inBSurvival P B w (k * K₀' + r') x ≤ c ^ k := by
    induction k generalizing x with
    | zero =>
      simpa only [Nat.zero_mul, Nat.zero_add, pow_zero] using inBSurvival_le_one P B w r' x
    | succ k ih =>
      calc inBSurvival P B w ((k + 1) * K₀' + r') x
          = inBSurvival P B w ((k * K₀' + r') + K₀') x :=
            congrArg (inBSurvival P B w · x) (by ring)
        _ ≤ c * inBSurvival P B w (k * K₀' + r') x :=
            inBSurvival_add_le P B w
              (fun y hy => (inBSurvival_antitone P B w y (Nat.le_succ K₀)).trans (hinB y hy)) _ x
        _ ≤ c * c ^ k := mul_le_mul_right (ih x) _
        _ = c ^ (k + 1) := (pow_succ' c k).symm
  have hinv : (1 - c)⁻¹ = ENNReal.ofReal c₀⁻¹ := by
    dsimp only [c]
    rw [one_sub_ofReal (sub_nonneg.2 hc₀_le) (sub_le_self 1 hc₀_pos.le),
      sub_sub_cancel, ENNReal.ofReal_inv_of_pos hc₀_pos]
  refine (tsum_geometric_le_of_add_le hK₀' hgeom).trans_eq ?_
  rw [hinv, ← ENNReal.ofReal_natCast K₀', ← ENNReal.ofReal_mul (Nat.cast_nonneg K₀'),
    div_eq_mul_inv]

private theorem exists_inBSurvival_tsum_bound {P : ℝ → MarkovChain S} {cost : S → S → ℕ∞}
    (B : Set S) [DecidablePred (· ∈ B)] (w : S) {a₀ δ₀ : ℝ}
    (ha₀_pos : 0 < a₀) (ha₀_le : a₀ ≤ 1) (hδ₀_le : δ₀ ≤ 1)
    (hlow : ∀ ε ∈ Set.Ioo 0 δ₀, ∀ x y (k : ℕ), cost x y = k → a₀ * ε ^ k ≤ (P ε x y).toReal)
    (hbasin : ∀ y ∈ B, ∃ xs : List S, pathLast y xs = w ∧ pathResistance cost y xs = 0 ∧
      ∀ z ∈ xs, z ∈ B) :
    ∃ (K₀ : ℕ) (c₀ : ℝ), 0 < c₀ ∧ c₀ ≤ 1 ∧
      (∀ ε ∈ Set.Ioo 0 δ₀, ∀ y ∈ B, inBSurvival (P ε) B w K₀ y ≤ ENNReal.ofReal (1 - c₀)) ∧
      (∀ ε ∈ Set.Ioo 0 δ₀, ∀ x : S,
        ∑' t, inBSurvival (P ε) B w t x ≤ ENNReal.ofReal (((K₀ + 1 : ℕ) : ℝ) / c₀)) := by
  classical
  have hbasin_fn : ∀ y : S, ∃ ys : List S,
      (y ∈ B → pathLast y ys = w ∧ pathResistance cost y ys = 0 ∧ ∀ z ∈ ys, z ∈ B) := by
    intro y
    by_cases hy : y ∈ B
    · exact (hbasin y hy).imp fun _ h _ => h
    · exact ⟨[], fun h => absurd h hy⟩
  choose ys_basin hys_basin using hbasin_fn
  let K₀ : ℕ := Finset.univ.sup (fun y : S => if y ∈ B then (ys_basin y).length else 0)
  let c₀ : ℝ := a₀ ^ K₀
  have hc₀_pos : 0 < c₀ := pow_pos ha₀_pos K₀
  have hc₀_le : c₀ ≤ 1 := pow_le_one₀ ha₀_pos.le ha₀_le
  have hinB_bound (ε : ℝ) (hε : ε ∈ Set.Ioo 0 δ₀) (y : S) (hyB : y ∈ B) :
      inBSurvival (P ε) B w K₀ y ≤ ENNReal.ofReal (1 - c₀) := by
    have hε1 : ε ≤ 1 := hε.2.le.trans hδ₀_le
    obtain ⟨hlast, hres0, hmemB⟩ := hys_basin y hyB
    have hlen : (ys_basin y).length ≤ K₀ := by
      dsimp only [K₀]
      simpa only [hyB, ↓reduceIte] using
        le_sup (f := fun z : S => if z ∈ B then (ys_basin z).length else 0) (mem_univ y)
    have hprob := pathProb_ge_of_bounds (d := 0) ha₀_pos hε.1.le hε1 (hlow ε hε)
      (ys_basin y) hres0.le
    have hprob0 : ENNReal.ofReal (a₀ ^ (ys_basin y).length) ≤ pathProb (P ε) y (ys_basin y) := by
      simpa only [pow_zero, mul_one] using hprob
    have ha_pow : c₀ ≤ a₀ ^ (ys_basin y).length := pow_le_pow_of_le_one ha₀_pos.le ha₀_le hlen
    have hprob1 : ENNReal.ofReal c₀ ≤ pathProb (P ε) y (ys_basin y) :=
      (ENNReal.ofReal_le_ofReal ha_pow).trans hprob0
    have hadd := pathProb_add_inBSurvival_le_one (P ε) B w y (ys_basin y) hyB hmemB hlast
    have hne_prob : pathProb (P ε) y (ys_basin y) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pathProb_le_one (P ε) y (ys_basin y))
    have hsurv_anti : inBSurvival (P ε) B w K₀ y ≤ 1 - pathProb (P ε) y (ys_basin y) :=
      (inBSurvival_antitone (P ε) B w y hlen).trans (ENNReal.le_sub_of_add_le_left hne_prob hadd)
    calc inBSurvival (P ε) B w K₀ y ≤ 1 - pathProb (P ε) y (ys_basin y) := hsurv_anti
      _ ≤ 1 - ENNReal.ofReal c₀ := tsub_le_tsub_left hprob1 1
      _ = ENNReal.ofReal (1 - c₀) := one_sub_ofReal hc₀_pos.le hc₀_le
  exact ⟨K₀, c₀, hc₀_pos, hc₀_le, hinB_bound,
    fun ε hε x => inBSurvival_tsum_le_of_step (P ε) B w hc₀_pos hc₀_le (hinB_bound ε hε) x⟩

private theorem exit_mul_le_of_le_cost {P : MarkovChain S} {B : Set S} [DecidablePred (· ∈ B)]
    {w y : S} {b₀ C_exit ε : ℝ} (hb₀ : 0 ≤ b₀) (hC_exit : b₀ ≤ C_exit)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {R d : ℕ} (hRd : R ≤ d)
    (hP : P w y ≤ ENNReal.ofReal (b₀ * ε ^ d)) :
    P w y * ∑' j, firstExit P B w j y ≤ ENNReal.ofReal (C_exit * ε ^ R) := by
  calc P w y * ∑' j, firstExit P B w j y
      ≤ P w y * 1 := by
        gcongr
        rw [tsum_firstExit_eq_iSup]
        exact iSup_le fun t => exitPartialSum_le_one P B w t y
    _ = P w y := mul_one _
    _ ≤ ENNReal.ofReal (b₀ * ε ^ d) := hP
    _ ≤ ENNReal.ofReal (C_exit * ε ^ R) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : b₀ * ε ^ d ≤ b₀ * ε ^ R :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 hε1 hRd) hb₀
        exact h1.trans (mul_le_mul_of_nonneg_right hC_exit (pow_nonneg hε0 R))

private theorem step_mul_firstExit_tsum_le (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (cost : S → S → ℕ∞) (w y : S) {b₀ ε : ℝ} (hb₀ : 0 ≤ b₀) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hstep : ∀ y' : S, (cost w y' = ⊤ → P w y' = 0) ∧
      (∀ k : ℕ, cost w y' = k → P w y' ≤ ENNReal.ofReal (b₀ * ε ^ k)))
    (R : ℕ) (hR_le : (R : ℕ∞) ≤ radius cost B w) (M_fn : ℕ → ℝ) (hM_pos : ∀ d, 0 < M_fn d)
    (hM_exit : ∀ d, ∀ z ∈ B, (d : ℕ∞) ≤ radius cost B z →
      ∀ t, exitPartialSum P B w t z ≤ ENNReal.ofReal (M_fn d * ε ^ d)) :
    P w y * ∑' j, firstExit P B w j y ≤
      ENNReal.ofReal (b₀ * (1 + ∑ d ∈ range (R + 1), M_fn d) * ε ^ R) := by
  let C_exit : ℝ := b₀ * (1 + ∑ d ∈ range (R + 1), M_fn d)
  have hsum_M : 0 ≤ ∑ d ∈ range (R + 1), M_fn d := sum_nonneg fun d _ => (hM_pos d).le
  have hb₀_le_exit : b₀ ≤ C_exit := by nlinarith
  rcases eq_or_ne (cost w y) ⊤ with htop | hne
  · simp [(hstep y).1 htop]
  · let d := (cost w y).toNat
    have hd : cost w y = d := (ENat.natCast_toNat hne).symm
    by_cases hyB : y ∈ B
    · by_cases hRd : R ≤ d
      · exact exit_mul_le_of_le_cost hb₀ hb₀_le_exit hε0 hε1 hRd ((hstep y).2 d hd)
      · have hyR : ((R - d : ℕ) : ℕ∞) ≤ radius cost B y := by
          have htri := radius_le_cost_add_radius cost B w y
          rw [hd] at htri
          have hadd : ((d : ℕ∞) + ((R - d : ℕ) : ℕ∞)) ≤ d + radius cost B y := by
            have hR_eq : (R : ℕ∞) = d + ((R - d : ℕ) : ℕ∞) := by
              norm_cast
              omega
            rw [← hR_eq]
            exact hR_le.trans htri
          exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top d)).mp hadd
        have hexit_y : ∑' j, firstExit P B w j y ≤
            ENNReal.ofReal (M_fn (R - d) * ε ^ (R - d)) := by
          rw [tsum_firstExit_eq_iSup]
          exact iSup_le fun t => hM_exit (R - d) y hyB hyR t
        have hM_le : M_fn (R - d) ≤ 1 + ∑ d' ∈ range (R + 1), M_fn d' := by
          have hmem : R - d ∈ range (R + 1) := mem_range.2 (Nat.sub_lt_succ R d)
          have h1 := single_le_sum (f := fun d' => M_fn d') (fun d' _ => (hM_pos d').le) hmem
          linarith
        have hpowR : ε ^ d * ε ^ (R - d) = ε ^ R := by
          have hsumR : d + (R - d) = R := by omega
          rw [← pow_add, hsumR]
        calc P w y * ∑' j, firstExit P B w j y
            ≤ ENNReal.ofReal (b₀ * ε ^ d) * ENNReal.ofReal (M_fn (R - d) * ε ^ (R - d)) :=
              mul_le_mul' ((hstep y).2 d hd) hexit_y
          _ = ENNReal.ofReal ((b₀ * M_fn (R - d)) * ε ^ R) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg hb₀ (pow_nonneg hε0 d))]
              congr 1
              calc (b₀ * ε ^ d) * (M_fn (R - d) * ε ^ (R - d))
                  = (b₀ * M_fn (R - d)) * (ε ^ d * ε ^ (R - d)) := by ring
                _ = (b₀ * M_fn (R - d)) * ε ^ R := by rw [hpowR]
          _ ≤ ENNReal.ofReal (C_exit * ε ^ R) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hM_le hb₀) (pow_nonneg hε0 R))
    · have hRd : R ≤ d := ENat.natCast_le_natCast.mp
        (hR_le.trans ((radius_le_cost_of_notMem hyB).trans_eq hd))
      exact exit_mul_le_of_le_cost hb₀ hb₀_le_exit hε0 hε1 hRd ((hstep y).2 d hd)

private theorem step_mul_hittingTime_le (P : MarkovChain S) (B : Set S) [DecidablePred (· ∈ B)]
    (cost : S → S → ℕ∞) (w y : S) {b₀ ε C_inB C_hit : ℝ} {r : ℕ}
    (hb₀ : 0 ≤ b₀) (hε_pos : 0 < ε) (hε1 : ε ≤ 1) (hC_inB : 0 ≤ C_inB) (hC_hit : 0 ≤ C_hit)
    (hstep : ∀ y' : S, (cost w y' = ⊤ → P w y' = 0) ∧
      (∀ k : ℕ, cost w y' = k → P w y' ≤ ENNReal.ofReal (b₀ * ε ^ k)))
    (hcost_ne0 : ∀ y' ≠ w, cost w y' ≠ 0)
    (hinB_tsum : ∀ y' : S, ∑' t, inBSurvival P B w t y' ≤ ENNReal.ofReal C_inB)
    (hmaxSurv : ∑' m, maxSurvival P w m ≤ ENNReal.ofReal (C_hit / ε ^ r))
    (hR_le : ((r + 1 : ℕ) : ℕ∞) ≤ radius cost B w) (M_fn : ℕ → ℝ) (hM_pos : ∀ d, 0 < M_fn d)
    (hM_exit : ∀ d, ∀ z ∈ B, (d : ℕ∞) ≤ radius cost B z →
      ∀ t, exitPartialSum P B w t z ≤ ENNReal.ofReal (M_fn d * ε ^ d)) :
    let C_exit := b₀ * (1 + ∑ d ∈ range (r + 2), M_fn d)
    P w y * hittingTime P w y ≤ ENNReal.ofReal ((b₀ * C_inB + C_exit * C_hit) * ε) := by
  intro C_exit
  have hsum_M : 0 ≤ ∑ d ∈ range (r + 2), M_fn d := sum_nonneg fun d _ => (hM_pos d).le
  have hC_exit : 0 ≤ C_exit := mul_nonneg hb₀ (add_nonneg zero_le_one hsum_M)
  rcases eq_or_ne y w with rfl | hyw
  · simp [hittingTime_self]
  · have hP_eps : P w y ≤ ENNReal.ofReal (b₀ * ε) := by
      rcases eq_or_ne (cost w y) ⊤ with htop | hne
      · simp [(hstep y).1 htop]
      · let d := (cost w y).toNat
        have hd : cost w y = d := (ENat.natCast_toNat hne).symm
        have hd1 : 1 ≤ d := by
          have : d ≠ 0 := fun h0 => hcost_ne0 y hyw (by rw [hd, h0, Nat.cast_zero])
          omega
        calc P w y ≤ ENNReal.ofReal (b₀ * ε ^ d) := (hstep y).2 d hd
          _ ≤ ENNReal.ofReal (b₀ * ε ^ 1) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one hε_pos.le hε1 hd1) hb₀)
          _ = ENNReal.ofReal (b₀ * ε) := by rw [pow_one]
    have hP_inB : P w y * ∑' t, inBSurvival P B w t y ≤ ENNReal.ofReal ((b₀ * C_inB) * ε) := by
      calc P w y * ∑' t, inBSurvival P B w t y
          ≤ ENNReal.ofReal (b₀ * ε) * ENNReal.ofReal C_inB := mul_le_mul' hP_eps (hinB_tsum y)
        _ = ENNReal.ofReal ((b₀ * C_inB) * ε) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hb₀ hε_pos.le)]
            congr 1
            ring
    have hP_exit : P w y * ∑' j, firstExit P B w j y ≤ ENNReal.ofReal (C_exit * ε ^ (r + 1)) :=
      step_mul_firstExit_tsum_le P B cost w y hb₀ hε_pos.le hε1 hstep (r + 1) hR_le M_fn hM_pos
        hM_exit
    have hP_hit : (P w y * ∑' j, firstExit P B w j y) * ∑' m, maxSurvival P w m ≤
        ENNReal.ofReal ((C_exit * C_hit) * ε) := by
      calc (P w y * ∑' j, firstExit P B w j y) * ∑' m, maxSurvival P w m
          ≤ ENNReal.ofReal (C_exit * ε ^ (r + 1)) * ENNReal.ofReal (C_hit / ε ^ r) :=
            mul_le_mul' hP_exit hmaxSurv
        _ = ENNReal.ofReal ((C_exit * C_hit) * ε) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hC_exit (pow_nonneg hε_pos.le (r + 1)))]
            congr 1
            have hεr : ε ^ r ≠ 0 := (pow_pos hε_pos r).ne'
            rw [pow_succ]
            field_simp [hεr]
    calc P w y * hittingTime P w y
        ≤ P w y * ((∑' t, inBSurvival P B w t y) +
            (∑' j, firstExit P B w j y) * ∑' m, maxSurvival P w m) :=
          mul_le_mul_right (hittingTime_le_inBTime_add_exit_mul P B w y) _
      _ = P w y * ∑' t, inBSurvival P B w t y +
            (P w y * ∑' j, firstExit P B w j y) * ∑' m, maxSurvival P w m := by
          rw [mul_add, mul_assoc]
      _ ≤ ENNReal.ofReal ((b₀ * C_inB) * ε) + ENNReal.ofReal ((C_exit * C_hit) * ε) :=
          add_le_add hP_inB hP_hit
      _ = ENNReal.ofReal ((b₀ * C_inB + C_exit * C_hit) * ε) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hb₀ hC_inB) hε_pos.le)
            (mul_nonneg (mul_nonneg hC_exit hC_hit) hε_pos.le)]
          congr 1
          ring

private theorem stationary_lower_of_returnTime_bound (P : MarkovChain S) (π : PMF S)
    (hstat : P.IsStationary π) (w : S) (hhit : ∀ x : S, hittingTime P w x ≠ ⊤)
    {C_ret ε : ℝ} (hC_ret : 0 ≤ C_ret) (hε : 0 ≤ ε)
    (hret : returnTime P w ≤ 1 + ENNReal.ofReal (C_ret * ε)) :
    (1 + C_ret * ε)⁻¹ ≤ (π w).toReal := by
  have hkac := hstat.mul_returnTime_eq_one w fun x _ => hhit x
  have hret_ge : 1 ≤ returnTime P w := by
    rw [returnTime_eq]
    exact le_self_add
  have hret_ne_top : returnTime P w ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩) hret
  have hmul_toReal : (π w).toReal * (returnTime P w).toReal = 1 := by
    rw [← ENNReal.toReal_mul, hkac, ENNReal.toReal_one]
  have hret_toReal_ge : 1 ≤ (returnTime P w).toReal := by
    simpa using ENNReal.toReal_mono hret_ne_top hret_ge
  have hret_toReal_le : (returnTime P w).toReal ≤ 1 + C_ret * ε := by
    have h1 : returnTime P w ≤ ENNReal.ofReal (1 + C_ret * ε) := by
      simpa [ENNReal.ofReal_add zero_le_one (mul_nonneg hC_ret hε)] using hret
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg zero_le_one (mul_nonneg hC_ret hε)) h1
  have hpos_ret : 0 < (returnTime P w).toReal := by linarith
  have hpi_eq : (π w).toReal = ((returnTime P w).toReal)⁻¹ := eq_inv_of_mul_eq_one_left hmul_toReal
  rw [hpi_eq]
  exact inv_anti₀ hpos_ret hret_toReal_le

private theorem returnTime_le_of_step_mul_hittingTime (P : MarkovChain S) (w : S) {C_ret c ε : ℝ}
    (hc_eq : C_ret = (Fintype.card S : ℝ) * c)
    (hterm : ∀ y : S, P w y * hittingTime P w y ≤ ENNReal.ofReal (c * ε)) :
    returnTime P w ≤ 1 + ENNReal.ofReal (C_ret * ε) := by
  rw [returnTime_eq]
  calc 1 + ∑ y : S, P w y * hittingTime P w y
      ≤ 1 + ∑ _y : S, ENNReal.ofReal (c * ε) :=
        add_le_add_right (sum_le_sum fun y _ => hterm y) 1
    _ = 1 + ENNReal.ofReal (C_ret * ε) := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast (Fintype.card S),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hc_eq]
        congr 2
        ring

end Helpers

private theorem tendsto_inv_one_add_mul (C : ℝ) :
    Tendsto (fun ε => (1 + C * ε)⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun ε : ℝ => 1 + C * ε) (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hid)
  simpa using h1.inv₀ one_ne_zero

/-- **Ellison's Radius–Coradius Theorem (limiting mass `1`)** ([Ellison2000]):
if `P ε` is a regular perturbation of `P0` with resistance `cost`, `w` is `P0`-absorbing, every
state in a set `B ∋ w` reaches `w` along a zero-resistance path inside `B`, and
`coradius cost w < radius cost B w`, then for any family `π ε` eventually stationary for `P ε`,
`(π ε w).toReal → 1` as `ε → 0⁺`. -/
theorem tendsto_stationary_one_of_coradius_lt_radius {S : Type*} [Finite S]
    {P : ℝ → MarkovChain S} {P0 : MarkovChain S} {cost : S → S → ℕ∞}
    (hreg : IsRegularPerturbation P P0 cost) {π : ℝ → PMF S}
    (hstat : ∀ᶠ ε in 𝓝[>] 0, (P ε).IsStationary (π ε)) {w : S} {B : Set S} (hwB : w ∈ B)
    (habs : ∀ y ≠ w, P0 w y = 0)
    (hbasin : ∀ y ∈ B, ∃ xs : List S, pathLast y xs = w ∧ pathResistance cost y xs = 0 ∧
      ∀ z ∈ xs, z ∈ B)
    (hlt : coradius cost w < radius cost B w) :
    Tendsto (fun ε => (π ε w).toReal) (𝓝[>] 0) (𝓝 1) := by
  classical
  have := Fintype.ofFinite S
  have : Nonempty S := ⟨w⟩
  obtain ⟨a₀, b₀, δ₀, ha₀_pos, ha₀_le, hb₀_ge, hδ₀_pos, hδ₀_le, hbounds⟩ :=
    exists_regular_bounds hreg
  have hb₀_nonneg : 0 ≤ b₀ := le_trans zero_le_one hb₀_ge
  have hlow (ε : ℝ) (hε : ε ∈ Set.Ioo 0 δ₀) (x y : S) (k : ℕ) (hk : cost x y = k) :
      a₀ * ε ^ k ≤ (P ε x y).toReal := ((hbounds ε hε x y).2 k hk).1
  have hstep_le (ε : ℝ) (hε : ε ∈ Set.Ioo 0 δ₀) (x y : S) :
      (cost x y = ⊤ → P ε x y = 0) ∧
        (∀ k : ℕ, cost x y = k → P ε x y ≤ ENNReal.ofReal (b₀ * ε ^ k)) := by
    refine ⟨(hbounds ε hε x y).1, fun k hk => ?_⟩
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (P ε x) y)]
    exact ENNReal.ofReal_le_ofReal ((hbounds ε hε x y).2 k hk).2
  have hcor_ne_top : coradius cost w ≠ ⊤ := lt_top_iff_ne_top.1 (hlt.trans_le le_top)
  let r : ℕ := (coradius cost w).toNat
  have hr : coradius cost w = r := (ENat.natCast_toNat hcor_ne_top).symm
  have hR_le : ((r + 1 : ℕ) : ℕ∞) ≤ radius cost B w :=
    ENat.natCast_add_one_le_iff.2 (hr ▸ hlt)
  obtain ⟨C_hit, hC_hit_pos, hmaxSurv_tsum⟩ :=
    exists_maxSurvival_tsum_bound w ha₀_pos ha₀_le hδ₀_le hlow hr.le
  obtain ⟨K₀, c₀, hc₀_pos, hc₀_le, hinB_bound, hinB_tsum⟩ :=
    exists_inBSurvival_tsum_bound B w ha₀_pos ha₀_le hδ₀_le hlow hbasin
  choose M_fn hM_fn using exists_exitPartialSum_bound B w hwB hb₀_nonneg hδ₀_le hstep_le hc₀_pos
    hc₀_le hinB_bound
  let C_inB : ℝ := ((K₀ + 1 : ℕ) : ℝ) / c₀
  let C_exit : ℝ := b₀ * (1 + ∑ d ∈ range (r + 2), M_fn d)
  let C_ret : ℝ := (Fintype.card S : ℝ) * (b₀ * C_inB + C_exit * C_hit)
  have hC_inB_nonneg : 0 ≤ C_inB := div_nonneg (Nat.cast_nonneg _) hc₀_pos.le
  have hsum_M : 0 ≤ ∑ d ∈ range (r + 2), M_fn d := sum_nonneg fun d _ => (hM_fn d).1.le
  have hC_exit_nonneg : 0 ≤ C_exit := mul_nonneg hb₀_nonneg (add_nonneg zero_le_one hsum_M)
  have hC_ret_nonneg : 0 ≤ C_ret := mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (mul_nonneg hb₀_nonneg hC_inB_nonneg)
      (mul_nonneg hC_exit_nonneg hC_hit_pos.le))
  have hIoo : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Set.Ioo 0 δ₀ :=
    (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset zero_lt_one).mpr
      ⟨δ₀, ⟨hδ₀_pos, hδ₀_le⟩, Set.Subset.rfl⟩
  have hpi_bounds : ∀ᶠ ε in 𝓝[>] 0,
      (1 + C_ret * ε)⁻¹ ≤ (π ε w).toReal ∧ (π ε w).toReal ≤ 1 := by
    filter_upwards [hstat, hIoo] with ε hπ_stat hε
    have hε1 : ε ≤ 1 := hε.2.le.trans hδ₀_le
    have hcost_ne0 : ∀ y' ≠ w, cost w y' ≠ 0 :=
      fun y' hyw h0 => (hreg.cost_zero_iff w y').1 h0 (habs y' hyw)
    have hterm_ret (y : S) : (P ε) w y * hittingTime (P ε) w y ≤
        ENNReal.ofReal ((b₀ * C_inB + C_exit * C_hit) * ε) :=
      step_mul_hittingTime_le (P ε) B cost w y hb₀_nonneg hε.1 hε1 hC_inB_nonneg hC_hit_pos.le
        (hstep_le ε hε w) hcost_ne0 (hinB_tsum ε hε) (hmaxSurv_tsum ε hε).1 hR_le M_fn
        (fun d => (hM_fn d).1) (fun d => (hM_fn d).2 ε hε)
    have hret : returnTime (P ε) w ≤ 1 + ENNReal.ofReal (C_ret * ε) :=
      returnTime_le_of_step_mul_hittingTime (P ε) w rfl hterm_ret
    exact ⟨stationary_lower_of_returnTime_bound (P ε) (π ε) hπ_stat w (hmaxSurv_tsum ε hε).2
      hC_ret_nonneg hε.1.le hret, Cslib.Probability.PMF.toReal_apply_le_one (π ε) w⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_inv_one_add_mul C_ret)
    tendsto_const_nhds (hpi_bounds.mono fun _ h => h.1) (hpi_bounds.mono fun _ h => h.2)

/-- Under the hypotheses of `tendsto_stationary_one_of_coradius_lt_radius`, every state `x ≠ w`
has vanishing stationary mass as `ε → 0⁺`. -/
theorem tendsto_stationary_zero_of_ne {S : Type*} [Finite S]
    {P : ℝ → MarkovChain S} {P0 : MarkovChain S} {cost : S → S → ℕ∞}
    (hreg : IsRegularPerturbation P P0 cost) {π : ℝ → PMF S}
    (hstat : ∀ᶠ ε in 𝓝[>] 0, (P ε).IsStationary (π ε)) {w : S} {B : Set S} (hwB : w ∈ B)
    (habs : ∀ y ≠ w, P0 w y = 0)
    (hbasin : ∀ y ∈ B, ∃ xs : List S, pathLast y xs = w ∧ pathResistance cost y xs = 0 ∧
      ∀ z ∈ xs, z ∈ B)
    (hlt : coradius cost w < radius cost B w) {x : S} (hxw : x ≠ w) :
    Tendsto (fun ε => (π ε x).toReal) (𝓝[>] 0) (𝓝 0) := by
  classical
  have := Fintype.ofFinite S
  have hone := tendsto_stationary_one_of_coradius_lt_radius hreg hstat hwB habs hbasin hlt
  have hupper : Tendsto (fun ε => 1 - (π ε w).toReal) (𝓝[>] 0) (𝓝 0) := by
    have hsub : Tendsto (fun ε => 1 - (π ε w).toReal) (𝓝[>] 0) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hone
    rw [sub_self] at hsub
    exact hsub
  have hle (ε : ℝ) : (π ε x).toReal ≤ 1 - (π ε w).toReal := by
    have hsum : (π ε x).toReal + (π ε w).toReal ≤ ∑ z : S, (π ε z).toReal := by
      rw [← add_sum_erase _ _ (mem_univ x)]
      have hmem : w ∈ univ.erase x := mem_erase.2 ⟨hxw.symm, mem_univ w⟩
      have h2 := single_le_sum (f := fun z : S => (π ε z).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) hmem
      linarith
    have h1 := Cslib.Probability.PMF.sum_toReal (π ε)
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => ENNReal.toReal_nonneg) hle

/-- Under the hypotheses of **Ellison's Radius–Coradius Theorem**, `w` is stochastically stable. -/
theorem stochasticallyStable_of_coradius_lt_radius {S : Type*} [Finite S]
    {P : ℝ → MarkovChain S} {P0 : MarkovChain S} {cost : S → S → ℕ∞}
    (hreg : IsRegularPerturbation P P0 cost) {π : ℝ → PMF S}
    (hstat : ∀ᶠ ε in 𝓝[>] 0, (P ε).IsStationary (π ε)) {w : S} {B : Set S} (hwB : w ∈ B)
    (habs : ∀ y ≠ w, P0 w y = 0)
    (hbasin : ∀ y ∈ B, ∃ xs : List S, pathLast y xs = w ∧ pathResistance cost y xs = 0 ∧
      ∀ z ∈ xs, z ∈ B)
    (hlt : coradius cost w < radius cost B w) :
    IsStochasticallyStable π w :=
  ⟨1, one_pos, tendsto_stationary_one_of_coradius_lt_radius hreg hstat hwB habs hbasin hlt⟩

/-- **Unique stochastic stability** ([Ellison2000]): under the Radius–Coradius
hypotheses for `w`, `w` is the unique stochastically stable state. -/
theorem isStochasticallyStable_iff_eq_of_coradius_lt_radius {S : Type*} [Finite S]
    {P : ℝ → MarkovChain S} {P0 : MarkovChain S} {cost : S → S → ℕ∞}
    (hreg : IsRegularPerturbation P P0 cost) {π : ℝ → PMF S}
    (hstat : ∀ᶠ ε in 𝓝[>] 0, (P ε).IsStationary (π ε)) {w : S} {B : Set S} (hwB : w ∈ B)
    (habs : ∀ y ≠ w, P0 w y = 0)
    (hbasin : ∀ y ∈ B, ∃ xs : List S, pathLast y xs = w ∧ pathResistance cost y xs = 0 ∧
      ∀ z ∈ xs, z ∈ B)
    (hlt : coradius cost w < radius cost B w) (x : S) :
    IsStochasticallyStable π x ↔ x = w := by
  refine ⟨fun hx => ?_, fun hxw => hxw ▸ stochasticallyStable_of_coradius_lt_radius
    hreg hstat hwB habs hbasin hlt⟩
  by_contra hne
  exact hx.not_tendsto_zero (tendsto_stationary_zero_of_ne hreg hstat hwB habs hbasin hlt hne)

end RadiusCoradius

end Cslib.Probability.MarkovChain
