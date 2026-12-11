/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: submitted #1070 @833a3b94f940982cc7374c5d76fe6558b031accc

public import CslibFrontier.Crypto.Game
import CslibFrontier.Probability.PMF

/-!
# Polynomially many semantic game hops

The concrete hybrid inequality adds the advantages of adjacent games. The asymptotic theorem
requires a single negligible bound that works for every hop at each security parameter. Merely
assuming negligibility separately for each fixed hop does not suffice when the number of hops
grows with the parameter. The common bound may depend on the distinguisher.

The signed telescoping identities are stated over the reals, where subtraction is exact; the
advantage bounds that follow from them are stated in the nonnegative reals.

## Main definitions

* `Game.hybridFamily`: the `k`-th hybrid between two (possibly dependent) families.

## Main results

* `Game.advantage_hybrid_average`: exact loss for a uniformly sampled, padded hybrid hop.
* `Game.advantage_hybrid_le_sum`: the endpoint advantage is bounded by adjacent advantages.
* `Game.advantage_coord_hybrid_le`: coordinate-wise hybrid telescope bound `m * ε`.
* `Game.advantage_four_le`: four-game triangle inequality across a middle game pair.
* `Game.Indistinguishable.hybrid`: polynomially many hops preserve indistinguishability.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 9.3.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped NNReal

/-- A uniformly selected experiment succeeds with the average of its success probabilities. -/
theorem succProbability_uniform {α : Type*} [Fintype α] [Nonempty α] (games : α → Game) :
    succProbability ((PMF.uniformOfFintype α).bind games) =
      (∑ a, succProbability (games a)) / Fintype.card α := by
  apply NNReal.eq
  simp only [succProbability, ENNReal.coe_toNNReal_eq_toReal, Probability.PMF.bind_apply_toReal]
  simp [ENNReal.coe_toNNReal_eq_toReal, inv_mul_eq_div, Finset.sum_div]

/-- Randomly choosing an adjacent hybrid telescopes signed gaps.
Unused indices run the same rejecting game on both sides. This gives one reduction for every
security parameter, with loss `capacity`, without selecting a parameter-dependent best hop. -/
theorem succProbability_hybrid_average (games : ℕ → Game) (hops capacity : ℕ) [NeZero capacity]
    (hle : hops ≤ capacity) :
    (succProbability (games 0) : ℝ) - succProbability (games hops) = (capacity : ℝ) *
      (succProbability
        ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun i => if i.val < hops then games i.val else PMF.pure false)) - succProbability
        ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun i => if i.val < hops then games (i.val + 1) else PMF.pure false))) := by
  have hsum : (∑ i : Fin capacity, if i.val < hops then
      (succProbability (games i.val) : ℝ) - succProbability (games (i.val + 1)) else 0) =
      (succProbability (games 0) : ℝ) - succProbability (games hops) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < hops then
      (succProbability (games i) : ℝ) - succProbability (games (i + 1)) else 0),
      ← Finset.sum_range_sub' (fun i => (succProbability (games i) : ℝ)),
      ← Finset.sum_range_add_sum_Ico _ hle]
    simp +contextual [Finset.sum_ite_of_true, Finset.sum_ite_of_false]
  have hdiff (i : Fin capacity) :
      (succProbability (if i.val < hops then games i.val else PMF.pure false) : ℝ) -
        succProbability (if i.val < hops then games (i.val + 1) else PMF.pure false) =
      if i.val < hops then
        (succProbability (games i.val) : ℝ) - succProbability (games (i.val + 1)) else 0 := by
    split_ifs <;> simp [succProbability]
  have hcapacity : (capacity : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne capacity
  rw [succProbability_uniform, succProbability_uniform]
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin, ← sub_div,
    ← Finset.sum_sub_distrib, hdiff, hsum, mul_div_cancel₀ _ hcapacity]

/-- Averaging adjacent hybrids also preserves distinguishing advantage, with the
sampling-range loss and no parameter-dependent choice of the best hop. -/
theorem advantage_hybrid_average (games : ℕ → Game) (hops capacity : ℕ) [NeZero capacity]
    (hle : hops ≤ capacity) :
    advantage (games 0) (games hops) = capacity *
      advantage
        ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun i => if i.val < hops then games i.val else PMF.pure false))
        ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun i => if i.val < hops then games (i.val + 1) else PMF.pure false)) := by
  apply NNReal.eq
  rw [NNReal.coe_mul, coe_advantage, coe_advantage, NNReal.coe_natCast,
    succProbability_hybrid_average games hops capacity hle, abs_mul, Nat.abs_cast]

/-- Local reductions with a common signed loss combine into one uniformly selected reduction.
The proof needs no choice of a best hop depending on the security parameter. -/
theorem succProbability_hybrid_reduction (games game1 game2 : ℕ → Game)
    (hops capacity : ℕ) [NeZero capacity] (hle : hops ≤ capacity) (loss : ℝ)
    (hstep : ∀ i < hops, (succProbability (games i) : ℝ) - succProbability (games (i + 1)) =
      loss * (succProbability (game1 i) - succProbability (game2 i))) :
    (succProbability (games 0) : ℝ) - succProbability (games hops) = (capacity : ℝ) * loss *
      (succProbability ((PMF.uniformOfFintype (Fin capacity)).bind
        (fun i => if i.val < hops then game1 i.val else PMF.pure false)) -
      succProbability ((PMF.uniformOfFintype (Fin capacity)).bind
        (fun i => if i.val < hops then game2 i.val else PMF.pure false))) := by
  have hterm (i : Fin capacity) :
      (succProbability (if i.val < hops then games i.val else PMF.pure false) : ℝ) -
        succProbability (if i.val < hops then games (i.val + 1) else PMF.pure false) =
      loss * (succProbability (if i.val < hops then game1 i.val else PMF.pure false) -
        succProbability (if i.val < hops then game2 i.val else PMF.pure false)) := by
    split_ifs with hi
    · exact hstep i.val hi
    · simp [succProbability]
  rw [succProbability_hybrid_average games hops capacity hle]
  simp only [succProbability_uniform, NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast,
    Fintype.card_fin, ← sub_div, ← Finset.sum_sub_distrib, hterm, ← Finset.mul_sum]
  ring

/-- The advantage between the endpoints is at most the sum of all adjacent advantages. -/
theorem advantage_hybrid_le_sum (games : ℕ → Game) (hops : ℕ) :
    advantage (games 0) (games hops) ≤
      ∑ i ∈ Finset.range hops, advantage (games i) (games (i + 1)) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  simpa only [advantage, coe_nnDist] using
    dist_le_range_sum_dist (fun i => succProbability (games i)) hops

/-- A common bound on each hop gives the usual linear loss in the number of hops. -/
theorem advantage_hybrid_le (games : ℕ → Game) (hops : ℕ) (ε : ℝ≥0)
    (hstep : ∀ i < hops, advantage (games i) (games (i + 1)) ≤ ε) :
    advantage (games 0) (games hops) ≤ hops * ε :=
  (advantage_hybrid_le_sum games hops).trans <| by
    simpa using Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)

/-- The `k`-th hybrid between two (possibly dependent) coordinate families: coordinates below `k`
take `ideal` and the others take `real`. -/
@[expose] def hybridFamily {m : ℕ} {β : Fin m → Type*} (real ideal : (j : Fin m) → β j)
    (k : ℕ) : (j : Fin m) → β j :=
  fun j => if j.val < k then ideal j else real j

@[simp] theorem hybridFamily_zero {m : ℕ} {β : Fin m → Type*} (real ideal : (j : Fin m) → β j) :
    hybridFamily real ideal 0 = real :=
  funext fun _ => ite_eq_right (Nat.not_lt_zero _)

@[simp] theorem hybridFamily_self {m : ℕ} {β : Fin m → Type*} (real ideal : (j : Fin m) → β j) :
    hybridFamily real ideal m = ideal :=
  funext fun j => ite_eq_left j.isLt

/-- Updating slot `j₀` of the `j₀`-th hybrid back to `real j₀` leaves it unchanged. -/
theorem update_hybridFamily_real {m : ℕ} {β : Fin m → Type*}
    (real ideal : (j : Fin m) → β j) (j₀ : Fin m) :
    Function.update (hybridFamily real ideal j₀.val) j₀ (real j₀) =
      hybridFamily real ideal j₀.val := by
  funext j
  rcases eq_or_ne j j₀ with rfl | h
  · simp [hybridFamily]
  · rw [Function.update_of_ne h]

/-- Updating slot `j₀` of the `j₀`-th hybrid to `ideal j₀` advances it to the `(j₀ + 1)`-th
hybrid. -/
theorem update_hybridFamily_ideal {m : ℕ} {β : Fin m → Type*}
    (real ideal : (j : Fin m) → β j) (j₀ : Fin m) :
    Function.update (hybridFamily real ideal j₀.val) j₀ (ideal j₀) =
      hybridFamily real ideal (j₀.val + 1) := by
  funext j
  rcases eq_or_ne j j₀ with rfl | h
  · simp [hybridFamily]
  · have hv : j.val ≠ j₀.val := Fin.val_ne_of_ne h
    rw [Function.update_of_ne h]
    simp only [hybridFamily]
    split_ifs <;> first | rfl | omega

/-- Coordinate-wise hybrid telescope: if `run : (Fin m → PMF R) → Game` factors at every
coordinate `j₀` through a residual `g : R → Game`, and switching `d₁` to `d₂` under every `g` costs
advantage at most `ε`, then switching `d₁` to `d₂` across all `m` coordinates costs at most
`m * ε`. -/
theorem advantage_coord_hybrid_le {R : Type*} {m : ℕ}
    (run : (Fin m → PMF R) → Game) (d₁ d₂ : PMF R) (ε : ℝ≥0)
    (hpresample : ∀ (j₀ : Fin m) (ds : Fin m → PMF R),
      ∃ g : R → Game, ∀ d : PMF R, run (Function.update ds j₀ d) = d.bind g)
    (hstep : ∀ g : R → Game, advantage (d₁.bind g) (d₂.bind g) ≤ ε) :
    advantage (run (fun _ => d₁)) (run (fun _ => d₂)) ≤ m * ε := by
  let games (k : ℕ) : Game := run (hybridFamily (fun _ => d₁) (fun _ => d₂) k)
  have h := advantage_hybrid_le games m ε fun k hk => by
    let j₀ : Fin m := ⟨k, hk⟩
    obtain ⟨g, hg⟩ := hpresample j₀ (hybridFamily (fun _ => d₁) (fun _ => d₂) j₀.val)
    have hL : games k = d₁.bind g := by
      have h1 := hg d₁
      rw [update_hybridFamily_real (fun _ => d₁) (fun _ => d₂) j₀] at h1
      exact h1
    have hR : games (k + 1) = d₂.bind g := by
      have h2 := hg d₂
      rw [update_hybridFamily_ideal (fun _ => d₁) (fun _ => d₂) j₀] at h2
      exact h2
    rw [hL, hR]
    exact hstep g
  simpa only [games, hybridFamily_zero, hybridFamily_self] using h

/-- Polynomially many hops with a common negligible bound have negligible total advantage. -/
theorem negligible_hybrid {games : ℕ → ℕ → Game} {hops : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hpoly : PolynomiallyBounded hops) (hε : Negligible ε)
    (hstep : ∀ n i, i < hops n → advantage (games n i) (games n (i + 1)) ≤ ε n) :
    Negligible (fun n => advantage (games n 0) (games n (hops n))) :=
  negligible_of_le (hε.polynomiallyBounded_mul hpoly) fun n =>
    advantage_hybrid_le _ _ _ (hstep n)

/-- A hybrid argument with a common hop bound for each admissible adversary. -/
theorem Indistinguishable.hybrid {Adversary : Type*} {games : Adversary → ℕ → ℕ → Game}
    {Admissible : Adversary → Prop} {hops : ℕ → ℕ} (hpoly : PolynomiallyBounded hops)
    (hstep : ∀ adversary, Admissible adversary →
      ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n i, i < hops n →
        advantage (games adversary n i) (games adversary n (i + 1)) ≤ ε n) :
    Indistinguishable (fun adversary n => games adversary n 0)
      (fun adversary n => games adversary n (hops n)) Admissible := by
  intro adversary ha
  obtain ⟨ε, hε, hstep⟩ := hstep adversary ha
  exact negligible_hybrid hpoly hε hstep

/-- Four-game triangle inequality bounding `advantage (g₀ false) (g₀ true)` via a middle game pair
`(g₁ false, g₁ true)`. -/
theorem advantage_four_le (g₀ g₁ : Bool → Game) {ε₀ εsim ε₁ : ℝ}
    (h₀ : (advantage (g₀ false) (g₁ false) : ℝ) ≤ ε₀)
    (hsim : (advantage (g₁ false) (g₁ true) : ℝ) ≤ εsim)
    (h₁ : (advantage (g₀ true) (g₁ true) : ℝ) ≤ ε₁) :
    (advantage (g₀ false) (g₀ true) : ℝ) ≤ ε₀ + εsim + ε₁ := by
  have htri : (advantage (g₀ false) (g₀ true) : ℝ) ≤
      advantage (g₀ false) (g₁ false) +
        advantage (g₁ false) (g₁ true) +
        advantage (g₀ true) (g₁ true) := by
    rw [advantage_comm (g₀ true)]
    have h := (advantage_triangle (g₀ false) (g₁ false) (g₀ true)).trans
      (add_le_add le_rfl (advantage_triangle (g₁ false) (g₁ true) (g₀ true)))
    rw [← add_assoc] at h
    exact_mod_cast h
  exact htri.trans (add_le_add (add_le_add h₀ hsim) h₁)

end Cslib.Crypto.Game
