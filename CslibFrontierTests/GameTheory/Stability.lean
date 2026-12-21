/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.GameTheory.Congestion.CostSharing
import CslibFrontier.GameTheory.Congestion.Stability
import CslibFrontier.GameTheory.Congestion.StrongNash
import CslibFrontier.GameTheory.Strategic.Stability
import CslibFrontierTests.GameTheory.Congestion

/-!
# The price of stability by the potential method

* A two-player coordination game with a common cost: both players on `true` costs `1` each,
  both on `false` costs `2` each, and a mismatch costs `3` each. The common cost is an exact
  potential with `socialCost = 2 * Φ`, so the potential function method with `A * B = 1` gives an
  optimal pure Nash equilibrium, although the equilibrium "both `false`" costs twice the optimum.
* The affine game `twoLinks` of `CslibFrontierTests.GameTheory.Congestion`: Rosenthal's potential
  sits strictly between `socialCost / 2` and `socialCost` at the profile "both on link `0`", and
  the price-of-stability bound `2` applies.
* A two-player VHS-or-Betamax fair cost-sharing game ([Roughgarden2013CS364A], Lecture #15,
  Section 1.3, with `k = 2` and `ε = 1/2`): both "all Betamax" (cost `3/2`) and "all VHS"
  (cost `2`) are pure Nash equilibria, and the `H 2` price-of-stability bound applies.
* The opt-out game with three players. With `ε = 1/10`, everyone sharing is not an equilibrium
  and everyone opting out is, at social cost `H 3 = 11/6` against `11/10`, a ratio of `5/3`.
  Separately, with `ε = 1/108` every equilibrium costs more than `9/5` times the optimum, so the
  factor `9/5 < H 3` fails; `exists_forall_isPureNash_optOut_mul_lt` gives this for every
  `r < H 3`. With `ε = 0` the hypothesis `0 < ε` of `isPureNash_optOut_iff` is needed: for two
  players, everyone sharing is then an equilibrium.
-/

namespace CslibFrontierTests.GameTheory.Stability

open Cslib.GameTheory Cslib.GameTheory.CongestionGame

/-! ### The potential function method on a coordination game -/

/-- The common cost of the coordination game. -/
noncomputable def coordCost (s : Fin 2 → Bool) : ℝ :=
  if s 0 = s 1 then (if s 0 then 1 else 2) else 3

/-- A two-player coordination game in which both players pay the common cost `coordCost`. -/
noncomputable def coord : CostGame (Fin 2) (fun _ => Bool) where
  cost _ s := coordCost s

theorem coord_isExactPotential : coord.IsExactPotential coordCost := fun _ _ _ => rfl

theorem coord_socialCost (s : Fin 2 → Bool) : coord.socialCost s = 2 * coordCost s := by
  rw [CostGame.socialCost, Fin.sum_univ_two, two_mul]
  rfl

/-- "Both `false`" is a pure Nash equilibrium: a unilateral deviation creates a mismatch. -/
theorem coord_isPureNash_false : coord.IsPureNash fun _ => false := by
  intro i a
  change coordCost (fun _ => false) ≤ coordCost (Function.update (fun _ => false) i a)
  fin_cases i <;> cases a <;> simp [coordCost] <;> norm_num

/-- "Both `false`" costs twice the optimum "both `true`": the price of anarchy is at least `2`. -/
example : coord.socialCost (fun _ => false) = 2 * coord.socialCost (fun _ => true) := by
  rw [coord_socialCost, coord_socialCost]
  norm_num [coordCost]

/-- The potential function method with `A = 2` and `B = 1/2` gives an equilibrium within the
factor `A * B = 1` of every profile: the price of stability is `1`. -/
example : ∃ s, coord.IsPureNash s ∧ ∀ s', coord.socialCost s ≤ 1 * coord.socialCost s' := by
  have h := coord_isExactPotential.isGeneralizedOrdinalPotential.exists_isPureNash_socialCost_le
    zero_le_two (B := 1 / 2) (fun s => (coord_socialCost s).le)
    (fun s => by rw [coord_socialCost]; linarith)
  norm_num at h ⊢
  exact h

/-- Better-response dynamics started at the optimum "both `true`" reach an equilibrium that is
also optimal. -/
example : ∃ t, Relation.ReflTransGen (flip coord.Improves) (fun _ => true) t ∧ coord.IsPureNash t ∧
    coord.socialCost t ≤ 2 := by
  have hpot := coord_isExactPotential.isGeneralizedOrdinalPotential
  obtain ⟨t, hpath, ht, hle⟩ := hpot.exists_reflTransGen_isPureNash_socialCost_le
    zero_le_two (B := 1 / 2) (fun s => (coord_socialCost s).le)
    (fun s => by rw [coord_socialCost]; linarith) (fun _ => true)
  refine ⟨t, hpath, ht, ?_⟩
  have h1 : coord.socialCost (fun _ => true) = 2 := by
    rw [coord_socialCost]
    norm_num [coordCost]
  rw [h1] at hle
  linarith

/-! ### Affine congestion games -/

open CslibFrontierTests.GameTheory.Congestion

theorem twoLinks_rosenthalPotential_zero : twoLinks.rosenthalPotential (fun _ => 0) = 3 := by
  rw [rosenthalPotential_def]
  have h : twoLinks.load (fun _ => 0) 0 = 2 ∧ twoLinks.load (fun _ => 0) 1 = 0 := by decide
  rw [Fin.sum_univ_two, h.1, h.2]
  norm_num [twoLinks, Finset.sum_range_succ]

/-- At "both on link `0`", `socialCost / 2 < Φ < socialCost`: `2 < 3 < 4`. -/
example : twoLinks.toCostGame.socialCost (fun _ => 0) / 2 < twoLinks.rosenthalPotential (fun _ => 0)
    ∧ twoLinks.rosenthalPotential (fun _ => 0) < twoLinks.toCostGame.socialCost (fun _ => 0) := by
  rw [twoLinks_rosenthalPotential_zero, twoLinks_socialCost_zero]
  norm_num

/-- The general bounds at the same profile. -/
example : twoLinks.rosenthalPotential (fun _ => 0) ≤ twoLinks.toCostGame.socialCost (fun _ => 0)
    ∧ twoLinks.toCostGame.socialCost (fun _ => 0) ≤ 2 * twoLinks.rosenthalPotential (fun _ => 0) :=
  ⟨twoLinks.rosenthalPotential_le_socialCost twoLinks_hasAffineLatencies.monotone_latency _,
    twoLinks.socialCost_le_two_mul_rosenthalPotential twoLinks_hasAffineLatencies _⟩

/-- The price of stability of `twoLinks` is at most `2`. -/
example : ∃ s, twoLinks.toCostGame.IsPureNash s ∧
    ∀ s', twoLinks.toCostGame.socialCost s ≤ 2 * twoLinks.toCostGame.socialCost s' :=
  twoLinks.exists_isPureNash_socialCost_le_two_mul twoLinks_hasAffineLatencies

/-- Better-response dynamics from "both on link `0`" reach an equilibrium of social cost at most
`8`. -/
example : ∃ t, Relation.ReflTransGen (flip twoLinks.toCostGame.Improves) (fun _ => 0) t ∧
    twoLinks.toCostGame.IsPureNash t ∧ twoLinks.toCostGame.socialCost t ≤ 8 := by
  obtain ⟨t, hpath, ht, hle⟩ :=
    twoLinks.exists_reflTransGen_isPureNash_socialCost_le_two_mul twoLinks_hasAffineLatencies
      (fun _ => 0)
  refine ⟨t, hpath, ht, ?_⟩
  rw [twoLinks_socialCost_zero] at hle
  linarith

/-! ### Fair cost sharing: VHS or Betamax -/

/-- Two players adopt Betamax (`true`, cost `3/2`) or VHS (`false`, cost `2`). -/
noncomputable def vhs : CongestionGame (Fin 2) (fun _ => Bool) Bool :=
  fairCostSharing (fun _ b => {b}) fun b => if b then 3 / 2 else 2

theorem vhs_cost_nonneg : ∀ b, 0 ≤ (fun b : Bool => if b then (3 / 2 : ℝ) else 2) b := by
  intro b
  cases b <;> norm_num

theorem vhs_load (s : Fin 2 → Bool) (b : Bool) :
    vhs.load s b = (Finset.univ.filter fun i => s i = b).card := by
  rw [vhs, CongestionGame.load, fairCostSharing_resources]
  simp only [Finset.mem_singleton, eq_comm]

theorem vhs_cost (s : Fin 2 → Bool) (i : Fin 2) :
    vhs.toCostGame.cost i s
      = (if s i then 3 / 2 else 2) / (Finset.univ.filter fun j => s j = s i).card := by
  have hr : vhs.resources i (s i) = {s i} := by
    rw [vhs, fairCostSharing_resources]
  rw [toCostGame_cost, hr, Finset.sum_singleton, vhs_load, vhs, fairCostSharing_latency]

/-- Every player adopting `b` is a pure Nash equilibrium, for either technology `b`. -/
theorem vhs_isPureNash (b : Bool) : vhs.toCostGame.IsPureNash fun _ => b := by
  intro i a
  rw [vhs_cost, vhs_cost]
  have hc : ∀ (b a : Bool), (Finset.univ.filter fun j => (fun _ : Fin 2 => b) j = b).card = 2 ∧
      (Finset.univ.filter fun j => Function.update (fun _ : Fin 2 => b) i a j
        = Function.update (fun _ : Fin 2 => b) i a i).card = if a = b then 2 else 1 := by
    revert i
    decide
  obtain ⟨h1, h2⟩ := hc b a
  rw [h1, h2, Function.update_self]
  cases a <;> cases b <;> norm_num

theorem vhs_socialCost (b : Bool) :
    vhs.toCostGame.socialCost (fun _ => b) = if b then 3 / 2 else 2 := by
  rw [CostGame.socialCost, Fin.sum_univ_two, vhs_cost, vhs_cost]
  cases b <;> norm_num

/-- The bad equilibrium "all VHS" costs `4/3` times the good one "all Betamax". -/
example : vhs.toCostGame.socialCost (fun _ => false)
    = 4 / 3 * vhs.toCostGame.socialCost (fun _ => true) := by
  rw [vhs_socialCost, vhs_socialCost]
  norm_num

/-- The `H 2 = 3/2` price-of-stability bound applies to the VHS-or-Betamax game. -/
example : ∃ s, vhs.toCostGame.IsPureNash s ∧
    ∀ s', vhs.toCostGame.socialCost s ≤ 3 / 2 * vhs.toCostGame.socialCost s' := by
  have h := exists_isPureNash_fairCostSharing_socialCost_le_harmonic_mul (ι := Fin 2)
    (fun _ (b : Bool) => {b}) _ vhs_cost_nonneg
  have h2 : ((harmonic (Fintype.card (Fin 2)) : ℚ) : ℝ) = 3 / 2 := by
    rw [Fintype.card_fin, harmonic_succ, harmonic_succ, harmonic_zero]
    norm_num
  rw [h2] at h
  exact h

/-! ### The opt-out game -/

theorem harmonic_three : ((harmonic 3 : ℚ) : ℝ) = 11 / 6 := by
  rw [harmonic_succ, harmonic_succ, harmonic_succ, harmonic_zero]
  norm_num

/-- With three players and `ε = 1/10`, everyone sharing is not a pure Nash equilibrium. -/
example : ¬ (optOut 3 (1 / 10)).toCostGame.IsPureNash fun _ => false := by
  rw [isPureNash_optOut_iff (by norm_num)]
  intro h
  simpa using congrFun h 0

/-- Everyone opting out is the pure Nash equilibrium. -/
example : (optOut 3 (1 / 10)).toCostGame.IsPureNash fun _ => true :=
  (isPureNash_optOut_iff (by norm_num) _).2 rfl

/-- The equilibrium costs `H 3 = 11/6`, the optimum `11/10`. -/
example : (optOut 3 (1 / 10)).toCostGame.socialCost (fun _ => true) = 11 / 6 ∧
    (optOut 3 (1 / 10)).toCostGame.socialCost (fun _ => false) = 11 / 10 := by
  rw [socialCost_optOut_true, harmonic_three, socialCost_optOut_false (by norm_num)]
  norm_num

/-- With `ε = 1/108`, every pure Nash equilibrium of the three-player opt-out game costs more than
`9/5` times the profile in which everyone shares: `9/5 * 109/108 < 11/6`. -/
example (s : Fin 3 → Bool) (hs : (optOut 3 (1 / 108)).toCostGame.IsPureNash s) :
    9 / 5 * (optOut 3 (1 / 108)).toCostGame.socialCost (fun _ => false)
      < (optOut 3 (1 / 108)).toCostGame.socialCost s := by
  rw [(isPureNash_optOut_iff (by norm_num) s).1 hs, socialCost_optOut_true, harmonic_three,
    socialCost_optOut_false (by norm_num)]
  norm_num

/-- The tightness theorem: the factor `9/5 < H 3` fails for some three-player opt-out game. -/
example : ∃ ε > 0, ∀ s, (optOut 3 ε).toCostGame.IsPureNash s →
    9 / 5 * (optOut 3 ε).toCostGame.socialCost (fun _ => false)
      < (optOut 3 ε).toCostGame.socialCost s :=
  exists_forall_isPureNash_optOut_mul_lt (by norm_num) (by rw [harmonic_three]; norm_num)

/-- With `ε = 0` and two players, everyone sharing *is* a pure Nash equilibrium: each pays `1/2`,
and opting out costs `1` or `1/2`. So `isPureNash_optOut_iff` needs `0 < ε`. -/
example : (optOut 2 0).toCostGame.IsPureNash fun _ => false := by
  intro i a
  rw [optOut_cost, optOut_cost, Function.update_self]
  have hc : (Finset.univ.filter fun j => (fun _ : Fin 2 => false) j = false).card = 2 ∧
      (Finset.univ.filter fun j => Function.update (fun _ : Fin 2 => false) i false j = false).card
        = 2 := by
    revert i
    decide
  rw [hc.1]
  cases a
  · rw [hc.2]
  · fin_cases i <;> norm_num

end CslibFrontierTests.GameTheory.Stability

/-!
# Strong Nash equilibria

* The coordination game of `CslibFrontierTests.GameTheory.Stability`: the pure Nash equilibrium
  "both `false`" is not strong (both players gain by switching together to "both `true`"), and
  "both `true`" is strong.
* The VHS-or-Betamax fair cost-sharing game: the bad pure Nash equilibrium "all VHS" is not strong
  ([Roughgarden2013CS364A], Lecture #15, Section 3), directly and through the common-strategy-set
  correspondence `isStrongNash_fairCostSharing_iff` (it is not of minimum cost), while
  "all Betamax" is strong, as the common-strategy-set theorems predict; and every strong Nash
  equilibrium is optimal.
* The opt-out game: for `ε = 1/10` and three players, everyone opting out is a strong Nash
  equilibrium of cost `H 3 = 11/6`, within the `H 3` bound of the optimum `11/10`; everyone sharing
  is not strong. Separately, the tightness theorem refutes the factor `9/5 < H 3` for some
  three-player opt-out game.
* The two notions of strong equilibrium differ: with `ε = 0` and two players, everyone opting out is
  a pure Nash equilibrium and a strong equilibrium (`IsStrongEquilibrium`), but not a strong Nash
  equilibrium (`IsStrongNash`). In particular `isStrongNash_optOut_true` needs `0 < ε`.
* The nonincreasing-latency hypothesis of `socialCost_le_rosenthalPotential_of_isStrongEquilibrium`
  is needed: with two players forced onto one resource of latency `n ↦ n`, the only profile is a
  strong Nash equilibrium of social cost `4`, above its Rosenthal potential `3`.
-/

namespace CslibFrontierTests.GameTheory.StrongNash

open Cslib.GameTheory Cslib.GameTheory.CongestionGame CslibFrontierTests.GameTheory.Stability

/-! ### The coordination game -/

/-- "Both `false`" is a pure Nash equilibrium that is not strong: the grand coalition switches to
"both `true`", and each player's cost drops from `2` to `1`. -/
example : coord.IsPureNash (fun _ => false) ∧ ¬ coord.IsStrongNash fun _ => false := by
  refine ⟨coord_isPureNash_false, fun h => h.not_pareto (fun _ => true) ⟨fun i => ?_, 0, ?_⟩⟩
  · change coordCost (fun _ => true) ≤ coordCost (fun _ => false)
    norm_num [coordCost]
  · change coordCost (fun _ => true) < coordCost (fun _ => false)
    norm_num [coordCost]

/-- "Both `true`" is a strong Nash equilibrium: its common cost `1` is the least possible. -/
example : coord.IsStrongNash fun _ => true := by
  rintro A t ⟨-, i, -, hlt⟩
  change coordCost (A.piecewise t fun _ => true) < coordCost (fun _ => true) at hlt
  have h1 : coordCost (fun _ => true) = 1 := by norm_num [coordCost]
  have h2 : 1 ≤ coordCost (A.piecewise t fun _ => true) := by
    unfold coordCost
    split_ifs <;> norm_num
  linarith

/-! ### VHS or Betamax -/

/-- The bad equilibrium "all VHS" is not strong: switching together to Betamax lowers each player's
cost from `1` to `3/4`. -/
example :
    vhs.toCostGame.IsPureNash (fun _ => false) ∧ ¬ vhs.toCostGame.IsStrongNash fun _ => false := by
  refine ⟨vhs_isPureNash false, fun h => h.not_pareto (fun _ => true) ⟨fun i => ?_, 0, ?_⟩⟩
  · rw [vhs_cost, vhs_cost]
    have hc : ∀ b : Bool, (Finset.univ.filter fun j : Fin 2 => (fun _ => b) j = b).card = 2 := by
      decide
    rw [hc, hc]
    norm_num
  · rw [vhs_cost, vhs_cost]
    have hc : ∀ b : Bool, (Finset.univ.filter fun j : Fin 2 => (fun _ => b) j = b).card = 2 := by
      decide
    rw [hc, hc]
    norm_num

/-- Betamax is the cheaper technology, so "all Betamax" is a strong Nash equilibrium and every
strong Nash equilibrium is optimal (both players have the strategy set `Bool` and the resource map
`b ↦ {b}`). -/
example : vhs.toCostGame.IsStrongNash (fun _ => true) ∧
    ∀ s t, vhs.toCostGame.IsStrongNash s →
      vhs.toCostGame.socialCost s ≤ vhs.toCostGame.socialCost t := by
  have hp : ∀ q : Bool,
      ∑ e ∈ ({true} : Finset Bool), (fun b : Bool => if b then (3 / 2 : ℝ) else 2) e
        ≤ ∑ e ∈ ({q} : Finset Bool), (fun b : Bool => if b then (3 / 2 : ℝ) else 2) e := by
    intro q
    cases q <;> norm_num
  exact ⟨isStrongNash_fairCostSharing_const (R := fun b => {b}) vhs_cost_nonneg hp,
    fun s t hs => socialCost_fairCostSharing_le_of_isStrongNash (R := fun b => {b}) vhs_cost_nonneg
      hs t⟩

/-- Through the common-strategy-set correspondence: "all VHS" costs `2`, more than the `3/2` of
"all Betamax", so it is not a strong Nash equilibrium. -/
example : ¬ vhs.toCostGame.IsStrongNash fun _ => false := by
  rw [vhs, isStrongNash_fairCostSharing_iff (R := fun b => {b}) vhs_cost_nonneg]
  intro h
  have h' := h fun _ => true
  rw [socialCost_fairCostSharing_const, socialCost_fairCostSharing_const] at h'
  norm_num at h'

/-- The `H 2 = 3/2` strong price-of-anarchy bound applies to the VHS-or-Betamax game. -/
example (s : Fin 2 → Bool) (hs : vhs.toCostGame.IsStrongNash s) (t : Fin 2 → Bool) :
    vhs.toCostGame.socialCost s ≤ 3 / 2 * vhs.toCostGame.socialCost t := by
  have h := socialCost_fairCostSharing_le_harmonic_mul_of_isStrongNash vhs_cost_nonneg hs t
  have h2 : ((harmonic (Fintype.card (Fin 2)) : ℚ) : ℝ) = 3 / 2 := by
    rw [Fintype.card_fin, harmonic_succ, harmonic_succ, harmonic_zero]
    norm_num
  rwa [h2] at h

/-! ### The opt-out game -/

/-- With three players and `ε = 1/10`, everyone opting out is the strong Nash equilibrium, and
everyone sharing is not one. -/
example : (optOut 3 (1 / 10)).toCostGame.IsStrongNash (fun _ => true) ∧
    ¬ (optOut 3 (1 / 10)).toCostGame.IsStrongNash fun _ => false := by
  refine ⟨isStrongNash_optOut_true (by norm_num), fun h => ?_⟩
  rw [isStrongNash_optOut_iff (by norm_num)] at h
  simpa using congrFun h 0

/-- The strong price-of-anarchy theorem at the opt-out game: the strong Nash equilibrium of cost
`H 3 = 11/6` is within the factor `H 3` of the optimum `11/10`. -/
example : (optOut 3 (1 / 10)).toCostGame.socialCost (fun _ => true)
    ≤ harmonic 3 * (optOut 3 (1 / 10)).toCostGame.socialCost fun _ => false := by
  have h := socialCost_fairCostSharing_le_harmonic_mul_of_isStrongNash
    (optOutCost_nonneg (k := 3) (by norm_num : (0 : ℝ) ≤ 1 / 10))
    (isStrongNash_optOut_true (by norm_num)) (fun _ => false)
  rwa [Fintype.card_fin, ← optOut_def] at h

/-- The tightness theorem: the factor `9/5 < H 3` fails for strong Nash equilibria, and for strong
equilibria, of some three-player opt-out game. -/
example : ∃ ε > 0, (optOut 3 ε).toCostGame.IsStrongNash (fun _ => true) ∧
    ∀ s, (optOut 3 ε).toCostGame.IsStrongEquilibrium s →
      9 / 5 * (optOut 3 ε).toCostGame.socialCost (fun _ => false)
        < (optOut 3 ε).toCostGame.socialCost s :=
  exists_isStrongNash_optOut_mul_lt (by norm_num) (by rw [harmonic_three]; norm_num)

/-- With `ε = 0` and two players, everyone opting out is still a pure Nash equilibrium (a lone
deviator pays the whole shared cost `1`), but it is not strong: the grand coalition shares, and
player `0` pays `1/2` instead of `1` while player `1` pays `1/2` as before. So
`isStrongNash_optOut_true` needs `0 < ε`. -/
example : (optOut 2 0).toCostGame.IsPureNash (fun _ => true) ∧
    ¬ (optOut 2 0).toCostGame.IsStrongNash fun _ => true := by
  have hc : (Finset.univ.filter fun j => (fun _ : Fin 2 => false) j = false).card = 2 := by
    decide
  refine ⟨fun i a => ?_, fun h => h.not_pareto (fun _ => false) ⟨fun i => ?_, 0, ?_⟩⟩
  · cases a
    · rw [optOut_cost, optOut_cost, Function.update_self]
      have h1 : (Finset.univ.filter fun j =>
          Function.update (fun _ : Fin 2 => true) i false j = false).card = 1 := by
        revert i
        decide
      rw [h1]
      fin_cases i <;> norm_num
    · rw [Function.update_eq_self]
  · rw [optOut_cost, optOut_cost, hc]
    fin_cases i <;> norm_num
  · rw [optOut_cost, optOut_cost, hc]
    norm_num

/-- With `ε = 0` and two players, everyone opting out is nevertheless a strong equilibrium: no
nonempty coalition has a joint deviation from which *every* member strictly gains. Player `1` pays
`1/2` when opting out and at least `1/2` at every profile, and if player `1` keeps opting out then
player `0` pays `1` whatever it does. With the previous example, this separates
`IsStrongEquilibrium` from `IsStrongNash`. -/
example : (optOut 2 0).toCostGame.IsStrongEquilibrium fun _ => true := by
  rw [CostGame.isStrongEquilibrium_iff]
  intro A hA t
  by_cases h1 : (1 : Fin 2) ∈ A
  · refine ⟨1, h1, ?_⟩
    simp only [optOut_cost, Finset.card_filter, Fin.sum_univ_two]
    generalize A.piecewise t (fun _ => true) 0 = a
    generalize A.piecewise t (fun _ => true) 1 = b
    cases a <;> cases b <;> norm_num
  · have h0 : (0 : Fin 2) ∈ A := by
      obtain ⟨j, hj⟩ := hA
      fin_cases j
      · exact hj
      · exact absurd hj h1
    have hu1 : A.piecewise t (fun _ => true) 1 = true := Finset.piecewise_eq_of_notMem _ _ _ h1
    refine ⟨0, h0, ?_⟩
    simp only [optOut_cost, Finset.card_filter, Fin.sum_univ_two, hu1]
    generalize A.piecewise t (fun _ => true) 0 = a
    cases a <;> norm_num

/-! ### The nonincreasing-latency hypothesis is needed -/

/-- Two players, each with a single strategy that uses the single resource, of latency `n ↦ n`. -/
noncomputable def crowded : CongestionGame (Fin 2) (fun _ => Unit) Unit where
  resources _ _ := {()}
  latency _ n := n

theorem crowded_load (s : Fin 2 → Unit) : crowded.load s () = 2 := by
  have hs : s = fun _ => () := funext fun _ => rfl
  subst hs
  decide

/-- The only profile is trivially a strong Nash equilibrium, but its social cost `4` exceeds its
Rosenthal potential `1 + 2 = 3`: the latency `n ↦ n` is increasing. -/
example : crowded.toCostGame.IsStrongNash (fun _ => ()) ∧
    crowded.rosenthalPotential (fun _ => ()) < crowded.toCostGame.socialCost fun _ => () := by
  refine ⟨fun A t ⟨_, i, _, hlt⟩ => ?_, ?_⟩
  · have ht : A.piecewise t (fun _ => ()) = fun _ => () := funext fun _ => rfl
    rw [ht] at hlt
    exact lt_irrefl _ hlt
  · rw [rosenthalPotential_def, socialCost_toCostGame, Fintype.sum_unique, Fintype.sum_unique,
      crowded_load]
    norm_num [crowded, Finset.sum_range_succ]

end CslibFrontierTests.GameTheory.StrongNash
