/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.GameTheory.Succinct.EllipsoidAgainstHope
import CslibFrontierTests.GameTheory.Strategic

/-!
# Tests for correlated equilibria

The equilibrium concepts of [Roughgarden2013CS364A], Lecture 13, §3, are nested, and each
inclusion is strict:

* pure Nash ⊊ mixed Nash: matching pennies has no pure Nash equilibrium but has a mixed one
  (`CslibFrontierTests.GameTheory.Strategic`);
* mixed Nash ⊊ correlated: in the traffic-light game of Lecture 13, §3.4, the even mixture of the
  two pure Nash equilibria (stop, go) and (go, stop) is a correlated equilibrium but not a product
  distribution;
* correlated ⊊ coarse correlated: in Rock–Paper–Scissors, the uniform distribution on the six
  outcomes without a tie is a coarse correlated equilibrium, but a player recommended `a` gains by
  switching to the strategy that beats the strategy beating `a`.

The bridges from pure and mixed Nash equilibria to correlated equilibria are checked on the
Prisoner's Dilemma and matching pennies.
-/

namespace CslibFrontierTests.GameTheory.Correlated

open Cslib.GameTheory CslibFrontierTests.GameTheory.Strategic

/-! ### Bridges -/

/-- A pure Nash equilibrium is a correlated equilibrium as a point mass. -/
example : pd.IsCorrelatedEquilibrium (Convexity.StdSimplex.single fun _ => true) :=
  pd_isPureNash_defect.isCorrelatedEquilibrium

/-- The product distribution of the uniform mixed Nash equilibrium of matching pennies is a
correlated equilibrium, and hence the coarse correlated equilibrium `penniesUniform`. -/
example : pennies.IsCorrelatedEquilibrium
    (productDist (fun i => (pennies_isMixedNash_penniesHalf.1 i).nonneg)
      (fun i => (pennies_isMixedNash_penniesHalf.1 i).sum_eq_one)) :=
  pennies_isMixedNash_penniesHalf.isCorrelatedEquilibrium

/-- Correlated equilibria exist in every finite game. -/
example : ∃ σ, pennies.IsCorrelatedEquilibrium σ := pennies.exists_isCorrelatedEquilibrium

/-! ### The traffic light: a correlated equilibrium that is not a product distribution -/

/-- The traffic-light game of [Roughgarden2013CS364A], Lecture 13, §3.4, in cost form (negated
payoffs): `true` is "go" and `false` is "stop". Going against a stopped car pays `1`, and a
collision costs both drivers `5`. -/
def trafficCost (i : Fin 2) (s : Fin 2 → Bool) : ℝ :=
  match s 0, s 1 with
  | false, false => 0
  | false, true => if i = 0 then 0 else -1
  | true, false => if i = 0 then -1 else 0
  | true, true => 5

def traffic : CostGame (Fin 2) (fun _ => Bool) := ⟨trafficCost⟩

/-- The traffic light: (go, stop) and (stop, go) with probability `1/2` each. -/
noncomputable def trafficLight : Convexity.StdSimplex ℝ (Fin 2 → Bool) :=
  .duple ![true, false] ![false, true] (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)

private theorem trafficLight_sum (f : (Fin 2 → Bool) → ℝ) :
    trafficLight.weights.sum (fun s w => w * f s)
      = 1 / 2 * f ![true, false] + 1 / 2 * f ![false, true] := by
  rw [trafficLight, Convexity.StdSimplex.duple, Finsupp.sum_add_index' (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _), Finsupp.sum_single_index (zero_mul _),
    Finsupp.sum_single_index (zero_mul _)]

/-- Each driver follows its light: told to go, the other stops; told to stop, the other goes. -/
theorem traffic_isCorrelatedEquilibrium_trafficLight :
    traffic.IsCorrelatedEquilibrium trafficLight := by
  intro i δ
  rw [trafficLight_sum, trafficLight_sum]
  fin_cases i <;> cases hT : δ true <;> cases hF : δ false <;>
    norm_num [traffic, trafficCost, Function.update, hT, hF]

/-- The traffic light is not the product distribution of any pair of mixed strategies, so it is
not induced by a mixed Nash equilibrium. -/
theorem trafficLight_ne_productDist {p : Fin 2 → Bool → ℝ} (hp0 : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) : productDist hp0 hp1 ≠ trafficLight := by
  intro h
  have hw : ∀ s, p 0 (s 0) * p 1 (s 1)
      = trafficLight.weights.sum (fun t w => w * if t = s then 1 else 0) := fun s => by
    rw [← h, productDist_sum]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      productWeight_def, Fin.prod_univ_two]
  have h1 : p 0 true * p 1 false = 1 / 2 := by
    have := hw ![true, false]
    rw [trafficLight_sum] at this
    norm_num [Matrix.vecCons_inj] at this
    linarith
  have h2 : p 0 false * p 1 true = 1 / 2 := by
    have := hw ![false, true]
    rw [trafficLight_sum] at this
    norm_num [Matrix.vecCons_inj] at this
    linarith
  have h3 : p 0 false = 0 ∨ p 1 false = 0 := by
    have := hw ![false, false]
    rw [trafficLight_sum] at this
    norm_num [Matrix.vecCons_inj] at this
    tauto
  rcases h3 with h0 | h0
  · rw [h0, zero_mul] at h2
    norm_num at h2
  · rw [h0, mul_zero] at h1
    norm_num at h1

/-! ### Rock–Paper–Scissors: a coarse correlated equilibrium that is not correlated -/

/-- Rock–Paper–Scissors in cost form, with strategies `Fin 3` and `a + 1` beating `a`: the winner
pays `-1`, the loser `1`, and a tie costs nothing. -/
def rps : CostGame (Fin 2) (fun _ => Fin 3) where
  cost i s := if s i = s (i + 1) + 1 then -1 else if s (i + 1) = s i + 1 then 1 else 0

/-- The uniform distribution on the six outcomes without a tie. -/
noncomputable def rpsNoTie : Convexity.StdSimplex ℝ (Fin 2 → Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm fun s => if s 0 = s 1 then 0 else 1 / 6
  nonneg s := by
    simp only [FunLike.coe_zero, Pi.zero_apply, Finsupp.coe_equivFunOnFinite_symm]
    split_ifs <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, ← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_prod_type, Fin.sum_univ_three,
      piFinTwoEquiv_symm_apply]
    norm_num

private theorem rpsNoTie_sum (f : (Fin 2 → Fin 3) → ℝ) :
    rpsNoTie.weights.sum (fun s w => w * f s)
      = ∑ x : Fin 3 × Fin 3, (if x.1 = x.2 then 0 else 1 / 6) * f ![x.1, x.2] := by
  rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _,
    ← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp]
  simp only [rpsNoTie, Finsupp.coe_equivFunOnFinite_symm, piFinTwoEquiv_symm_apply]
  rfl

/-- Against the uniform no-tie distribution, every fixed strategy breaks even on average. -/
theorem rps_isCoarseCorrelatedEquilibrium_rpsNoTie :
    rps.IsCoarseCorrelatedEquilibrium rpsNoTie := by
  intro i a
  rw [rpsNoTie_sum, rpsNoTie_sum]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases i <;> fin_cases a <;> norm_num [rps, Function.update]

/-- Switching from each recommendation `a` to `a + 2`, which beats `a + 1`, wins against the
recommended opponent strategies `a + 1` and `a + 2` on average. -/
theorem rps_not_isCorrelatedEquilibrium_rpsNoTie :
    ¬ rps.IsCorrelatedEquilibrium rpsNoTie := by
  intro h
  have h0 := h 0 fun a => a + 2
  rw [rpsNoTie_sum, rpsNoTie_sum] at h0
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three] at h0
  norm_num [rps, Function.update] at h0

/-- The strict hierarchy: mixed Nash ⊊ correlated ⊊ coarse correlated. -/
example : (traffic.IsCorrelatedEquilibrium trafficLight ∧
      ∀ (p : Fin 2 → Bool → ℝ) (h : traffic.IsMixedNash p),
        productDist (fun i => (h.1 i).nonneg) (fun i => (h.1 i).sum_eq_one) ≠ trafficLight) ∧
    rps.IsCoarseCorrelatedEquilibrium rpsNoTie ∧ ¬ rps.IsCorrelatedEquilibrium rpsNoTie :=
  ⟨⟨traffic_isCorrelatedEquilibrium_trafficLight, fun _ _ => trafficLight_ne_productDist _ _⟩,
    rps_isCoarseCorrelatedEquilibrium_rpsNoTie, rps_not_isCorrelatedEquilibrium_rpsNoTie⟩

/-! ### Ellipsoid Against Hope oracle and support regression tests -/

section EllipsoidAgainstHopeTests

open Cslib.GameTheory.Succinct

/-- A 1-player, 2-action integer-cost game where `false` (cost `0`) strictly dominates `true`
(cost `1`). -/
def strictOnePlayer : CostGame Unit (fun _ => Bool) where
  cost _ s := if s () then 1 else 0

/-- A 1-player, 2-action constant-zero cost game. -/
def zeroOnePlayer : CostGame Unit (fun _ => Bool) where
  cost _ _ := 0

/-- Dual vector placing unit mass on the deviation `(true, false)` in the 1-player binary game. -/
def strictOnePlayerDual : Deviation Unit (fun _ => Bool) → ℝ :=
  Pi.single ⟨(), (true, false)⟩ 1

private theorem strictOnePlayerDual_nonneg : 0 ≤ strictOnePlayerDual := by
  intro d
  by_cases h : d = ⟨(), (true, false)⟩ <;> simp [strictOnePlayerDual, h]

private theorem strictOnePlayerDual_sum : ∑ d, strictOnePlayerDual d = 1 := by
  simp [strictOnePlayerDual]

private theorem stationaryProfile_strictOnePlayerDual_true :
    stationaryProfile strictOnePlayerDual () true = 0 := by
  have hbal := stationaryProfile_flow_balance strictOnePlayerDual_nonneg () false
  simpa [Fintype.sum_bool, strictOnePlayerDual] using hbal

private theorem stationaryProfile_strictOnePlayerDual_false :
    stationaryProfile strictOnePlayerDual () false = 1 := by
  have hsum := (stationaryProfile_isMixedStrategy strictOnePlayerDual_nonneg ()).sum_eq_one
  rw [Fintype.sum_bool, stationaryProfile_strictOnePlayerDual_true, zero_add] at hsum
  exact hsum

private theorem strictOnePlayer_deviationCost {p : Unit → Bool → ℝ}
    (hp : ∑ c, p () c = 1) (a : Bool) :
    strictOnePlayer.deviationCost p () a = if a then 1 else 0 := by
  rw [CostGame.deviationCost_def, ← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
  rw [Fintype.sum_bool] at hp
  cases a <;> simp [strictOnePlayer, productWeight_def, Function.update, hp]

private theorem strictOnePlayer_cost_int :
    ∃ costInt : Unit → (Unit → Bool) → ℤ,
      (∀ i s, strictOnePlayer.cost i s = costInt i s) ∧ (∀ i s, |costInt i s| ≤ (1 : ℕ)) := by
  refine ⟨fun _ s => if s () then 1 else 0, fun _ s => ?_, fun _ s => ?_⟩
  · dsimp only [strictOnePlayer]
    split_ifs <;> simp
  · dsimp only
    split_ifs <;> norm_num

private theorem strictOnePlayer_abs_cost_le (i : Unit) (s : Unit → Bool) :
    |strictOnePlayer.cost i s| ≤ (1 : ℝ) := by
  dsimp only [strictOnePlayer]
  split_ifs <;> norm_num

private theorem card_deviation_unit_bool :
    Fintype.card (Deviation Unit (fun _ => Bool)) = 4 := by
  rw [card_deviation]
  norm_num

/-- On the 1-player strict pure Nash equilibrium, `productDeviationVec` satisfies `v ≤ 0` with
`v ≠ 0` (`v ⟨(), (false, true)⟩ = -1`), and `productCutOracle` still returns `none`. -/
theorem productCutOracle_strictOnePlayer_eq_none :
    let v := productDeviationVec strictOnePlayer (stationaryProfile strictOnePlayerDual)
    v ≤ 0 ∧ v ≠ 0 ∧ productCutOracle strictOnePlayer strictOnePlayerDual = none := by
  have hp1 := (stationaryProfile_isMixedStrategy strictOnePlayerDual_nonneg ()).sum_eq_one
  have hv_le : productDeviationVec strictOnePlayer (stationaryProfile strictOnePlayerDual) ≤ 0 := by
    rintro ⟨⟨⟩, a, b⟩
    cases a <;> cases b <;>
      simp [strictOnePlayer_deviationCost hp1, stationaryProfile_strictOnePlayerDual_true,
        stationaryProfile_strictOnePlayerDual_false]
  have hv_ne : productDeviationVec strictOnePlayer (stationaryProfile strictOnePlayerDual) ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨(), (false, true)⟩
    simp only [productDeviationVec_apply, strictOnePlayer_deviationCost hp1,
      stationaryProfile_strictOnePlayerDual_false, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]
      at hval
    norm_num at hval
  exact ⟨hv_le, hv_ne, (productCutOracle_eq_none_iff strictOnePlayer strictOnePlayerDual).2
    ⟨strictOnePlayerDual_nonneg, strictOnePlayerDual_sum.le, hv_le⟩⟩

/-- On the 1-player strict pure Nash equilibrium, `derandomizeProfile` selects the unique pure
Nash equilibrium `fun _ => false`, whose `ceMatrix` column satisfies `u ≤ 0` with `u ≠ 0`
(`u ⟨(), (false, true)⟩ = -1`), and `derandomizedCutOracle` still returns `none`. -/
theorem derandomizedCutOracle_strictOnePlayer_eq_none :
    let s := derandomizeProfile strictOnePlayer strictOnePlayerDual
      (stationaryProfile strictOnePlayerDual)
    let u : Deviation Unit (fun _ => Bool) → ℝ := fun d => ceMatrix strictOnePlayer d s
    u ≤ 0 ∧ u ≠ 0 ∧ derandomizedCutOracle strictOnePlayer strictOnePlayerDual = none := by
  set s := derandomizeProfile strictOnePlayer strictOnePlayerDual
    (stationaryProfile strictOnePlayerDual)
  have hs : s = fun _ => false := by
    have hnonpos : Matrix.vecMul strictOnePlayerDual (ceMatrix strictOnePlayer) s ≤ 0 :=
      derandomizeProfile_stationaryProfile_nonpos strictOnePlayer strictOnePlayerDual_nonneg
    have h1 : Matrix.vecMul strictOnePlayerDual (ceMatrix strictOnePlayer) s =
        ceMatrix strictOnePlayer ⟨(), (true, false)⟩ s := by
      simp [Matrix.vecMul, dotProduct, strictOnePlayerDual, Pi.single_apply]
    rw [h1, ceMatrix_apply] at hnonpos
    funext ⟨⟩
    cases h : s ()
    · rfl
    · norm_num [strictOnePlayer, Function.update, h] at hnonpos
  have hpne : strictOnePlayer.IsPureNash s := by
    intro ⟨⟩ b
    cases b <;> simp [hs, strictOnePlayer, Function.update]
  have hu_le : (fun d => ceMatrix strictOnePlayer d s) ≤ 0 := by
    rintro ⟨⟨⟩, a, b⟩
    cases a <;> cases b <;> simp [hs, strictOnePlayer, Function.update]
  have hu_ne : (fun d => ceMatrix strictOnePlayer d s) ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨(), (false, true)⟩
    simp [hs, strictOnePlayer, Function.update] at hval
  exact ⟨hu_le, hu_ne, (derandomizedCutOracle_eq_none_iff strictOnePlayer
    strictOnePlayerDual).2 ⟨strictOnePlayerDual_nonneg, hpne⟩⟩

/-- On a constant-cost game, `v = 0` and both `productCutOracle` and `derandomizedCutOracle` return
`none`. -/
theorem cutOracles_zeroOnePlayer_eq_none :
    productDeviationVec zeroOnePlayer (stationaryProfile strictOnePlayerDual) = 0 ∧
      productCutOracle zeroOnePlayer strictOnePlayerDual = none ∧
      derandomizedCutOracle zeroOnePlayer strictOnePlayerDual = none := by
  have hv0 : productDeviationVec zeroOnePlayer (stationaryProfile strictOnePlayerDual) = 0 := by
    funext ⟨⟨⟩, a, b⟩
    simp [CostGame.deviationCost_def, zeroOnePlayer]
  refine ⟨hv0, (productCutOracle_eq_none_iff zeroOnePlayer strictOnePlayerDual).2
      ⟨strictOnePlayerDual_nonneg, strictOnePlayerDual_sum.le, hv0.le⟩,
    (derandomizedCutOracle_eq_none_iff zeroOnePlayer strictOnePlayerDual).2
      ⟨strictOnePlayerDual_nonneg, fun _ _ => le_rfl⟩⟩

/-- Regression test for `ellipsoidAgainstHope_exact`: every profile in the returned support comes
from a nonnegative-center step `0 ≤ (runState t.val).center` and equals `derandomizeProfile` at
that center (no `Classical.arbitrary` fallback). -/
example :
    let m := Fintype.card (Deviation Unit (fun _ => Bool))
    let R := exactCramerRadius m 1
    let runState := Cslib.Algorithms.Ellipsoid.run
      (derandomizedCutOracle strictOnePlayer) ((R ^ 2) • 1) 0
    ∃ σ : Convexity.StdSimplex ℝ (Unit → Bool),
      strictOnePlayer.IsCorrelatedEquilibrium σ ∧
      (∀ s ∈ σ.weights.support, ∃ t : Fin 3000000, 0 ≤ (runState t.val).center ∧
        s = derandomizeProfile strictOnePlayer (runState t.val).center
          (stationaryProfile (runState t.val).center)) ∧
      σ.weights.support.card ≤ min 3000000 (m + 1) := by
  refine ellipsoidAgainstHope_exact strictOnePlayer strictOnePlayer_cost_int (N := 3000000) ?_
  rw [card_deviation_unit_bool]
  have hval : exactCramerRadius 4 1 / exactInnerRadius 4 1 = 73752 := by
    unfold exactCramerRadius exactInnerRadius
    norm_num [Nat.factorial]
  rw [hval]
  have hlog : Real.log 73752 ≤ 73751 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 73752 by norm_num)]
  push_cast
  linarith

/-- Regression test for `ellipsoidAgainstHope_approx`: the mixture weights vanish on every step
with a negative center (`¬ 0 ≤ (runState t.val).center → α t = 0`). -/
example :
    let runState := Cslib.Algorithms.Ellipsoid.run (productCutOracle strictOnePlayer) 1 0
    ∃ (α : Fin 6000 → ℝ), IsMixedStrategy α ∧
      (∀ t : Fin 6000, ¬ 0 ≤ (runState t.val).center → α t = 0) ∧
      (∀ t : Fin 6000, 0 ≤ (runState t.val).center →
        ∀ i, IsMixedStrategy (stationaryProfile (runState t.val).center i)) ∧
      ∃ σ : Convexity.StdSimplex ℝ (Unit → Bool),
        (∀ s, σ.weights s =
          ∑ t : Fin 6000, α t * productWeight (stationaryProfile (runState t.val).center) s) ∧
        strictOnePlayer.IsApproxCorrelatedEquilibrium
          (fun _ => 4 * (Fintype.card Bool : ℝ) * (1 / 4)) σ := by
  refine ellipsoidAgainstHope_approx strictOnePlayer (B := 1) (ε := 1 / 4) (N := 6000)
    strictOnePlayer_abs_cost_le (by norm_num) ?_
  rw [card_deviation_unit_bool]
  have hmax : max (6 * (4 : ℝ)) (3 * (4 : ℝ) * (2 * 1 + 1) / (1 / 4)) = 144 := by norm_num
  have hlog : Real.log 144 ≤ 143 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 144 by norm_num)]
  push_cast
  rw [hmax]
  linarith

end EllipsoidAgainstHopeTests

end CslibFrontierTests.GameTheory.Correlated
