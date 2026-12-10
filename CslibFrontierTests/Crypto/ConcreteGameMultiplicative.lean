/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.MultiplicativeConcrete
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.Tactic.NormNum

/-!
# Checked concrete tests for `Cslib.Crypto.Game.MultiplicativeConcrete`

Exercises concrete finite and dyadic instantiations of all `12` public theorems in
`CslibFrontier.Crypto.Game.MultiplicativeConcrete` under adversary-dependent games, nontrivial
resource bounds `withinMinCap`, strictly `< 1` composed/hybrid bounds, and moved abort/one-sided
separations using `Game.advantage_pure_false` and `Game.advantage_pure_of_ne`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteGameMultiplicative

open Cslib Cslib.Crypto Cslib.Crypto.Game Cslib.Probability
open scoped ENNReal NNReal Probability

/-! ### 1. Finite witnesses, partial aborts, and `CloseTo` lifts -/

private theorem one_le_three_halves : (1 : ℝ≥0) ≤ 3 / 2 := NNReal.coe_le_coe.mp (by norm_num)
private theorem one_le_four_thirds : (1 : ℝ≥0) ≤ 4 / 3 := NNReal.coe_le_coe.mp (by norm_num)

private noncomputable def bernGame (p : ℝ≥0) (hp : p ≤ 1) : Game :=
  have hle : (p : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.mpr hp
  PMF.ofFintype (fun b => cond b (p : ℝ≥0∞) (1 - (p : ℝ≥0∞))) (by
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [add_comm, tsub_add_cancel_of_le hle])

private theorem succProbability_bernGame (p : ℝ≥0) (hp : p ≤ 1) :
    succProbability (bernGame p hp) = p := by
  simp [bernGame, succProbability]

private theorem failProbability_bernGame (p : ℝ≥0) (hp : p ≤ 1) :
    failProbability (bernGame p hp) = 1 - p := by
  rw [failProbability_eq, succProbability_bernGame]

private noncomputable def quarterAbortIdeal : PMF (Option Bool) :=
  PMF.ofFintype (fun o : Option Bool => match o with
    | some true => ((1 / 2 : ℝ≥0) : ℝ≥0∞)
    | some false => ((1 / 4 : ℝ≥0) : ℝ≥0∞)
    | none => ((1 / 4 : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_option, Fintype.sum_bool]
    dsimp
    norm_cast
    exact NNReal.coe_inj.mp (by norm_num))

private theorem quarterAbortIdeal_true :
    (quarterAbortIdeal.map (· == some true)) true = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  simp only [quarterAbortIdeal, PMF.map_apply, tsum_fintype, Fintype.sum_option, Fintype.sum_bool]
  simp

private theorem quarterAbortIdeal_false :
    (quarterAbortIdeal.map (· == some false)) true = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  simp only [quarterAbortIdeal, PMF.map_apply, tsum_fintype, Fintype.sum_option, Fintype.sum_bool]
  simp

private theorem quarterAbortIdeal_none :
    (quarterAbortIdeal.map Option.isNone) true = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  simp only [quarterAbortIdeal, PMF.map_apply, tsum_fintype, Fintype.sum_option, Fintype.sum_bool]
  simp

example :
    advantage (quarterAbortIdeal.map (· == some true))
        ((quarterAbortIdeal.map (· == some false)).map Bool.not) = 1 / 4 := by
  rw [advantage_abort_map_eq quarterAbortIdeal, succProbability, quarterAbortIdeal_none,
    ENNReal.toNNReal_coe]

example :
    (advantage (PMF.pure true) (quarterAbortIdeal.map (· == some true)) : ℝ) ≤
        (3 / 2 - 1 + 1 / 4) / (3 / 2) ∧
      Probability.CloseTo (PMF.pure true) (quarterAbortIdeal.map (· == some true))
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  have hYesR : (succProbability (PMF.pure true) : ℝ) ≤
      (3 / 2) * succProbability (quarterAbortIdeal.map (· == some true)) + 1 / 4 := by
    simp only [succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one,
      quarterAbortIdeal_true, ENNReal.toNNReal_coe]
    norm_num
  have hNoR : (failProbability (PMF.pure true) : ℝ) ≤
      (3 / 2) * succProbability (quarterAbortIdeal.map (· == some false)) + 1 / 4 := by
    simp only [failProbability, succProbability, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toNNReal_zero, NNReal.coe_zero, quarterAbortIdeal_false, ENNReal.toNNReal_coe]
    norm_num
  have hYes : succProbability (PMF.pure true) ≤
      (3 / 2 : ℝ≥0) * succProbability (quarterAbortIdeal.map (· == some true)) + 1 / 4 := by
    exact_mod_cast hYesR
  have hNo : failProbability (PMF.pure true) ≤
      (3 / 2 : ℝ≥0) * succProbability (quarterAbortIdeal.map (· == some false)) + 1 / 4 := by
    exact_mod_cast hNoR
  have hdiv : ((3 / 2 : ℝ≥0) - 1 + 1 / 4) / (3 / 2 : ℝ≥0) = 1 / 2 := by
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub one_le_three_halves, NNReal.coe_one]
    norm_num
  refine ⟨advantage_le_div_of_multiplicative_comparisons (PMF.pure true) quarterAbortIdeal
    (by norm_num) hYesR hNoR, ?_⟩
  rw [← hdiv]
  exact closeTo_div_of_multiplicative_comparisons (PMF.pure true) quarterAbortIdeal
    (ρ := 3 / 2) (ε := 1 / 4) one_le_three_halves hYes hNo

example :
    ∃ real ideal : Game,
      (advantage real ideal : ℝ) ≤ (3 / 2 - 1 + 1 / 4) / (3 / 2) ∧
        advantage real ideal = 1 / 2 ∧
        Probability.CloseTo real ideal ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨real, ideal, hYes, hNo, hadv⟩ := exists_advantage_eq_div_of_output_comparisons
    (3 / 2 : ℝ≥0) (1 / 4 : ℝ≥0) one_le_three_halves (NNReal.coe_le_coe.mp (by norm_num))
  have hdiv : ((3 / 2 : ℝ≥0) - 1 + 1 / 4) / (3 / 2 : ℝ≥0) = 1 / 2 := by
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub one_le_three_halves, NNReal.coe_one]
    norm_num
  refine ⟨real, ideal, advantage_le_div_of_output_comparisons real ideal (by norm_num)
    (by exact_mod_cast hYes) (by exact_mod_cast hNo), hadv.trans hdiv, ?_⟩
  rw [← hdiv]
  exact closeTo_div_of_output_comparisons real ideal one_le_three_halves hYes hNo

/-! ### 2. Adversary-dependent `< 1` bounds under nontrivial `withinMinCap` -/

private structure Budget where
  cap : ℕ

private def withinMinCap (n : ℕ) (b : Budget) (adv : ℕ → ℕ) : Prop :=
  adv n ≤ min n b.cap

private noncomputable def capBernGame (p : ℝ≥0) (hp : p ≤ 1) (fallback : Bool)
    (adv : ℕ → ℕ) (n : ℕ) : Game :=
  if adv n ≤ n then bernGame p hp else PMF.pure fallback

private noncomputable def capAbortIdeal (adv : ℕ → ℕ) (n : ℕ) : PMF (Option Bool) :=
  if adv n ≤ n then quarterAbortIdeal else PMF.pure (some false)

private theorem capBern_comparison {p₁ p₂ : ℝ≥0} (hp₁ : p₁ ≤ 1) (hp₂ : p₂ ≤ 1)
    {ρ ε : ℝ≥0} (hYes0 : p₁ ≤ ρ * p₂ + ε) (hNo0 : 1 - p₁ ≤ ρ * (1 - p₂) + ε)
    {f₁ f₂ : Bool} (n : ℕ) (b : Budget) (adv : ℕ → ℕ) (hw : withinMinCap n b adv) :
    (capBernGame p₁ hp₁ f₁ adv n).succProbability ≤
        ρ * (capBernGame p₂ hp₂ f₂ adv n).succProbability + ε ∧
      (capBernGame p₁ hp₁ f₁ adv n).failProbability ≤
        ρ * (capBernGame p₂ hp₂ f₂ adv n).failProbability + ε := by
  have hn : adv n ≤ n := hw.trans (min_le_left n b.cap)
  simp [capBernGame, hn, succProbability_bernGame, failProbability_bernGame, hYes0, hNo0]

private theorem capBern_hop01 {hp₀ : (21 / 32 : ℝ≥0) ≤ 1} {hp₁ : (19 / 48 : ℝ≥0) ≤ 1}
    (n : ℕ) (b : Budget) (adv : ℕ → ℕ) (hw : withinMinCap n b adv) :
    (capBernGame (21 / 32) hp₀ true adv n).succProbability ≤
        (3 / 2 : ℝ≥0) * (capBernGame (19 / 48) hp₁ false adv n).succProbability + 1 / 16 ∧
      (capBernGame (21 / 32) hp₀ true adv n).failProbability ≤
        (3 / 2 : ℝ≥0) * (capBernGame (19 / 48) hp₁ false adv n).failProbability + 1 / 16 := by
  have hY : (21 / 32 : ℝ≥0) ≤ (3 / 2 : ℝ≥0) * (19 / 48) + 1 / 16 :=
    NNReal.coe_le_coe.mp (by norm_num)
  have hN : 1 - (21 / 32 : ℝ≥0) ≤ (3 / 2 : ℝ≥0) * (1 - 19 / 48) + 1 / 16 := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hp₀, NNReal.coe_sub hp₁,
      NNReal.coe_one]
    norm_num
  exact capBern_comparison hp₀ hp₁ hY hN n b adv hw

private theorem capBern_hop12 {hp₁ : (19 / 48 : ℝ≥0) ≤ 1} {hp₂ : (1 / 4 : ℝ≥0) ≤ 1}
    (n : ℕ) (b : Budget) (adv : ℕ → ℕ) (hw : withinMinCap n b adv) :
    (capBernGame (19 / 48) hp₁ false adv n).succProbability ≤
        (4 / 3 : ℝ≥0) * (capBernGame (1 / 4) hp₂ false adv n).succProbability + 1 / 16 ∧
      (capBernGame (19 / 48) hp₁ false adv n).failProbability ≤
        (4 / 3 : ℝ≥0) * (capBernGame (1 / 4) hp₂ false adv n).failProbability + 1 / 16 := by
  have hY : (19 / 48 : ℝ≥0) ≤ (4 / 3 : ℝ≥0) * (1 / 4) + 1 / 16 :=
    NNReal.coe_le_coe.mp (by norm_num)
  have hN : 1 - (19 / 48 : ℝ≥0) ≤ (4 / 3 : ℝ≥0) * (1 - 1 / 4) + 1 / 16 := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hp₁, NNReal.coe_sub hp₂,
      NNReal.coe_one]
    norm_num
  exact capBern_comparison hp₁ hp₂ hY hN n b adv hw

example :
    have hp₀ : (21 / 32 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    have hp₁ : (19 / 48 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    IndistinguishableWithin (capBernGame (21 / 32) hp₀ true) (capBernGame (19 / 48) hp₁ false)
      withinMinCap (fun _ _ => 3 / 8) := by
  have hdiv : (fun (_ : ℕ) (_ : Budget) => ((3 / 2 : ℝ≥0) - 1 + 1 / 16) / (3 / 2 : ℝ≥0)) =
      fun _ _ => 3 / 8 := by
    funext _ _; apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub one_le_three_halves, NNReal.coe_one]
    norm_num
  rw [← hdiv]
  exact indistinguishableWithin_div_of_output_comparisons _ _ withinMinCap
    (fun _ _ => 3 / 2) (fun _ _ => 1 / 16) (fun _ _ => one_le_three_halves)
    (fun n b adv hw => (capBern_hop01 n b adv hw).1)
    (fun n b adv hw => (capBern_hop01 n b adv hw).2)

example :
    have hp₀ : (21 / 32 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    have hp₂ : (1 / 4 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    IndistinguishableWithin (capBernGame (21 / 32) hp₀ true) (capBernGame (1 / 4) hp₂ false)
      withinMinCap (fun _ _ => 37 / 64) := by
  have hp₁ : (19 / 48 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
  have hcompBound : (fun (_ : ℕ) (_ : Budget) =>
      ((3 / 2 : ℝ≥0) * (4 / 3) - 1 + ((3 / 2) * (1 / 16) + 1 / 16)) /
        ((3 / 2 : ℝ≥0) * (4 / 3))) = fun _ _ => 37 / 64 := by
    funext _ _; apply NNReal.eq
    have h12 : (1 : ℝ≥0) ≤ (3 / 2 : ℝ≥0) * (4 / 3) := NNReal.coe_le_coe.mp (by norm_num)
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub h12, NNReal.coe_mul, NNReal.coe_one]
    norm_num
  rw [← hcompBound]
  exact indistinguishableWithin_div_of_output_comparisons_comp
    _ (capBernGame (19 / 48) hp₁ false) _ withinMinCap
    (fun _ _ => 3 / 2) (fun _ _ => 1 / 16) (fun _ _ => 4 / 3) (fun _ _ => 1 / 16)
    (fun _ _ => one_le_three_halves) (fun _ _ => one_le_four_thirds)
    (fun n b adv hw => (capBern_hop01 n b adv hw).1)
    (fun n b adv hw => (capBern_hop01 n b adv hw).2)
    (fun n b adv hw => (capBern_hop12 n b adv hw).1)
    (fun n b adv hw => (capBern_hop12 n b adv hw).2)

example :
    have hp₀ : (21 / 32 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    have hp₂ : (1 / 4 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    IndistinguishableWithin (capBernGame (21 / 32) hp₀ true) (capBernGame (1 / 4) hp₂ false)
      withinMinCap (fun _ _ => 43 / 64) := by
  have hp₁ : (19 / 48 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
  let hyb : ℕ → (ℕ → ℕ) → ℕ → Game
    | 0, adv, n => capBernGame (21 / 32) (NNReal.coe_le_coe.mp (by norm_num)) true adv n
    | 1, adv, n => capBernGame (19 / 48) hp₁ false adv n
    | _, adv, n => capBernGame (1 / 4) (NNReal.coe_le_coe.mp (by norm_num)) false adv n
  have h0 : ((3 / 2 : ℝ≥0) - 1 + 1 / 16) / (3 / 2 : ℝ≥0) = 3 / 8 := by
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub one_le_three_halves, NNReal.coe_one]
    norm_num
  have h1 : ((4 / 3 : ℝ≥0) - 1 + 1 / 16) / (4 / 3 : ℝ≥0) = 19 / 64 := by
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub one_le_four_thirds, NNReal.coe_one]
    norm_num
  have hhybSum : (fun (_ : ℕ) (_ : Budget) => ∑ i ∈ Finset.range 2,
      ((if i = 0 then (3 / 2 : ℝ≥0) else 4 / 3) - 1 + 1 / 16) /
        (if i = 0 then (3 / 2 : ℝ≥0) else 4 / 3)) = fun _ _ => 43 / 64 := by
    funext _ _
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [h0, h1]
  rw [← hhybSum]
  exact indistinguishableWithin_hybrid_div_of_output_comparisons hyb (fun _ => 2) withinMinCap
    (fun _ _ i => if i = 0 then 3 / 2 else 4 / 3) (fun _ _ _ => 1 / 16)
    (fun _ _ i _ => by split_ifs <;> [exact one_le_three_halves; exact one_le_four_thirds])
    (fun n b i hi adv hw => by
      interval_cases i
      · exact (capBern_hop01 n b adv hw).1
      · exact (capBern_hop12 n b adv hw).1)
    (fun n b i hi adv hw => by
      interval_cases i
      · exact (capBern_hop01 n b adv hw).2
      · exact (capBern_hop12 n b adv hw).2)

example :
    SuccWithin (capBernGame (1 / 2 : ℝ≥0) (NNReal.coe_le_coe.mp (by norm_num)) true)
      withinMinCap (fun _ _ => 7 / 8) := by
  have hp₂ : (1 / 4 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
  have hSuccIdeal :
      SuccWithin (capBernGame (1 / 4 : ℝ≥0) hp₂ false) withinMinCap (fun _ _ => 1 / 4) := by
    intro n b adv hw
    have hn : adv n ≤ n := hw.trans (min_le_left n b.cap)
    simp [capBernGame, hn, succProbability_bernGame]
  have hSuccStep : ∀ n b adv, withinMinCap n b adv →
      (capBernGame (1 / 2 : ℝ≥0) (NNReal.coe_le_coe.mp (by norm_num)) true adv n).succProbability ≤
        (3 / 2 : ℝ≥0) * (capBernGame (1 / 4 : ℝ≥0) hp₂ false adv n).succProbability + 1 / 2 := by
    intro n b adv hw
    have hn : adv n ≤ n := hw.trans (min_le_left n b.cap)
    simp only [capBernGame, hn, ↓reduceIte, succProbability_bernGame]
    exact NNReal.coe_le_coe.mp (by norm_num)
  have hSuccVal : (fun (_ : ℕ) (_ : Budget) => (3 / 2 : ℝ≥0) * (1 / 4) + 1 / 2) =
      fun _ _ => 7 / 8 := by
    funext _ _; apply NNReal.eq; norm_num
  rw [← hSuccVal]
  exact succWithin_of_multiplicative_comparison hSuccIdeal hSuccStep

example :
    IndistinguishableWithin (fun adv n => capBernGame 1 le_rfl true adv n)
        (fun adv n => (capAbortIdeal adv n).map (· == some true))
        withinMinCap (fun _ _ => 1 / 2) := by
  have hdiv : (fun (_ : ℕ) (_ : Budget) => ((3 / 2 : ℝ≥0) - 1 + 1 / 4) / (3 / 2 : ℝ≥0)) =
      fun _ _ => 1 / 2 := by
    funext _ _; apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub one_le_three_halves, NNReal.coe_one]
    norm_num
  rw [← hdiv]
  refine indistinguishableWithin_div_of_multiplicative_comparisons _ capAbortIdeal withinMinCap
    (fun _ _ => 3 / 2) (fun _ _ => 1 / 4) (fun _ _ => one_le_three_halves) ?_ ?_
  · intro n b adv hw
    have hn : adv n ≤ n := hw.trans (min_le_left n b.cap)
    simp only [capBernGame, capAbortIdeal, hn, ↓reduceIte, bernGame]
    exact NNReal.coe_le_coe.mp (by
      simp only [NNReal.coe_add, NNReal.coe_mul, succProbability, PMF.ofFintype_apply,
        Bool.cond_true, ENNReal.coe_one, ENNReal.toNNReal_one, quarterAbortIdeal_true,
        ENNReal.toNNReal_coe]
      norm_num)
  · intro n b adv hw
    have hn : adv n ≤ n := hw.trans (min_le_left n b.cap)
    simp only [capBernGame, capAbortIdeal, hn, ↓reduceIte, bernGame]
    exact NNReal.coe_le_coe.mp (by
      simp only [NNReal.coe_add, NNReal.coe_mul, failProbability, succProbability,
        PMF.ofFintype_apply, Bool.cond_false, ENNReal.coe_one, tsub_self, ENNReal.toNNReal_zero,
        quarterAbortIdeal_false, ENNReal.toNNReal_coe]
      norm_num)

/-! ### 3. Adversary-dependent asymptotic bridge and necessity refutations -/

example :
    let p : ℕ → ℝ≥0 := fun n => 1 - 1 / (2 : ℝ≥0) ^ n
    have hp : ∀ n, p n ≤ 1 := fun _ => tsub_le_self
    Indistinguishable (fun adv n => capBernGame 1 le_rfl true adv n)
      (fun adv n => capBernGame (p n) (hp n) false adv n)
      (fun adv => ∃ B : ℕ, ∀ n, adv n ≤ B) := by
  intro p hp
  let polySched : (ℕ → Budget) → Prop := fun b => ∃ B : ℕ, ∀ n, (b n).cap ≤ B
  have hsched : ∀ adv : ℕ → ℕ, (∃ B : ℕ, ∀ n, adv n ≤ B) →
      ∃ b : ℕ → Budget, polySched b ∧ ∀ᶠ n in Filter.atTop, withinMinCap n (b n) adv := by
    rintro adv ⟨B, hB⟩
    refine ⟨fun _ => ⟨B⟩, ⟨B, fun _ => le_rfl⟩, Filter.eventually_atTop.2 ⟨B, fun n hn => ?_⟩⟩
    exact le_min ((hB n).trans hn) (hB n)
  have hρ : ∀ n (_ : Budget), (1 : ℝ≥0) ≤ 1 + 1 / (2 : ℝ≥0) ^ n := fun _ _ =>
    le_add_of_nonneg_right zero_le
  have hneg : ∀ b : ℕ → Budget, polySched b →
      Negligible fun n =>
        ((1 + 1 / (2 : ℝ≥0) ^ n : ℝ≥0) - 1 + 1 / (2 : ℝ≥0) ^ n) /
          (1 + 1 / (2 : ℝ≥0) ^ n) := by
    intro _ _
    have hle : ∀ n : ℕ,
        (((1 + 1 / (2 : ℝ≥0) ^ n : ℝ≥0) - 1 + 1 / (2 : ℝ≥0) ^ n) /
          (1 + 1 / (2 : ℝ≥0) ^ n)) ≤ 2 / (2 : ℝ≥0) ^ n := fun n => by
      refine (div_le_self zero_le (hρ n ⟨0⟩)).trans (le_of_eq ?_)
      rw [add_tsub_cancel_left]
      apply NNReal.eq
      simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat]
      ring
    exact negligible_of_eventually_le (by simpa using negligible_const_div_two_pow 2)
      (Filter.Eventually.of_forall hle)
  refine indistinguishable_div_of_output_comparisons polySched
    (fun n _ => 1 + 1 / (2 : ℝ≥0) ^ n) (fun n _ => 1 / (2 : ℝ≥0) ^ n) hρ ?_ ?_ hsched hneg
  · intro n b adv hw
    have hn : adv n ≤ n := hw.trans (min_le_left n b.cap)
    simp only [capBernGame, hn, ↓reduceIte, succProbability_bernGame]
    have h1 : (1 : ℝ≥0) = (1 + 1 / (2 : ℝ≥0) ^ n) * (1 - 1 / (2 : ℝ≥0) ^ n) +
        (1 / (2 : ℝ≥0) ^ n) ^ 2 := by
      apply NNReal.eq
      have h2le : (1 / (2 : ℝ≥0) ^ n : ℝ≥0) ≤ 1 :=
        div_le_one_of_le₀ (one_le_pow₀ (NNReal.coe_le_coe.mp (by norm_num))) zero_le
      simp only [NNReal.coe_one, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
        NNReal.coe_sub h2le, NNReal.coe_pow, NNReal.coe_ofNat]
      ring
    have hsq : ((1 / (2 : ℝ≥0) ^ n) ^ 2 : ℝ≥0) ≤ 1 / (2 : ℝ≥0) ^ n := by
      have h2le : (1 / (2 : ℝ≥0) ^ n : ℝ≥0) ≤ 1 :=
        div_le_one_of_le₀ (one_le_pow₀ (NNReal.coe_le_coe.mp (by norm_num))) zero_le
      rw [sq]
      exact mul_le_of_le_one_right zero_le h2le
    have hadv1 : (1 : ℝ≥0) ≤ (1 + 1 / (2 : ℝ≥0) ^ n) * p n + 1 / (2 : ℝ≥0) ^ n := by
      dsimp only [p]
      calc (1 : ℝ≥0)
          = (1 + 1 / (2 : ℝ≥0) ^ n) * (1 - 1 / (2 : ℝ≥0) ^ n) + (1 / (2 : ℝ≥0) ^ n) ^ 2 := h1
        _ ≤ (1 + 1 / (2 : ℝ≥0) ^ n) * (1 - 1 / (2 : ℝ≥0) ^ n) + 1 / (2 : ℝ≥0) ^ n :=
            add_le_add le_rfl hsq
    exact (succProbability_bernGame 1 le_rfl).le.trans hadv1
  · intro n b adv hw
    have hn : adv n ≤ n := hw.trans (min_le_left n b.cap)
    simp only [capBernGame, hn, ↓reduceIte, failProbability_bernGame, tsub_self]
    exact zero_le

example :
    ¬ IndistinguishableWithin (fun adv n => capBernGame 1 le_rfl true adv n)
        (fun adv n => capBernGame (1 / 2 : ℝ≥0) (NNReal.coe_le_coe.mp (by norm_num)) false adv n)
        (fun (_ : ℕ) (_ : Budget) (_ : ℕ → ℕ) => True) (fun _ _ => 1 / 2) ∧
      ¬ IndistinguishableWithin (fun (_ : ℕ → ℕ) (_ : ℕ) => PMF.pure false)
        (fun _ _ => PMF.pure true) withinMinCap (fun _ _ => 3 / 4) ∧
      ¬ IndistinguishableWithin (fun (_ : ℕ → ℕ) (_ : ℕ) => PMF.pure true)
        (fun _ _ => PMF.pure false) withinMinCap (fun _ _ => 3 / 4) ∧
      ¬ IndistinguishableWithin (fun (_ : ℕ → ℕ) (_ : ℕ) => PMF.pure true)
        (fun _ _ => (PMF.pure (none : Option Bool)).map (· == some true))
        withinMinCap (fun _ _ => 3 / 4) ∧
      ¬ IndistinguishableWithin (fun (_ : ℕ → ℕ) (_ : ℕ) => PMF.pure false)
        (fun _ _ => quarterAbortIdeal.map (· == some true))
        withinMinCap (fun _ _ => 1 / 4) := by
  have h1 : (1 / 2 : ℝ≥0) < advantage
      (capBernGame 1 le_rfl true (fun _ => 1) 0)
      (capBernGame (1 / 2 : ℝ≥0) (NNReal.coe_le_coe.mp (by norm_num)) false (fun _ => 1) 0) := by
    simp only [capBernGame, show ¬ (1 : ℕ) ≤ 0 by decide, ↓reduceIte,
      advantage_pure_of_ne (by decide : true ≠ false)]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  have hw0 : withinMinCap 0 ⟨0⟩ (fun _ => 0) := by simp [withinMinCap]
  have hft : (3 / 4 : ℝ≥0) < advantage (PMF.pure false) (PMF.pure true) := by
    rw [advantage_pure_of_ne (by decide : false ≠ true)]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  have htf : (3 / 4 : ℝ≥0) < advantage (PMF.pure true) (PMF.pure false) := by
    rw [advantage_pure_of_ne (by decide : true ≠ false)]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  have hnone : (3 / 4 : ℝ≥0) <
      advantage (PMF.pure true) ((PMF.pure (none : Option Bool)).map (· == some true)) := by
    have hm : (PMF.pure (none : Option Bool)).map (· == some true) = PMF.pure false := by simp
    rw [hm, advantage_pure_of_ne (by decide : true ≠ false)]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  have hq :
      (1 / 4 : ℝ≥0) < advantage (PMF.pure false) (quarterAbortIdeal.map (· == some true)) := by
    rw [advantage_pure_false_left, succProbability, quarterAbortIdeal_true, ENNReal.toNNReal_coe]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  exact ⟨IndistinguishableWithin.not_of_lt 0 (⟨0⟩ : Budget) (fun _ => 1) trivial h1,
    IndistinguishableWithin.not_of_lt 0 ⟨0⟩ (fun _ => 0) hw0 hft,
    IndistinguishableWithin.not_of_lt 0 ⟨0⟩ (fun _ => 0) hw0 htf,
    IndistinguishableWithin.not_of_lt 0 ⟨0⟩ (fun _ => 0) hw0 hnone,
    IndistinguishableWithin.not_of_lt 0 ⟨0⟩ (fun _ => 0) hw0 hq⟩

example :
    ¬ Indistinguishable (fun adv n => capBernGame 1 le_rfl true adv n)
        (fun adv n => capBernGame (1 / 2 : ℝ≥0) (NNReal.coe_le_coe.mp (by norm_num)) false adv n)
        (fun _ => True) := by
  intro hind
  have hadv : ∀ n, advantage (capBernGame 1 le_rfl true (fun k => k + 1) n)
      (capBernGame (1 / 2 : ℝ≥0) (NNReal.coe_le_coe.mp (by norm_num)) false (fun k => k + 1) n) =
      1 := fun n => by
    have hn : ¬ n + 1 ≤ n := Nat.not_succ_le_self n
    simp only [capBernGame, hn, ↓reduceIte, advantage_pure_of_ne (by decide : true ≠ false)]
  have hneg := hind (fun k => k + 1) trivial
  simp_rw [hadv] at hneg
  exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) hneg

example :
    ∃ real ideal : Game,
      ¬ IndistinguishableWithin (fun (_ : ℕ → ℕ) (_ : ℕ) => real) (fun _ _ => ideal)
        withinMinCap (fun _ _ => 7 / 16) := by
  obtain ⟨real, ideal, _, _, hadv⟩ := exists_advantage_eq_div_of_output_comparisons
    (3 / 2 : ℝ≥0) (1 / 4 : ℝ≥0) one_le_three_halves (NNReal.coe_le_coe.mp (by norm_num))
  have hval : ((3 / 2 : ℝ≥0) - 1 + 1 / 4) / (3 / 2 : ℝ≥0) = 1 / 2 := by
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub one_le_three_halves, NNReal.coe_one]
    norm_num
  have hlt : (7 / 16 : ℝ≥0) < advantage real ideal := by
    rw [hadv, hval]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  exact ⟨real, ideal,
    IndistinguishableWithin.not_of_lt 0 ⟨0⟩ (fun _ => 0) (by simp [withinMinCap]) hlt⟩

end CslibFrontierTests.Crypto.ConcreteGameMultiplicative
