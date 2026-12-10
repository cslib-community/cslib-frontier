/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GeneratorPaddingConcrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm  -- shake: keep
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Concrete-Security Tests for Padded Generators (`GeneratorPaddingConcrete`)

Non-vacuous finite-parameter checks for `Cslib.Crypto.GeneratorPaddingConcrete`:
1. Statistical `CloseTo` lifts (`seedBits = 2, outputBits = 3, commonBits = 4`) and
   `ne_ideal_distribution_of_le` (`outputBits = 2 ≤ 2 = seedBits ≤ 4 = commonBits`).
2. Exact coin-sampling & query bounds (`isCostBounded_test_iff`, `isQueryBounded_test_iff`,
   `isCostBounded_test`, `isQueryBounded_test`, `queriesSatisfy_test_binary`) with `20` vs `19`
   cost and `4` vs `3` query boundaries.
3. Finite-control reductions (`WithinDistinguisherControl`, `testControlProfile`,
   `polynomiallyBounded_testControlSteps`, `exists_withinControlProfile_test`,
   `indistinguishableWithin_of_control`, `indistinguishable_of_controlWithin`) instantiated both
   unconditionally on `false :: seed` (giving `advantage ≤ 1 / 2` and sharp `not_of_lt` refutation
   at `< 1 / 2`) and for uniform PPT recovery, plus zero-state non-vacuity and exact `= 1` finite-
   control refutation when `seedBits < outputBits` fails (`generator = id`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteGeneratorPadding

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.GeneratorPadding Cslib.Probability
open Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

private def customCoinCost (n : ℕ) : ℕ :=
  if n = 1 then 5 else 0

private noncomputable def finiteCoinAdv : List Bool → ProbComp Bool :=
  fun _ => ProbComp.uniform Bool

private theorem isCostBounded_finiteCoinAdv (w : List Bool) :
    OracleComp.IsCostBounded customCoinCost (finiteCoinAdv w) 5 := by
  change OracleComp.IsCostBounded customCoinCost
    ((fun i => (Fintype.equivFin Bool).symm (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i)) <$>
      OracleComp.query (spec := unifSpec) (Fintype.card Bool - 1)) 5
  rw [OracleComp.isCostBounded_map_iff]
  have h1 : Fintype.card Bool - 1 = 1 := by simp
  simpa [customCoinCost, h1] using
    OracleComp.IsCostBounded.query (spec := unifSpec) (cost := customCoinCost)
      (Fintype.card Bool - 1)

private theorem isQueryBounded_finiteCoinAdv : (finiteCoinAdv []).IsQueryBounded 1 := by
  change OracleComp.IsCostBounded (fun _ => 1)
    ((fun i => (Fintype.equivFin Bool).symm (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i)) <$>
      OracleComp.query (spec := unifSpec) (Fintype.card Bool - 1)) 1
  rw [OracleComp.isCostBounded_map_iff]
  have h1 : Fintype.card Bool - 1 = 1 := by simp
  simpa [h1] using OracleComp.IsCostBounded.query (spec := unifSpec) (cost := fun _ => 1)
    (Fintype.card Bool - 1)

private def headFalseGen : List Bool → List Bool :=
  fun seed => false :: seed

private def headFalseDist : Distinguisher :=
  fun _ word => pure (word.getD 0 true == false)

private def lengthCheckDist (targetLen : ℕ → ℕ) : Distinguisher :=
  fun n word => pure (decide (word.length = targetLen n))

private theorem closeTo_headFalseGen (seedBits : ℕ) :
    CloseTo ((uniformList seedBits).map headFalseGen) (uniformList (seedBits + 1))
      (1 / 2 : ℝ≥0) := by
  refine (CloseTo.of_one_sub_mul_le fun b => ?_).symm
  have hhalf : (1 : ℝ≥0∞) - ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
      rw [one_div, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, one_div]
    rw [hcoe, ENNReal.sub_half ENNReal.one_ne_top, one_div]
  rw [hhalf, uniformList_succ, PMF.bind_apply]
  have hf : (PMF.uniformOfFintype Bool) false = (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  calc
    (2 : ℝ≥0∞)⁻¹ * ((uniformList seedBits).map headFalseGen) b =
        (PMF.uniformOfFintype Bool) false * ((uniformList seedBits).map (List.cons false)) b := by
      rw [hf]; rfl
    _ ≤ ∑' bit : Bool, (PMF.uniformOfFintype Bool) bit *
        ((uniformList seedBits).map (List.cons bit)) b :=
      le_tsum (f := fun bit : Bool => (PMF.uniformOfFintype Bool) bit *
        ((uniformList seedBits).map (List.cons bit)) b) false

/-! ### 1. Statistical `CloseTo` lifts and necessity of `seedBits < outputBits` -/

example :
    CloseTo
      (((uniformList 2).map headFalseGen).bind fun word =>
        (uniformList 2).map fun padding => (word ++ padding).take 5)
      (uniformList 5) ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo ((uniformList 4).map (generate 2 4 headFalseGen)) (uniformList 5)
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    Game.advantage
      (distinguishingGame ((uniformList 4).map (generate 2 4 headFalseGen)) (headFalseDist 0))
      (distinguishingGame (uniformList 5) (headFalseDist 0)) ≤ (1 / 2 : ℝ≥0) ∧
    Game.advantage
      (distinguishingGame ((uniformList 4).map (generate 2 4 headFalseGen)) (headFalseDist 1))
      (distinguishingGame (uniformList 5) (headFalseDist 1)) ≤ (1 / 2 : ℝ≥0) ∧
    (do
      let word ← uniformList 2
      (uniformList 2).map fun padding => (word ++ padding).take 5) ≠ uniformList 5 :=
  ⟨closeTo_ideal_padding 2 3 4 _ (by decide) (closeTo_headFalseGen 2),
   closeTo_generate_of_closeTo 2 3 4 headFalseGen (by decide) (by decide)
     (closeTo_headFalseGen 2),
   indistinguishableWithin_level_of_closeTo (Resource := Unit) 2 3 4 headFalseGen
     (by decide) (by decide) (fun _ _ _ => True) (closeTo_headFalseGen 2)
     0 () (headFalseDist 0) trivial,
   indistinguishableWithin_of_closeTo (Resource := Unit)
     (seedBits := fun n => n + 1) (outputBits := fun n => n + 2) (commonBits := fun n => n + 3)
     (generator := fun _ => headFalseGen) (fun _ _ _ => True)
     (fun n => by omega) (fun n => by omega) (fun n => closeTo_headFalseGen (n + 1))
     1 () headFalseDist trivial,
   ne_ideal_distribution_of_le (seedBits := 2) (outputBits := 2) (commonBits := 4)
     le_rfl (by decide)⟩

/-! ### 2. Exact coin-sampling & query-cost characterizations (`seedBits = 2, commonBits = 5`) -/

example :
    OracleComp.IsCostBounded customCoinCost (test 2 5 finiteCoinAdv [false, true]) 20 ∧
      ¬ OracleComp.IsCostBounded customCoinCost (test 2 5 finiteCoinAdv [false, true]) 19 ∧
      (test 2 5 finiteCoinAdv [false, true]).IsQueryBounded 4 ∧
      ¬ (test 2 5 finiteCoinAdv [false, true]).IsQueryBounded 3 ∧
      OracleComp.QueriesSatisfy (· = 1) (test 2 5 finiteCoinAdv [false, true]) := by
  refine ⟨isCostBounded_test customCoinCost 2 5 finiteCoinAdv isCostBounded_finiteCoinAdv _,
    fun h19 => ?_, isQueryBounded_test 2 5 finiteCoinAdv (fun _ => isQueryBounded_finiteCoinAdv) _,
    fun h3 => ?_,
    queriesSatisfy_test_binary 2 5 finiteCoinAdv
      (fun _ => (OracleComp.queriesSatisfy_map_iff _ _).mpr
        (OracleComp.QueriesSatisfy.query rfl)) _⟩
  · obtain ⟨_, hcont⟩ :=
      (isCostBounded_test_iff customCoinCost 2 5 finiteCoinAdv [false, true] 19).mp
      h19
    have hc : OracleComp.IsCostBounded customCoinCost (finiteCoinAdv [false, true, false]) 4 :=
      hcont [false, false, false] rfl
    have hle : customCoinCost (Fintype.card Bool - 1) ≤ 4 :=
      (OracleComp.IsCostBounded.liftBind_iff.mp hc).1
    simp only [Fintype.card_bool, customCoinCost] at hle
    norm_num at hle
  · obtain ⟨_, hcont⟩ := (isQueryBounded_test_iff 2 5 finiteCoinAdv [false, true] 3).mp h3
    have hc : (finiteCoinAdv [false, true, false]).IsQueryBounded 0 :=
      hcont [false, false, false] rfl
    have hle := (OracleComp.IsCostBounded.liftBind_iff.mp hc).1
    omega

/-! ### 3. Unconditional finite-control bounds, PPT recovery, and sharp separations -/

private theorem isPPT_headFalseDist : IsPPT encBool headFalseDist := by
  have hdet : ComputableInPolyTime (fun x : ℕ × List Bool => x.2.getD 0 true == false)
      (encProd encUnary encBits) encBool := by
    realize_ppt
  exact hdet.isPPTOn

private theorem isPPT_lengthCheckFive : IsPPT encBool (lengthCheckDist (fun _ => 5)) := by
  have hdet : ComputableInPolyTime (fun x : ℕ × List Bool => decide (x.2.length = 5))
      (encProd encUnary encBits) encBool := by
    realize_ppt
  exact hdet.isPPTOn

example :
    (∀ (n : ℕ) (b : ControlProfile), b.states = 0 →
      ¬ WithinDistinguisherControl n b headFalseDist) ∧
    Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList 4).map (generate 2 4 headFalseGen)) (adversary n))
      (fun adversary n => distinguishingGame (uniformList 5) (adversary n))
      WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    (∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      ¬ Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame
          ((uniformList 4).map (generate 2 4 headFalseGen)) (adversary n))
        (fun adversary n => distinguishingGame (uniformList 5) (adversary n))
        WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0))) := by
  have hs : ComputableInPolyTime (fun _ : ℕ => (2 : ℕ)) encUnary encUnary := by polytime
  have hc : ComputableInPolyTime (fun _ : ℕ => (4 : ℕ)) encUnary encUnary := by polytime
  have hraw : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame ((uniformList 2).map headFalseGen) (adversary n))
      (fun adversary n => distinguishingGame (uniformList 3) (adversary n))
      WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0)) := fun n _ adv _ =>
    Game.advantage_bind_le_of_closeTo (closeTo_headFalseGen 2) _
  obtain ⟨_, _, _, _, _, _, hctrl⟩ :=
    indistinguishableWithin_of_control (seedBits := fun _ => 2) (outputBits := fun _ => 3)
      (commonBits := fun _ => 4) hs hc (fun _ => by decide) (fun _ => by decide) hraw
  obtain ⟨b1, hb1, hw1⟩ := exists_withinControlProfile_of_isPPTOn isPPT_headFalseDist
  have hreal : distinguishingGame ((uniformList 4).map (generate 2 4 headFalseGen))
      (headFalseDist 0) = PMF.pure true := by
    simp only [distinguishingGame_eq_bind, headFalseDist, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
    have hconst : (uniformList 4).map (fun seed =>
        ((generate 2 4 headFalseGen seed).getD 0 true == false)) =
        (uniformList 4).map (Function.const _ true) :=
      Probability.PMF.map_congr_on_support _ _ _ fun seed _ => by
        simp [generate, headFalseGen]
    change (uniformList 4).map (fun seed =>
      ((generate 2 4 headFalseGen seed).getD 0 true == false)) = _
    rw [hconst, PMF.map_const]
  have hideal : distinguishingGame (uniformList 5) (headFalseDist 0) =
      PMF.uniformOfFintype Bool := by
    have hdec : ∀ (bit : Bool) (tail : List Bool),
        ((bit :: tail).getD 0 true == false) = !bit := fun bit _ => by
      cases bit <;> rfl
    rw [uniformList_succ]
    simp only [pmf_norm, distinguishingGame_eq_bind, headFalseDist, hdec, PMF.bind_const]
    exact PMF.uniformOfFintype_map_equiv ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩
  have hadvHalf : Game.advantage
      (distinguishingGame ((uniformList 4).map (generate 2 4 headFalseGen)) (headFalseDist 0))
      (distinguishingGame (uniformList 5) (headFalseDist 0)) = (1 / 2 : ℝ≥0) := by
    rw [hreal, hideal, Game.advantage_pure_true_left, Game.failProbability_eq]
    apply NNReal.eq
    have htrue : (PMF.uniformOfFintype Bool true).toReal = 1 / 2 := by
      rw [PMF.uniformOfFintype_apply, Fintype.card_bool]
      norm_num
    rw [NNReal.coe_sub (Game.succProbability_le_one _), Game.coe_succProbability, htrue]
    norm_num
  refine ⟨fun n b hb h => ?_, hctrl,
    ⟨b1, hb1, Game.IndistinguishableWithin.not_of_lt 0 b1 headFalseDist (hw1 0) ?_⟩⟩
  · rw [WithinDistinguisherControl, WithinControlProfile, hb] at h
    exact not_computesInControlTimeOn_zero_states h
  · rw [hadvHalf]; norm_num

example :
    ∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      ¬ Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame
          ((uniformList 4).map (generate 2 4 id)) (adversary n))
        (fun adversary n => distinguishingGame (uniformList 5) (adversary n))
        WithinDistinguisherControl (fun _ _ => (9 / 10 : ℝ≥0)) := by
  obtain ⟨b2, hb2, hw2⟩ := exists_withinControlProfile_of_isPPTOn isPPT_lengthCheckFive
  have hreal : distinguishingGame ((uniformList 4).map (generate 2 4 id))
      (lengthCheckDist (fun _ => 5) 0) = PMF.pure false := by
    simp only [distinguishingGame_eq_bind, lengthCheckDist, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
    have hconst : (uniformList 4).map (fun seed =>
        decide ((generate 2 4 id seed).length = 5)) =
        (uniformList 4).map (Function.const _ false) :=
      Probability.PMF.map_congr_on_support _ _ _ fun seed hseed => by
        have hlen := length_of_mem_support_uniformList hseed
        have htake : (generate 2 4 id seed).length = 4 := by
          simp [generate, List.take_append_drop, hlen]
        simp [htake]
    change (uniformList 4).map (fun seed => decide ((generate 2 4 id seed).length = 5)) = _
    rw [hconst, PMF.map_const]
  have hideal : distinguishingGame (uniformList 5) (lengthCheckDist (fun _ => 5) 0) =
      PMF.pure true := by
    simp only [distinguishingGame_eq_bind, lengthCheckDist, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind]
    have hconst : (uniformList 5).map (fun w => decide (w.length = 5)) =
        (uniformList 5).map (Function.const _ true) :=
      Probability.PMF.map_congr_on_support _ _ _ fun w hw => by
        simp [length_of_mem_support_uniformList hw]
    change (uniformList 5).map (fun w => decide (w.length = 5)) = _
    rw [hconst, PMF.map_const]
  refine ⟨b2, hb2,
    Game.IndistinguishableWithin.not_of_lt 0 b2 (lengthCheckDist (fun _ => 5)) (hw2 0) ?_⟩
  rw [hreal, hideal, Game.advantage_pure_false_left]
  simp [Game.succProbability]
  norm_num

example {seedBits outputBits commonBits : ℕ → ℕ} {generator : ℕ → List Bool → List Bool}
    (hseedBits : ComputableInPolyTime seedBits encUnary encUnary)
    (hcommon : ComputableInPolyTime commonBits encUnary encUnary)
    (hfits : ∀ n, seedBits n ≤ commonBits n) (hexpands : ∀ n, seedBits n < outputBits n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hraw : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList (seedBits n)).map (generator n)) (adversary n))
      (fun adversary n => distinguishingGame (uniformList (outputBits n)) (adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    Game.advantage
      (distinguishingGame
        ((uniformList (commonBits 0)).map
          (generate (seedBits 0) (commonBits 0) (generator 0))) (headFalseDist 0))
      (distinguishingGame (uniformList (commonBits 0 + 1)) (headFalseDist 0)) =
    Game.advantage
      (distinguishingGame ((uniformList (seedBits 0)).map (generator 0))
        (test (seedBits 0) (commonBits 0) (headFalseDist 0)))
      (distinguishingGame (uniformList (outputBits 0))
        (test (seedBits 0) (commonBits 0) (headFalseDist 0))) ∧
    ComputationallyIndistinguishable
      (fun n => (uniformList (commonBits n)).map
        (generate (seedBits n) (commonBits n) (generator n)))
      (fun n => uniformList (commonBits n + 1)) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hctrl⟩ :=
    indistinguishableWithin_of_control hseedBits hcommon hfits hexpands hraw
  refine ⟨advantage_distinguishingGame_eq (seedBits 0) (outputBits 0) (commonBits 0)
      (generator 0) (headFalseDist 0) (hfits 0) (hexpands 0),
    indistinguishable_of_controlWithin hctrl fun B hB =>
      hneg (testControlProfile kGlue sGlue c d B) (polynomiallyBounded_testControlSteps hB)⟩

example :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∃ B : ControlProfile, PolynomiallyBounded (testControlProfile kGlue sGlue c d B).profile ∧
        ∀ n, WithinDistinguisherControl n (testControlProfile kGlue sGlue c d B)
          fun m word => test (m + 1) (2 * m + 3) (headFalseDist m) word := by
  have hs : ComputableInPolyTime (fun m : ℕ => m + 1) encUnary encUnary := by polytime
  have hc : ComputableInPolyTime (fun m : ℕ => 2 * m + 3) encUnary encUnary := by polytime
  obtain ⟨kGlue, sGlue, c, d, hc_pos, hd_pos, hmap⟩ := exists_withinControlProfile_test hs hc
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_headFalseDist
  have hsteps : PolynomiallyBounded (testControlSteps c d B.profile) :=
    polynomiallyBounded_testControlSteps hB
  exact ⟨kGlue, sGlue, c, d, hc_pos, hd_pos, B, hsteps,
    fun n => hmap n B headFalseDist (hw n)⟩

end CslibFrontierTests.Crypto.ConcreteGeneratorPadding
