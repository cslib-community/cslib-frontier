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
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Concrete-Security Tests for Padded Generators (`GeneratorPaddingConcrete`)

Non-vacuous finite-parameter checks for
`CslibFrontier.Crypto.Computational.GeneratorPaddingConcrete` (`Cslib.Crypto.GeneratorPadding`),
`CslibFrontier.Crypto.Computational.Control` (`Cslib.Crypto`), and shared `samplePrepare*`
composition in `CslibFrontier.Computability.Probabilistic.ControlTime.Composition`:
1. Statistical `CloseTo` lifts (`closeTo_ideal_padding`, `closeTo_generate_of_closeTo`,
   `seedBits = 2`, `outputBits = 3`, `commonBits = 4`) and `ne_ideal_distribution_of_le`
   (`outputBits = 2 ≤ 2 = seedBits ≤ 4 = commonBits`).
2. Finite-control reductions (`WithinDistinguisherControl`, `samplePrepareSteps`,
   `samplePrepareControlProfile`, `polynomiallyBounded_samplePrepareSteps`,
   `exists_withinControlProfile_samplePrepare`, `exists_withinControlProfile_test`,
   `indistinguishableWithin_of_control`, `indistinguishable_of_controlWithin`) instantiated both
   unconditionally on `false :: seed` (giving `advantage ≤ 1 / 2` and sharp `not_of_lt` refutation
   at `< 1 / 2` witnessed by an explicit `WithinDistinguisherControl` adversary) and unconditionally
   on `List.reverse`-ensemble recovery, plus zero-state non-vacuity and exact `= 1` finite-control
   refutation when `seedBits < outputBits` fails (`generator = id`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteGeneratorPadding

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.GeneratorPadding Cslib.Probability
open Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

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
    (do
      let word ← uniformList 2
      (uniformList 2).map fun padding => (word ++ padding).take 5) ≠ uniformList 5 :=
  ⟨closeTo_ideal_padding 2 3 4 _ (by decide) (closeTo_headFalseGen 2),
   closeTo_generate_of_closeTo 2 3 4 headFalseGen (by decide) (by decide)
     (closeTo_headFalseGen 2),
   ne_ideal_distribution_of_le (seedBits := 2) (outputBits := 2) (commonBits := 4)
     le_rfl (by decide)⟩

/-! ### 2. Unconditional finite-control bounds, PPT recovery, and sharp separations -/

private theorem distinguishingGame_map_pure_eq {n : ℕ} {g : List Bool → List Bool}
    {f : List Bool → Bool} {c : Bool}
    (h : ∀ w ∈ (uniformList n).support, f (g w) = c) :
    distinguishingGame ((uniformList n).map g) (fun w => pure (f w)) = PMF.pure c := by
  simp only [distinguishingGame_eq_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.bind_map, Function.comp_def]
  have hconst : (uniformList n).map (fun w => f (g w)) =
      (uniformList n).map (Function.const _ c) :=
    Probability.PMF.map_congr_on_support _ _ _ h
  change (uniformList n).map (fun w => f (g w)) = _
  rw [hconst, PMF.map_const]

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
      (∀ n, WithinDistinguisherControl n b headFalseDist) ∧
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
      (headFalseDist 0) = PMF.pure true :=
    distinguishingGame_map_pure_eq fun _ _ => by simp [generate, headFalseGen]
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
    ⟨b1, hb1, hw1, Game.IndistinguishableWithin.not_of_lt 0 b1 headFalseDist (hw1 0) ?_⟩⟩
  · rw [WithinDistinguisherControl, WithinControlProfile, hb] at h
    exact not_computesInControlTimeOn_zero_states h
  · rw [hadvHalf]; norm_num

example :
    ∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      (∀ n, WithinDistinguisherControl n b (lengthCheckDist (fun _ => 5))) ∧
      ¬ Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame
          ((uniformList 4).map (generate 2 4 id)) (adversary n))
        (fun adversary n => distinguishingGame (uniformList 5) (adversary n))
        WithinDistinguisherControl (fun _ _ => (9 / 10 : ℝ≥0)) := by
  obtain ⟨b2, hb2, hw2⟩ := exists_withinControlProfile_of_isPPTOn isPPT_lengthCheckFive
  have hreal : distinguishingGame ((uniformList 4).map (generate 2 4 id))
      (lengthCheckDist (fun _ => 5) 0) = PMF.pure false :=
    distinguishingGame_map_pure_eq fun seed hseed => by
      have hlen := length_of_mem_support_uniformList hseed
      have htake : (generate 2 4 id seed).length = 4 := by
        simp [generate, List.take_append_drop, hlen]
      simp [htake]
  have hideal : distinguishingGame (uniformList 5) (lengthCheckDist (fun _ => 5) 0) =
      PMF.pure true := by
    rw [← PMF.map_id (uniformList 5)]
    exact distinguishingGame_map_pure_eq fun w hw => by
      simp [length_of_mem_support_uniformList hw]
  refine ⟨b2, hb2, hw2,
    Game.IndistinguishableWithin.not_of_lt 0 b2 (lengthCheckDist (fun _ => 5)) (hw2 0) ?_⟩
  rw [hreal, hideal, Game.advantage_pure_false_left]
  simp [Game.succProbability]
  norm_num

example :
    ComputationallyIndistinguishable
      (fun n => (uniformList (n + 1)).map List.reverse)
      (fun n => uniformList (n + 1)) := by
  refine indistinguishable_of_controlWithin (ε := fun _ _ => (0 : ℝ≥0))
    (fun n _ adv _ => ?_) (fun _ _ => negligible_zero)
  have hrev : (uniformList (n + 1)).map List.reverse = uniformList (n + 1) :=
    uniformList_map_of_bijective List.reverse List.reverse_involutive.bijective
      (fun _ => List.length_reverse) (n + 1)
  dsimp only
  rw [hrev, Game.advantage_self]

example :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∃ B : ControlProfile, PolynomiallyBounded (samplePrepareSteps c d B.profile) ∧
        ∀ n, WithinDistinguisherControl n (samplePrepareControlProfile kGlue sGlue c d B)
          fun m word => test (m + 1) (2 * m + 3) (headFalseDist m) word := by
  have hs : ComputableInPolyTime (fun m : ℕ => m + 1) encUnary encUnary := by polytime
  have hc : ComputableInPolyTime (fun m : ℕ => 2 * m + 3) encUnary encUnary := by polytime
  obtain ⟨kGlue, sGlue, c, d, hc_pos, hd_pos, hmap⟩ := exists_withinControlProfile_test hs hc
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_headFalseDist
  have hsteps : PolynomiallyBounded (samplePrepareSteps c d B.profile) :=
    polynomiallyBounded_samplePrepareSteps hB
  exact ⟨kGlue, sGlue, c, d, hc_pos, hd_pos, B, hsteps,
    fun n => hmap n B headFalseDist (hw n)⟩

example :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∃ B : ControlProfile, PolynomiallyBounded (samplePrepareSteps c d B.profile) ∧
        ∀ n, WithinDistinguisherControl n (samplePrepareControlProfile kGlue sGlue c d B)
          fun m word =>
            BitString.sampleList ((2 * m + 3) - (m + 1)) >>= fun padding =>
              headFalseDist m ((word ++ padding).take ((2 * m + 3) + 1)) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) encBits
      fun x : ℕ × List Bool => BitString.sampleList ((2 * x.1 + 3) - (x.1 + 1)) := by
    realize_ppt
  let prep : (ℕ × List Bool) × List Bool → ℕ × List Bool :=
    fun z => (z.1.1, (z.1.2 ++ z.2).take ((2 * z.1.1 + 3) + 1))
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by
    realize_ppt [prep]
  obtain ⟨kGlue, sGlue, c, d, hc_pos, hd_pos, hmap⟩ :=
    exists_withinControlProfile_samplePrepare hsamp hprep
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_headFalseDist
  exact ⟨kGlue, sGlue, c, d, hc_pos, hd_pos, B, polynomiallyBounded_samplePrepareSteps hB,
    fun n => hmap n B (fun x => headFalseDist x.1 x.2) (hw n)⟩

end CslibFrontierTests.Crypto.ConcreteGeneratorPadding
