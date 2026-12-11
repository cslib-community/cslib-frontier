/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Nonuniform.AdviceConcrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Concrete-Security Tests for Advised Adversaries (`Nonuniform.AdviceConcrete`)

Concrete finite-parameter instantiations, finite-control (`StageControlBudget`) PPT-budget
equivalences, non-vacuity checks, and sharp advice separations (`= 1`, `7 / 8`, `≤ 1 / 2` vs `= 0`)
for `Cslib.Crypto.Nonuniform`:

1. **Empty-advice `{Resource}`/`{Within}` bridges (`WithinNilAdvice`):**
   `indistinguishableWithin_iff_nilAdvice` on `List.reverse`-bijected ensembles vs
   `BitString.uniformList`, and `succWithin_iff_nilAdvice` on a `1 / 8`-probability game.
2. **Finite-control PPT-budget equivalences & non-vacuous bridges:**
   `WithinControlAdviceTimeUpTo`, `WithinControlAdviceTimeUpTo.mono`,
   `not_withinControlAdviceTimeUpTo_zero_states`,
   `isPPTOn_encAdvisedInput_iff_exists_polyBounded_computesInControlTimeOn`,
   `exists_withinControlAdviceTimeUpTo_of_isPPTOn`, `gameIndistinguishable_isPPT_iff_nilAdvice`,
   `indistinguishableWithAdvice_of_controlTimeBounded_upTo` (at `auxLen := id`), and
   `inversionHardWithAdvice_of_controlTimeBounded_upTo` (non-vacuous contrapositive refutation of
   `Game.SuccWithin (inversionGame id)` against
   `ε n b = (b.states * 3 ^ b.tapes + b.steps) / 2 ^ n`).
3. **Sharp computable advice separations:** `adviceEchoAdversary`, `adviceEqDistinguisher`,
   `hiddenPointGame`, `ParameterBlindAdversary`, explicit `by realize_ppt` →
   `WithinControlAdviceTimeUpTo` witnesses combined with `Game.SuccWithin.not_of_lt` (`= 1` vs
   `< 3 / 4` and `< 9 / 10`), `1 / 8` vs `7 / 8` separation on `BitString.uniformList 3` (`< 3 / 4`)
   over `WithinControlAdviceTimeUpTo`, `= 0` at empty advice, and `Fin 2` multi-target `≤ 1` /
   `≤ 1 / 2` empty-advice impossibility.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteNonuniformAdvice

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

private def fixedTarget (n : ℕ) : List Bool :=
  if n % 2 = 0 then [true, false, true] else [false, true, false]

private def fixedAlt (n : ℕ) : List Bool :=
  if n % 2 = 0 then [false, false, true] else [true, true, false]

private theorem fixedTarget_len_poly : PolynomiallyBounded (fun n => (fixedTarget n).length) := by
  have hlen : (fun n => (fixedTarget n).length) = fun _ => 3 := funext fun n => by
    dsimp only [fixedTarget]
    split_ifs <;> decide
  rw [hlen]
  exact PolynomiallyBounded.const 3

private theorem uniformList_map_reverse (k : ℕ) :
    PMF.map List.reverse (BitString.uniformList k) = BitString.uniformList k :=
  BitString.uniformList_map_of_bijective List.reverse
    ⟨List.reverse_injective, fun x => ⟨x.reverse, List.reverse_reverse x⟩⟩
    (fun _ => List.length_reverse) k

private noncomputable def guessMatchGame (u : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let _ ← u n []
    let x ← BitString.sampleList 3
    pure (decide (x = fixedTarget n))

private theorem succProbability_guessMatchGame (u : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    Game.succProbability (guessMatchGame u n) = (1 / 8 : ℝ≥0) := by
  have hlen : (fixedTarget n).length = 3 := by
    dsimp only [fixedTarget]
    split_ifs <;> decide
  have heq : guessMatchGame u n = distinguishingGame (BitString.uniformList 3)
      (fun w => adviceEqDistinguisher ((n, fixedTarget n), w)) := by
    simp only [guessMatchGame, distinguishingGame_eq_bind, adviceEqDistinguisher, pmf_norm,
      PMF.bind_const, BitString.eval_sampleList]
  rw [heq, succProbability_uniformList_adviceEqDistinguisher n hlen]
  apply NNReal.eq
  norm_num

/-! ### 1. Empty-advice `{Resource}`/`{Within}` bridges -/

example :
    Game.IndistinguishableWithin
      (fun a n => distinguishingGame ((BitString.uniformList n).map List.reverse)
        (fun w => a ((n, []), w)))
      (fun a n => distinguishingGame (BitString.uniformList n) (fun w => a ((n, []), w)))
      (WithinNilAdvice (fun n q (u : ℕ → List Bool → ProbComp Bool) =>
        (u n []).IsQueryBounded q))
      (fun _ _ => 0) ∧
    Game.SuccWithin
      (fun a n => guessMatchGame (fun n w => a ((n, []), w)) n)
      (WithinNilAdvice (fun n q (u : ℕ → List Bool → ProbComp Bool) =>
        (u n []).IsQueryBounded q))
      (fun _ _ => (1 / 8 : ℝ≥0)) := by
  refine ⟨(indistinguishableWithin_iff_nilAdvice
      (fun u n => distinguishingGame (PMF.map List.reverse (BitString.uniformList n)) (u n))
      (fun u n => distinguishingGame (BitString.uniformList n) (u n))
      (fun n q (u : ℕ → List Bool → ProbComp Bool) => (u n []).IsQueryBounded q)
      (fun _ _ => 0)).mp fun n _ u _ => ?_,
    (succWithin_iff_nilAdvice guessMatchGame
      (fun n q (u : ℕ → List Bool → ProbComp Bool) => (u n []).IsQueryBounded q)
      (fun _ _ => (1 / 8 : ℝ≥0))).mp fun n _ u _ => ?_⟩
  · dsimp only
    rw [uniformList_map_reverse, Game.advantage_self]
  · change Game.succProbability (guessMatchGame u n) ≤ (1 / 8 : ℝ≥0)
    rw [succProbability_guessMatchGame]

/-! ### 2. Finite-control PPT-budget equivalences and non-vacuity checks -/

example :
    let u : (ℕ × List Bool) × List Bool → ProbComp Bool := fun _ => ProbComp.uniform Bool
    ¬ WithinControlAdviceTimeUpTo encBool (fun n => n) (fun _ => 0) 0 ⟨1, 0, 1⟩ u ∧
    IsPPTOn encAdvisedInput encBool u ∧
    (∃ budget : ℕ → StageControlBudget, StageControlBudget.IsPolynomial budget ∧
      ∀ n, WithinControlAdviceTimeUpTo encBool (fun m => m) (fun m => m + 1) n
        ⟨(budget n).tapes + 1, (budget n).states + 1, (budget n).steps + 1⟩ u) := by
  intro u
  have hppt : IsPPTOn encAdvisedInput encBool u := by
    unfold u
    realize_ppt
  obtain ⟨tapes, states, t, ht, hcomp⟩ :=
    isPPTOn_encAdvisedInput_iff_exists_polyBounded_computesInControlTimeOn.mp hppt
  have hrev : IsPPTOn encAdvisedInput encBool u :=
    isPPTOn_encAdvisedInput_iff_exists_polyBounded_computesInControlTimeOn.mpr
      ⟨tapes, states, t, ht, hcomp⟩
  obtain ⟨budget, hpoly, hw⟩ := exists_withinControlAdviceTimeUpTo_of_isPPTOn hrev
    PolynomiallyBounded.id (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1))
  exact ⟨not_withinControlAdviceTimeUpTo_zero_states, hrev, budget, hpoly, fun n =>
    (hw n).mono ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩⟩

example :
    Game.Indistinguishable
      (fun a n => distinguishingGame ((BitString.uniformList n).map List.reverse)
        (fun w => a ((n, []), w)))
      (fun a n => distinguishingGame (BitString.uniformList n) (fun w => a ((n, []), w)))
      (IsPPTOn encAdvisedInput encBool) ∧
    IndistinguishableWithAdvice fixedTarget
      (fun n => (BitString.uniformList n).map List.reverse) BitString.uniformList ∧
    ¬ Game.SuccWithin
      (fun a n => ProbComp.eval (inversionGame id (fun n image => a ((n, []), image)) n))
      (WithinControlAdviceTimeUpTo encBits (fun _ => 0) id)
      (fun n b => ((b.states * 3 ^ b.tapes + b.steps : ℕ) : ℝ≥0) / 2 ^ n) := by
  have hzero : Negligible (fun _ => (0 : ℝ≥0)) := by negligible
  refine ⟨(gameIndistinguishable_isPPT_iff_nilAdvice (output := encBool)
      (fun u n => distinguishingGame ((BitString.uniformList n).map List.reverse) (u n))
      (fun u n => distinguishingGame (BitString.uniformList n) (u n))).mp fun _ _ => by
        simp only [uniformList_map_reverse, Game.advantage_self]
        exact hzero,
    indistinguishableWithAdvice_of_controlTimeBounded_upTo fixedTarget_len_poly
      PolynomiallyBounded.id (ε := fun _ _ => 0)
      (fun _ _ _ _ => by
        simp only [uniformList_map_reverse, Game.advantage_self, le_rfl])
      (fun _ _ => hzero),
    fun hsucc => ?_⟩
  have hhard : InversionHardWithAdvice id (fun _ => []) :=
    inversionHardWithAdvice_of_controlTimeBounded_upTo (PolynomiallyBounded.const 0)
      PolynomiallyBounded.id hsucc fun budget hpoly => by
        have hbound : PolynomiallyBounded
            (fun n => (budget 0).states * 3 ^ (budget 0).tapes + (budget n).steps) :=
          (PolynomiallyBounded.const ((budget 0).states * 3 ^ (budget 0).tapes)).add
            hpoly.steps_poly
        simpa only [hpoly.tapes_const, hpoly.states_const] using hbound.negligible_div_two_pow
  have hinv : IsPPTOn encAdvisedInput encBits
      (fun input : (ℕ × List Bool) × List Bool => pure input.2) := by
    realize_ppt
  have hneg := hhard.inversion_negligible _ hinv
  have hone : ∀ n, Game.succProbability (ProbComp.eval
      (inversionGame id (fun _ image => pure image) n)) = 1 := fun n => by
    have heval : ProbComp.eval (inversionGame id (fun _ image => pure image) n) =
        PMF.pure true := by
      simp only [inversionGame, inversionExperiment, pmf_norm, id_eq, beq_self_eq_true]
      ext b
      cases b <;> simp
    rw [heval]
    simp [Game.succProbability]
  simp_rw [hone] at hneg
  exact not_negligible_const (c := 1) one_ne_zero hneg

/-! ### 3. Sharp computable advice separations under finite-control budgets -/

example :
    ∃ budget : ℕ → StageControlBudget, StageControlBudget.IsPolynomial budget ∧
      (∀ n, WithinControlAdviceTimeUpTo encBits (fun m => (fixedTarget m).length) (fun _ => 0) n
        (budget n) adviceEchoAdversary) ∧
      Game.succProbability (ProbComp.eval
        (hiddenPointGame fixedTarget (fun n w => adviceEchoAdversary ((n, fixedTarget n), w)) 0)) =
        1 ∧
      Game.succProbability (ProbComp.eval
        (hiddenPointGame fixedTarget (fun n w => adviceEchoAdversary ((n, []), w)) 0)) = 0 ∧
      ¬ Game.SuccWithin
        (fun a n => ProbComp.eval
          (hiddenPointGame fixedTarget (fun m w => a ((m, fixedTarget m), w)) n))
        (WithinControlAdviceTimeUpTo encBits (fun m => (fixedTarget m).length) (fun _ => 0))
        (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have hppt : IsPPTOn encAdvisedInput encBits adviceEchoAdversary := by
    unfold adviceEchoAdversary
    realize_ppt
  obtain ⟨budget, hpoly, hw⟩ := exists_withinControlAdviceTimeUpTo_of_isPPTOn hppt
    fixedTarget_len_poly (PolynomiallyBounded.const 0)
  refine ⟨budget, hpoly, hw,
    succProbability_hiddenPoint_withAdvice fixedTarget 0,
    succProbability_hiddenPoint_nilAdvice_eq_zero (by decide), ?_⟩
  refine Game.SuccWithin.not_of_lt 0 (budget 0) adviceEchoAdversary (hw 0) ?_
  rw [succProbability_hiddenPoint_withAdvice]
  norm_num

example :
    ∃ budget : ℕ → StageControlBudget, StageControlBudget.IsPolynomial budget ∧
      (∀ n, WithinControlAdviceTimeUpTo encBool (fun m => (fixedTarget m).length) (fun _ => 3) n
        (budget n) adviceEqDistinguisher) ∧
      Game.advantage
        (distinguishingGame (PMF.pure (fixedTarget 0))
          (fun w => adviceEqDistinguisher ((0, fixedTarget 0), w)))
        (distinguishingGame (PMF.pure (fixedAlt 0))
          (fun w => adviceEqDistinguisher ((0, fixedTarget 0), w))) = 1 ∧
      Game.advantage
        (distinguishingGame (PMF.pure (fixedTarget 0))
          (fun w => adviceEqDistinguisher ((0, []), w)))
        (distinguishingGame (PMF.pure (fixedAlt 0))
          (fun w => adviceEqDistinguisher ((0, []), w))) = 0 ∧
      ¬ Game.IndistinguishableWithin
        (fun a n => distinguishingGame (PMF.pure (fixedTarget n))
          (fun w => a ((n, fixedTarget n), w)))
        (fun a n => distinguishingGame (PMF.pure (fixedAlt n))
          (fun w => a ((n, fixedTarget n), w)))
        (WithinControlAdviceTimeUpTo encBool (fun m => (fixedTarget m).length) (fun _ => 3))
        (fun _ _ => (9 / 10 : ℝ≥0)) := by
  have hppt : IsPPTOn encAdvisedInput encBool adviceEqDistinguisher := by
    unfold adviceEqDistinguisher
    realize_ppt
  obtain ⟨budget, hpoly, hw⟩ := exists_withinControlAdviceTimeUpTo_of_isPPTOn hppt
    fixedTarget_len_poly (PolynomiallyBounded.const 3)
  refine ⟨budget, hpoly, hw,
    advantage_pure_withAdvice (by decide),
    advantage_pure_nilAdvice_eq_zero (by decide) (by decide), ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 0 (budget 0) adviceEqDistinguisher (hw 0) ?_
  rw [advantage_pure_withAdvice (by decide)]
  norm_num

example :
    Game.succProbability
      (distinguishingGame (BitString.uniformList 3)
        (fun w => adviceEqDistinguisher ((0, fixedTarget 0), w))) = (1 / 8 : ℝ≥0) ∧
    Game.advantage
      (distinguishingGame (PMF.pure (fixedTarget 0))
        (fun w => adviceEqDistinguisher ((0, fixedTarget 0), w)))
      (distinguishingGame (BitString.uniformList 3)
        (fun w => adviceEqDistinguisher ((0, fixedTarget 0), w))) = (7 / 8 : ℝ≥0) ∧
    Game.advantage
      (distinguishingGame (PMF.pure (fixedTarget 0))
        (fun w => adviceEqDistinguisher ((0, []), w)))
      (distinguishingGame (BitString.uniformList 3)
        (fun w => adviceEqDistinguisher ((0, []), w))) = 0 ∧
    ¬ Game.IndistinguishableWithin
      (fun a n =>
        distinguishingGame (PMF.pure (fixedTarget n)) (fun w => a ((n, fixedTarget n), w)))
      (fun a n =>
        distinguishingGame (BitString.uniformList 3) (fun w => a ((n, fixedTarget n), w)))
      (WithinControlAdviceTimeUpTo encBool (fun m => (fixedTarget m).length) (fun _ => 3))
      (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have hppt : IsPPTOn encAdvisedInput encBool adviceEqDistinguisher := by
    unfold adviceEqDistinguisher
    realize_ppt
  obtain ⟨budget, _, hw⟩ := exists_withinControlAdviceTimeUpTo_of_isPPTOn hppt
    fixedTarget_len_poly (PolynomiallyBounded.const 3)
  have hs := succProbability_uniformList_adviceEqDistinguisher (adv := fixedTarget 0)
    (len := 3) 0 (by decide)
  have ha := advantage_uniformList_withAdvice (target := fixedTarget) (len := fun _ => 3)
    (n := 0) (by decide)
  have hs8 : ((2 : ℝ≥0) ^ 3)⁻¹ = (1 / 8 : ℝ≥0) := by apply NNReal.eq; norm_num
  have ha8 : (1 : ℝ≥0) - ((2 : ℝ≥0) ^ 3)⁻¹ = (7 / 8 : ℝ≥0) := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by rw [hs8, ← NNReal.coe_le_coe]; norm_num)]
    norm_num
  refine ⟨hs.trans hs8,
    ha.trans ha8,
    advantage_uniformList_nilAdvice_eq_zero (len := fun _ => 3) (by decide) (by decide), ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 0 (budget 0) adviceEqDistinguisher (hw 0) ?_
  rw [ha, ha8]
  norm_num

example {adversary : (ℕ × List Bool) × List Bool → ProbComp (List Bool)}
    (hblind : ParameterBlindAdversary adversary) :
    (∑ i : Fin 2, Game.succProbability (ProbComp.eval
      (hiddenPointGame fixedTarget (fun n w => adversary ((n, []), w)) i.val)) ≤ 1) ∧
    (∃ i : Fin 2, Game.succProbability (ProbComp.eval
      (hiddenPointGame fixedTarget (fun n w => adversary ((n, []), w)) i.val)) ≤
      (1 / 2 : ℝ≥0)) := by
  have hdisj : ∀ i j : Fin 2, i ≠ j → fixedTarget i.val ≠ fixedTarget j.val := by decide
  have hinv : ((2 : ℕ) : ℝ≥0)⁻¹ = (1 / 2 : ℝ≥0) := by apply NNReal.eq; norm_num
  refine ⟨parameterBlind_sum_succProbability_nilAdvice_le_one hdisj hblind, ?_⟩
  simpa [hinv] using exists_succProbability_le_inv_parameterBlind_nilAdvice (by decide) hdisj hblind

end CslibFrontierTests.Crypto.ConcreteNonuniformAdvice
