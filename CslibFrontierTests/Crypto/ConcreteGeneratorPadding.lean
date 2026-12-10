/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GeneratorPaddingConcrete
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Concrete-Security Tests for Padded Generators (`GeneratorPaddingConcrete`)

Concrete finite-parameter instantiations, exact coin-budget bounds, conditional concrete
reductions, asymptotic PPT recovery, and hypothesis-necessity separations (`< 1` and `= 1`) for
`Cslib.Crypto.GeneratorPadding`:

1. **Statistical `CloseTo` lifts (`seedBits = 2, outputBits = 3, commonBits = 4`):** tight
   `1 / 2` statistical closeness for `headFalseGenerator`, lifted through `closeTo_ideal_padding`,
   `closeTo_generate_of_closeTo`, `indistinguishableWithin_level_of_closeTo`, and
   `indistinguishableWithin_of_closeTo` (plus `0`-distance uniform ideal padding).
2. **Exact coin-sampling & query budgets (`seedBits = 2, commonBits = 5`):** tight `20`-cost vs
   `19`-failure and `4`-query vs `3`-failure checks via `isCostBounded_test_iff`,
   `isQueryBounded_test_iff`, `isCostBounded_test`, `isQueryBounded_test`,
   `queriesSatisfy_test_binary`, `withinCoinCost_test`, and `withinCoinQueries_test`.
3. **Concrete reductions & asymptotic lifts:** `advantage_distinguishingGame_eq` at `(2, 3, 4)`,
   nontrivial `WithinCoinQueries` reductions (`indistinguishableWithin_level_of_reduction`,
   `indistinguishableWithin_generate_of_reduction`, `indistinguishableWithin_withinCoinCost`,
   `indistinguishableWithin_withinCoinQueries`) with concrete `mapRes _ q = 3 + q`, and
   polynomial schedules (`n + 1`, `2 * n + 3`) for `indistinguishableWithAdvice`,
   `indistinguishable`, `nonuniformlyIndistinguishable`, and `indistinguishable_prg_padding`.
4. **Sharp separations (`= 1`, `15 / 16`, `1 / 2`):**
   - `commonBits = 2 < 4 = seedBits` with `exactLengthOrEmpty`: `0`-overhead raw preservation,
     exact advantage `= 1`, refuting `ε = 3 / 4 < 1` over finite coin budgets and `{Within}`;
   - `seedBits = 2 = outputBits ≤ 4 = commonBits` with `id`: `ne_ideal_distribution_of_le`,
     exact advantage `= 1`, refuting `ε = 9 / 10 < 1` while `id` is `0`-uniform;
   - `headFalseGenerator` at `(2, 4)`: exact advantage `= 1 / 2`, refuting `ε = 1 / 4 < 1 / 2`;
   - `constFalseGenerator` at `(2, 3)`: `succProbability = 1 / 16`, exact advantage `= 15 / 16`,
     refuting `ε = 3 / 4 < 15 / 16`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteGeneratorPadding

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.GeneratorPadding Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

private def customCoinCost (n : ℕ) : ℕ :=
  if n = 1 then 5 else 0

private noncomputable def finiteCoinAdv : Distinguisher :=
  fun _ _ => ProbComp.uniform Bool

private theorem isQueryBounded_uniform_bool : (ProbComp.uniform Bool).IsQueryBounded 1 := by
  change OracleComp.IsCostBounded (fun _ => 1)
    ((fun i => (Fintype.equivFin Bool).symm (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i)) <$>
      OracleComp.query (spec := unifSpec) (Fintype.card Bool - 1)) 1
  rw [OracleComp.isCostBounded_map_iff]
  have h1 : Fintype.card Bool - 1 = 1 := by simp
  simpa [h1] using OracleComp.IsCostBounded.query (spec := unifSpec) (cost := fun _ => 1)
    (Fintype.card Bool - 1)

private theorem isCostBounded_finiteCoinAdv (n : ℕ) (w : List Bool) :
    OracleComp.IsCostBounded customCoinCost (finiteCoinAdv n w) 5 := by
  change OracleComp.IsCostBounded customCoinCost
    ((fun i => (Fintype.equivFin Bool).symm (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i)) <$>
      OracleComp.query (spec := unifSpec) (Fintype.card Bool - 1)) 5
  rw [OracleComp.isCostBounded_map_iff]
  have h1 : Fintype.card Bool - 1 = 1 := by simp
  simpa [customCoinCost, h1] using
    OracleComp.IsCostBounded.query (spec := unifSpec) (cost := customCoinCost)
      (Fintype.card Bool - 1)

private theorem withinCoinCost_finiteCoinAdv (n : ℕ) :
    WithinCoinCost customCoinCost n 5 finiteCoinAdv :=
  isCostBounded_finiteCoinAdv n

private theorem withinCoinQueries_finiteCoinAdv (n : ℕ) :
    WithinCoinQueries n 1 finiteCoinAdv := fun _ =>
  isQueryBounded_uniform_bool

/-! ### 1. Statistical `CloseTo` lifts (`seedBits = 2, outputBits = 3, commonBits = 4`) -/

example :
    CloseTo
      (((uniformList 2).map headFalseGenerator).bind fun word =>
        (uniformList 2).map fun padding => (word ++ padding).take 5)
      (uniformList 5) ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
  closeTo_ideal_padding 2 3 4 _ (by decide) (closeTo_headFalseGenerator 2)

example :
    CloseTo
      ((uniformList 3).bind fun word =>
        (uniformList 2).map fun padding => (word ++ padding).take 5)
      (uniformList 5) 0 :=
  closeTo_ideal_padding 2 3 4 (uniformList 3) (by decide) (CloseTo.refl _)

example :
    CloseTo ((uniformList 4).map (generate 2 4 headFalseGenerator)) (uniformList 5)
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
  closeTo_generate_of_closeTo 2 3 4 headFalseGenerator (by decide) (by decide)
    (closeTo_headFalseGenerator 2)

example :
    Game.advantage
      (distinguishingGame ((uniformList 4).map (generate 2 4 headFalseGenerator)) headFalseTest)
      (distinguishingGame (uniformList 5) headFalseTest) ≤ (1 / 2 : ℝ≥0) :=
  indistinguishableWithin_level_of_closeTo (Resource := Unit) 2 3 4 headFalseGenerator
    (by decide) (by decide) (fun _ _ _ => True) (closeTo_headFalseGenerator 2)
    0 () headFalseTest trivial

example :
    Game.advantage
      (distinguishingGame ((uniformList 4).map (generate 2 4 headFalseGenerator))
        (eqDistinguisher (fun _ => List.replicate 5 false) 1))
      (distinguishingGame (uniformList 5)
        (eqDistinguisher (fun _ => List.replicate 5 false) 1)) ≤ (1 / 2 : ℝ≥0) :=
  indistinguishableWithin_of_closeTo (Resource := Unit)
    (seedBits := fun n => n + 1) (outputBits := fun n => n + 2) (commonBits := fun n => n + 3)
    (generator := fun _ => headFalseGenerator) (fun _ _ _ => True)
    (fun n => by omega) (fun n => by omega) (fun n => closeTo_headFalseGenerator (n + 1))
    1 () (eqDistinguisher (fun _ => List.replicate 5 false)) trivial

/-! ### 2. Exact coin-sampling & query-cost characterizations (`seedBits = 2, commonBits = 5`) -/

example :
    let adv : List Bool → ProbComp Bool := fun _ => ProbComp.uniform Bool
    OracleComp.IsCostBounded customCoinCost (test 2 5 adv [false, true]) 20 ∧
      ¬ OracleComp.IsCostBounded customCoinCost (test 2 5 adv [false, true]) 19 := by
  intro adv
  have h20 : OracleComp.IsCostBounded customCoinCost (test 2 5 adv [false, true]) 20 :=
    (isCostBounded_test_iff customCoinCost 2 5 adv [false, true] 20).mpr
      ⟨by decide, fun _ _ => isCostBounded_finiteCoinAdv 0 []⟩
  refine ⟨h20, fun h19 => ?_⟩
  obtain ⟨_, hcont⟩ := (isCostBounded_test_iff customCoinCost 2 5 adv [false, true] 19).mp h19
  have h4 := hcont [false, false, false] rfl
  have hc : OracleComp.IsCostBounded customCoinCost
      (PFunctor.FreeM.liftBind (P := ⟨ℕ, unifSpec⟩) (Fintype.card Bool - 1) fun i =>
        pure ((Fintype.equivFin Bool).symm
          (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i))) 4 := h4
  have hle := (OracleComp.IsCostBounded.liftBind_iff.mp hc).1
  simp only [Fintype.card_bool] at hle
  revert hle
  decide

example :
    let adv : List Bool → ProbComp Bool := fun _ => ProbComp.uniform Bool
    (test 2 5 adv [false, true]).IsQueryBounded 4 ∧
      ¬ (test 2 5 adv [false, true]).IsQueryBounded 3 := by
  intro adv
  refine ⟨isQueryBounded_test 2 5 adv (fun _ => isQueryBounded_uniform_bool) _,
    fun h3 => ?_⟩
  have hle := (isQueryBounded_test_iff 2 5 adv [false, true] 3).mp h3
  have h0 := hle.2 [false, false, false] rfl
  have hc : OracleComp.IsQueryBounded
      (PFunctor.FreeM.liftBind (P := ⟨ℕ, unifSpec⟩) (Fintype.card Bool - 1) fun i =>
        pure ((Fintype.equivFin Bool).symm
          (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i))) 0 := h0
  have hbad := (OracleComp.IsCostBounded.liftBind_iff.mp hc).1
  omega

example :
    OracleComp.IsCostBounded customCoinCost (test 2 5 (finiteCoinAdv 0) [false, true]) 20 ∧
      OracleComp.QueriesSatisfy (· = 1) (test 2 5 (finiteCoinAdv 0) [false, true]) :=
  ⟨isCostBounded_test customCoinCost 2 5 (finiteCoinAdv 0) (isCostBounded_finiteCoinAdv 0) _,
   queriesSatisfy_test_binary 2 5 (finiteCoinAdv 0)
     (fun _ => (OracleComp.queriesSatisfy_map_iff _ _).mpr (OracleComp.QueriesSatisfy.query rfl)) _⟩

example :
    WithinCoinCost customCoinCost 0 20
        (fun _ word => test 2 5 (finiteCoinAdv 0) word) ∧
      WithinCoinQueries 0 4 (fun _ word => test 2 5 (finiteCoinAdv 0) word) :=
  ⟨withinCoinCost_test customCoinCost (fun _ => 2) (fun _ => 5) (withinCoinCost_finiteCoinAdv 0),
   withinCoinQueries_test (fun _ => 2) (fun _ => 5) (withinCoinQueries_finiteCoinAdv 0)⟩

/-! ### 3. Concrete reductions & asymptotic recovery -/

example :
    Game.advantage
      (distinguishingGame ((uniformList 4).map (generate 2 4 headFalseGenerator)) headFalseTest)
      (distinguishingGame (uniformList 5) headFalseTest) =
    Game.advantage
      (distinguishingGame ((uniformList 2).map headFalseGenerator)
        (test 2 4 headFalseTest))
      (distinguishingGame (uniformList 3) (test 2 4 headFalseTest)) :=
  advantage_distinguishingGame_eq 2 3 4 headFalseGenerator headFalseTest (by decide) (by decide)

example (gen : List Bool → List Bool)
    (hraw : Game.IndistinguishableWithin
      (fun adv _ => distinguishingGame ((uniformList 2).map gen) adv)
      (fun adv _ => distinguishingGame (uniformList 3) adv)
      (fun _ q adv => ∀ w, (adv w).IsQueryBounded q) (fun _ q => (q : ℝ≥0) / 16)) :
    Game.advantage
      (distinguishingGame ((uniformList 5).map (generate 2 5 gen)) (finiteCoinAdv 0))
      (distinguishingGame (uniformList 6) (finiteCoinAdv 0)) ≤ (1 / 4 : ℝ≥0) := by
  have h := indistinguishableWithin_level_of_reduction 2 3 5 gen (by decide) (by decide) hraw
    (fun _ q => 3 + q) (fun _ _ _ hadv =>
      fun w => isQueryBounded_test 2 5 _ hadv w)
    0 1 (finiteCoinAdv 0) (fun _ => isQueryBounded_uniform_bool)
  refine h.trans_eq (NNReal.eq ?_)
  norm_num

example (gen : ℕ → List Bool → List Bool)
    (hraw : Game.IndistinguishableWithin
      (fun adv n => distinguishingGame ((uniformList 2).map (gen n)) (adv n))
      (fun adv n => distinguishingGame (uniformList 3) (adv n))
      WithinCoinQueries (fun _ q => (q : ℝ≥0) / 16)) :
    Game.advantage
      (distinguishingGame ((uniformList 5).map (generate 2 5 (gen 0))) (finiteCoinAdv 0))
      (distinguishingGame (uniformList 6) (finiteCoinAdv 0)) ≤ (1 / 4 : ℝ≥0) := by
  have h := indistinguishableWithin_generate_of_reduction
    (seedBits := fun _ => 2) (outputBits := fun _ => 3) (commonBits := fun _ => 5)
    (generator := gen) (fun _ => by decide) (fun _ => by decide) hraw
    (fun _ q => 3 + q) (fun _ _ _ hadv => withinCoinQueries_test (fun _ => 2) (fun _ => 5) hadv)
    0 1 finiteCoinAdv (withinCoinQueries_finiteCoinAdv 0)
  refine h.trans_eq (NNReal.eq ?_)
  norm_num

example (gen : ℕ → List Bool → List Bool)
    (hcost : Game.IndistinguishableWithin
      (fun adv n => distinguishingGame ((uniformList 2).map (gen n)) (adv n))
      (fun adv n => distinguishingGame (uniformList 3) (adv n))
      (WithinCoinCost customCoinCost) (fun _ q => (q : ℝ≥0) / 100))
    (hquery : Game.IndistinguishableWithin
      (fun adv n => distinguishingGame ((uniformList 2).map (gen n)) (adv n))
      (fun adv n => distinguishingGame (uniformList 3) (adv n))
      WithinCoinQueries (fun _ q => (q : ℝ≥0) / 16)) :
    Game.advantage
      (distinguishingGame ((uniformList 5).map (generate 2 5 (gen 0))) (finiteCoinAdv 0))
      (distinguishingGame (uniformList 6) (finiteCoinAdv 0)) ≤ (1 / 5 : ℝ≥0) ∧
    Game.advantage
      (distinguishingGame ((uniformList 5).map (generate 2 5 (gen 0))) (finiteCoinAdv 0))
      (distinguishingGame (uniformList 6) (finiteCoinAdv 0)) ≤ (1 / 4 : ℝ≥0) := by
  refine ⟨?_, ?_⟩
  · have hc := indistinguishableWithin_withinCoinCost customCoinCost
      (seedBits := fun _ => 2) (outputBits := fun _ => 3) (commonBits := fun _ => 5)
      (fun _ => by decide) (fun _ => by decide) hcost 0 5 finiteCoinAdv
      (withinCoinCost_finiteCoinAdv 0)
    refine hc.trans_eq (NNReal.eq ?_)
    simp [customCoinCost]; norm_num
  · have hq := indistinguishableWithin_withinCoinQueries
      (seedBits := fun _ => 2) (outputBits := fun _ => 3) (commonBits := fun _ => 5)
      (fun _ => by decide) (fun _ => by decide) hquery 0 1 finiteCoinAdv
      (withinCoinQueries_finiteCoinAdv 0)
    refine hq.trans_eq (NNReal.eq ?_)
    norm_num

example (gen : ℕ → List Bool → List Bool) (advice : ℕ → List Bool)
    (hadv : IndistinguishableWithAdvice advice
      (fun n => (uniformList (n + 1)).map (gen n)) (fun n => uniformList (n + 2)))
    (hunif : ComputationallyIndistinguishable
      (fun n => (uniformList (n + 1)).map (gen n)) (fun n => uniformList (n + 2)))
    (hnonunif : NonuniformlyIndistinguishable
      (fun n => (uniformList (n + 1)).map (gen n)) (fun n => uniformList (n + 2)))
    {rawGen : List Bool → List Bool} {rawLen : ℕ → ℕ}
    (hprg : PseudorandomGenerator rawGen rawLen) :
    IndistinguishableWithAdvice advice
      (fun n => (uniformList (2 * n + 3)).map (generate (n + 1) (2 * n + 3) (gen n)))
      (fun n => uniformList (2 * n + 4)) ∧
    ComputationallyIndistinguishable
      (fun n => (uniformList (2 * n + 3)).map (generate (n + 1) (2 * n + 3) (gen n)))
      (fun n => uniformList (2 * n + 4)) ∧
    NonuniformlyIndistinguishable
      (fun n => (uniformList (2 * n + 3)).map (generate (n + 1) (2 * n + 3) (gen n)))
      (fun n => uniformList (2 * n + 4)) ∧
    ComputationallyIndistinguishable
      (fun n => (uniformList (2 * n + 1)).map (generate n (2 * n + 1) rawGen))
      (fun n => uniformList (2 * n + 2)) := by
  have hs : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by polytime
  have hc : ComputableInPolyTime (fun n : ℕ => 2 * n + 3) encUnary encUnary := by polytime
  have hc' : ComputableInPolyTime (fun n : ℕ => 2 * n + 1) encUnary encUnary := by polytime
  exact ⟨indistinguishableWithAdvice hs hc (Filter.Eventually.of_forall fun n => by omega)
      (Filter.Eventually.of_forall fun n => by omega) hadv,
    indistinguishable hs hc (Filter.Eventually.of_forall fun n => by omega)
      (Filter.Eventually.of_forall fun n => by omega) hunif,
    nonuniformlyIndistinguishable hs hc (Filter.Eventually.of_forall fun n => by omega)
      (Filter.Eventually.of_forall fun n => by omega) hnonunif,
    indistinguishable_prg_padding hprg hc' (Filter.Eventually.of_forall fun n => by omega)⟩

/-! ### 4. Sharp hypothesis separations (`= 1`, `1 / 2`, `15 / 16`) -/

example :
    (uniformList 4).map (exactLengthOrEmpty 4 headFalseGenerator) =
      (uniformList 4).map headFalseGenerator ∧
    Game.advantage
      (distinguishingGame
        ((uniformList 2).map (generate 4 2 (exactLengthOrEmpty 4 headFalseGenerator)))
        (lengthCheckTest 3))
      (distinguishingGame (uniformList 3) (lengthCheckTest 3)) = 1 :=
  ⟨map_exactLengthOrEmpty_eq 4 headFalseGenerator,
   advantage_generate_exactLengthOrEmpty_of_lt headFalseGenerator (by decide)⟩

example {RawRes : Type*} (rawGen : ℕ → List Bool → List Bool)
    (RawWithin : ℕ → RawRes → Distinguisher → Prop) {εraw : ℕ → RawRes → ℝ≥0}
    (hraw : Game.IndistinguishableWithin
      (fun adv n => distinguishingGame ((uniformList 4).map (rawGen n)) (adv n))
      (fun adv n => distinguishingGame (uniformList 5) (adv n))
      RawWithin εraw) :
    Game.IndistinguishableWithin
      (fun adv n => distinguishingGame
        ((uniformList 4).map (exactLengthOrEmpty 4 (rawGen n))) (adv n))
      (fun adv n => distinguishingGame (uniformList 5) (adv n)) RawWithin εraw ∧
    ¬ Game.IndistinguishableWithin
      (fun adv m => distinguishingGame
        ((uniformList 2).map (generate 4 2 (exactLengthOrEmpty 4 (rawGen m)))) (adv m))
      (fun adv m => distinguishingGame (uniformList 3) (adv m))
      (WithinCoinCost customCoinCost) (fun _ _ => (3 / 4 : ℝ≥0)) :=
  ⟨indistinguishableWithin_raw_exactLengthOrEmpty hraw,
   not_indistinguishableWithin_withinCoinCost_of_common_lt_seed customCoinCost
    (seedBits := fun _ => 4) (commonBits := fun _ => 2) rawGen (ε := fun _ _ => (3 / 4 : ℝ≥0))
    0 0 (by decide) (by norm_num)⟩

example :
    ¬ Game.IndistinguishableWithin
      (fun adv m => distinguishingGame
        ((uniformList 2).map (generate 4 2 (exactLengthOrEmpty 4 headFalseGenerator))) (adv m))
      (fun adv m => distinguishingGame (uniformList 3) (adv m))
      (WithinCoinCost customCoinCost) (fun _ _ => (3 / 4 : ℝ≥0)) :=
  not_indistinguishableWithin_of_common_lt_seed (fun _ => headFalseGenerator) 0 0 (by decide)
    (withinCoinCost_lengthCheckDistinguisher customCoinCost (fun _ => 3) 0 0) (by norm_num)

example :
    (do
      let word ← uniformList 2
      (uniformList 2).map fun padding => (word ++ padding).take 5) ≠ uniformList 5 ∧
    Game.advantage
      (distinguishingGame ((uniformList 4).map (generate 2 4 id)) (lengthCheckTest 5))
      (distinguishingGame (uniformList 5) (lengthCheckTest 5)) = 1 :=
  ⟨ne_ideal_distribution_of_le (seedBits := 2) (outputBits := 2) (commonBits := 4)
    le_rfl (by decide),
   advantage_generate_id 2 4⟩

example :
    ¬ Game.IndistinguishableWithin
      (fun adv m => distinguishingGame ((uniformList 4).map (generate 2 4 id)) (adv m))
      (fun adv m => distinguishingGame (uniformList 5) (adv m))
      (fun n (_ : Unit) (adv : Distinguisher) => ∀ w, (adv n w).IsQueryBounded 0)
      (fun _ _ => (9 / 10 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv m => distinguishingGame ((uniformList 4).map (generate 2 4 id)) (adv m))
      (fun adv m => distinguishingGame (uniformList 5) (adv m))
      (WithinCoinCost customCoinCost) (fun _ _ => (9 / 10 : ℝ≥0)) :=
  ⟨not_indistinguishableWithin_id_of_lt (fun _ => 2) (fun _ => 4) 0 ()
    (withinCoinCost_lengthCheckDistinguisher (fun _ => 1) (fun _ => 5) 0 0) (by norm_num),
   not_indistinguishableWithin_withinCoinCost_id_of_lt customCoinCost (fun _ => 2) (fun _ => 4)
    0 0 (by norm_num)⟩

example :
    Game.advantage
      (distinguishingGame ((uniformList 4).map (generate 2 4 headFalseGenerator)) headFalseTest)
      (distinguishingGame (uniformList 5) headFalseTest) = (1 / 2 : ℝ≥0) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv m => distinguishingGame
        ((uniformList 4).map (generate 2 4 headFalseGenerator)) (adv m))
      (fun adv m => distinguishingGame (uniformList 5) (adv m))
      (fun n (_ : Unit) (adv : Distinguisher) => ∀ w, (adv n w).IsQueryBounded 0)
      (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv m => distinguishingGame
        ((uniformList 4).map (generate 2 4 headFalseGenerator)) (adv m))
      (fun adv m => distinguishingGame (uniformList 5) (adv m))
      (WithinCoinCost customCoinCost) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨advantage_generate_headFalseGenerator,
   not_indistinguishableWithin_headFalse_of_lt (fun _ => 2) (fun _ => 4) 0 ()
    (withinCoinCost_headFalseDistinguisher (fun _ => 1) 0 0) (by norm_num),
   not_indistinguishableWithin_withinCoinCost_headFalse_of_lt customCoinCost
    (fun _ => 2) (fun _ => 4) 0 0 (by norm_num)⟩

example :
    Game.succProbability
      (distinguishingGame (uniformList 4) (eqWordTest (List.replicate 4 false))) =
      (1 / 16 : ℝ≥0) ∧
    Game.advantage
      (distinguishingGame ((uniformList 3).map (generate 2 3 (constFalseGenerator 4)))
        (eqWordTest (List.replicate 4 false)))
      (distinguishingGame (uniformList 4) (eqWordTest (List.replicate 4 false))) =
      (15 / 16 : ℝ≥0) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv m => distinguishingGame
        ((uniformList 3).map (generate 2 3 (constFalseGenerator 4))) (adv m))
      (fun adv m => distinguishingGame (uniformList 4) (adv m))
      (fun n (_ : Unit) (adv : Distinguisher) => ∀ w, (adv n w).IsQueryBounded 0)
      (fun _ _ => (3 / 4 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv m => distinguishingGame
        ((uniformList 3).map (generate 2 3 (constFalseGenerator 4))) (adv m))
      (fun adv m => distinguishingGame (uniformList 4) (adv m))
      (WithinCoinCost customCoinCost) (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have hs := succProbability_uniformList_eqWordTest
    (target := List.replicate 4 false) (m := 4) List.length_replicate
  have ha := advantage_generate_constFalseGenerator 2 3
  have hs16 : ((2 : ℝ≥0) ^ 4)⁻¹ = (1 / 16 : ℝ≥0) := by apply NNReal.eq; norm_num
  have hle1 : ((2 : ℝ≥0) ^ 4)⁻¹ ≤ 1 := by rw [hs16, ← NNReal.coe_le_coe]; norm_num
  have ha16 : (1 : ℝ≥0) - ((2 : ℝ≥0) ^ 4)⁻¹ = (15 / 16 : ℝ≥0) := by
    apply NNReal.eq
    rw [NNReal.coe_sub hle1]
    norm_num
  refine ⟨hs.trans hs16, ha.trans ha16,
    not_indistinguishableWithin_constFalse_of_lt (fun _ => 2) (fun _ => 3) 0 ()
      (withinCoinCost_eqDistinguisher (fun _ => 1) (fun _ => List.replicate 4 false) 0 0)
      (by rw [ha16]; norm_num),
    not_indistinguishableWithin_withinCoinCost_constFalse_of_lt customCoinCost
      (fun _ => 2) (fun _ => 3) 0 0 (by rw [ha16]; norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteGeneratorPadding
