/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.PRF.RandomOracleModel.Concrete

/-!
# Concrete tests for RandomOracleModel

Private concrete instantiations exercising:

* Concrete `roAdvantage` bounds from `roPrependKey_indistinguishableWithin` and
  `roPrependKey_keyAppend_indistinguishableWithin` on explicit `ROAdversary` instances.
* Asymptotic `Game.Indistinguishable` instantiation via
  `roPrependKey_indistinguishable_of_queryBounded` for `keyAppend (n + 1) 1`.
* External `module` unfolding of `@[expose] roKeySearchDistinguisher` under the weakened
  single-point injectivity hypothesis `Function.Injective fun k => encode k x₀` (on a
  non-`Injective2` pairing `fun k _ => k`) and a non-`ROWithinQueries` budget
  (`ProbOracleComp.IsQueryBounded`).
* External `module` unfolding of `@[expose] roCollapseDistinguisher` on a single-key partial
  collision `fun k x => k && x` with a `Type 1` resource (`ULift Unit`), testing
  `roAdvantage_roCollapseDistinguisher` and `not_roPrependKey_indistinguishableWithin_of_collapse`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteRomPrf

open Cslib Cslib.BitString
open Cslib.Crypto Cslib.Crypto.PRF
open Cslib.OracleComp Cslib.Probability
open scoped NNReal

private theorem prod_mk_inj2 : Function.Injective2 (Prod.mk : Bool → Bool → Bool × Bool) :=
  fun _ _ _ _ h => Prod.mk.inj h

/-- Concrete `roPrependKey_indistinguishableWithin` application on `roKeySearchDistinguisher`. -/
example :
    roAdvantage (prependKey (Prod.mk : Bool → Bool → Bool × Bool))
      (roKeySearchDistinguisher (T := Bool) Prod.mk false [false]) ≤ (1 / 2 : ℝ≥0) := by
  simpa [Fintype.card_bool] using
    roPrependKey_indistinguishableWithin (T := Bool) prod_mk_inj2 0 1
      (roKeySearchDistinguisher (T := Bool) Prod.mk false [false])
      (roWithinQueries_roKeySearchDistinguisher Bool Prod.mk false [false] 0)

/-- Concrete `roPrependKey_keyAppend_indistinguishableWithin` application for `κ = 2`, `L = 1`. -/
example :
    roAdvantage (prependKey (keyAppend 2 1))
      (roKeySearchDistinguisher (T := Bool) (keyAppend 2 1)
        ⟨[], mem_shortWords.mpr (by decide)⟩ [fun _ => false]) ≤ (1 / 4 : ℝ≥0) := by
  have h := roPrependKey_keyAppend_indistinguishableWithin (T := Bool) 2 1 0 1
    (roKeySearchDistinguisher (T := Bool) (keyAppend 2 1)
      ⟨[], mem_shortWords.mpr (by decide)⟩ [fun _ => false])
    (roWithinQueries_roKeySearchDistinguisher Bool (keyAppend 2 1)
      ⟨[], mem_shortWords.mpr (by decide)⟩ [fun _ => false] 0)
  simpa [show ((2 : ℝ≥0) ^ 2) = 4 by norm_num] using h

/-- Concrete asymptotic `Game.Indistinguishable` instantiation via
`roPrependKey_indistinguishable_of_queryBounded` for `keyAppend (n + 1) 1`. -/
example :
    Game.Indistinguishable
      (fun (A : ∀ n, ROAdversary (shortWords 1) Bool (shortWords (n + 1 + 1)) Bool) n =>
        ProbComp.eval (roRealExperiment (prependKey (keyAppend (n + 1) 1)) (A n)))
      (fun A n => ProbComp.eval (roIdealExperiment (A n)))
      (fun A => ∀ n, ROWithinFamilyQueries n (n + 1) A) := by
  refine roPrependKey_indistinguishable_of_queryBounded
    (fun n => keyAppend_injective2 (n + 1) 1) ?_
    (fun A hA => ⟨fun n => n + 1, (PolynomiallyBounded.id.add (.const 1)), hA⟩)
  simpa [BitString] using negligible_inv_two_pow_of_le (f := fun n => n + 1) Nat.le_succ

/-- External `module` unfolding of `roKeySearchDistinguisher` discharges
`ProbOracleComp.IsQueryBounded` (`2` total queries), and refutes `IndistinguishableWithin` for
`encode k _ := k` (which is NOT `Function.Injective2`, only injective in `k` at `x₀ = false`). -/
example :
    ProbOracleComp.IsQueryBounded
      (roKeySearchDistinguisher (T := Bool) (fun k (_ : Bool) => k) false [false]) 2 ∧
      (roAdvantage (prependKey fun k (_ : Bool) => k)
        (roKeySearchDistinguisher (T := Bool) (fun k (_ : Bool) => k) false [false]) : ℝ) =
        (1 / 4 : ℝ) ∧
      ¬ Game.IndistinguishableWithin
          (fun (A : ROAdversary Bool Bool Bool Bool) _ =>
            ProbComp.eval (roRealExperiment (prependKey fun k (_ : Bool) => k) A))
          (fun A _ => ProbComp.eval (roIdealExperiment A))
          (fun (_ : ℕ) (Q : ℕ) A => ProbOracleComp.IsQueryBounded A Q)
          (fun _ _ => (1 / 8 : ℝ≥0)) := by
  have hqb : ProbOracleComp.IsQueryBounded
      (roKeySearchDistinguisher (T := Bool) (fun k (_ : Bool) => k) false [false]) 2 := by
    rw [roKeySearchDistinguisher]
    have hq0 := ProbOracleComp.IsQueryBounded.query (spec := ROSpec Bool Bool Bool Bool)
      (Sum.inl false)
    have hq1 := ProbOracleComp.IsQueryBounded.query (spec := ROSpec Bool Bool Bool Bool)
      (Sum.inr false)
    have hloop (y : Bool) : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
        ([false].anyM fun k => do
          let t ← ProbOracleComp.query (spec := ROSpec Bool Bool Bool Bool)
            (Sum.inr ((fun k (_ : Bool) => k) k false))
          pure (decide (t = y))) (1 + 0) := by
      rw [List.anyM_cons]
      exact hq1.bind fun t => by
        by_cases ht : t = y
        · simp only [decide_eq_true_eq, ht, ↓reduceIte]
          exact IsCostBounded.pure true 0
        · simp only [decide_eq_true_eq, ht, ↓reduceIte, List.anyM_nil]
          exact IsCostBounded.pure false 0
    simpa [ProbOracleComp.IsQueryBounded] using hq0.bind hloop
  have hinj : Function.Injective (fun k : Bool => (fun k (_ : Bool) => k) k false) := fun _ _ h => h
  refine ⟨hqb, ?_, ?_⟩
  · have h := roAdvantage_roKeySearchDistinguisher (T := Bool)
      (encode := fun k (_ : Bool) => k) false hinj (List.nodup_singleton false)
    rw [h]
    norm_num
  · refine not_roPrependKey_indistinguishableWithin_of_keySearch (T := Bool)
      (encode := fun k (_ : Bool) => k) false hinj (List.nodup_singleton false) ⟨0, 2, hqb, ?_⟩
    norm_num

/-- External `module` unfolding of `roCollapseDistinguisher` discharges
`ProbOracleComp.IsQueryBounded`, tests the generalized single-key partial-collision advantage
(`1 / 4` when `encode k x := k && x` collapses only at `k = false`), and refutes
`IndistinguishableWithin` over a `Type 1` resource `ULift Unit`. -/
example :
    ProbOracleComp.IsQueryBounded
      (roCollapseDistinguisher (M := Bool) (T := Bool) (Y := Bool) false true) 2 ∧
      (roAdvantage (prependKey fun k x : Bool => k && x)
        (roCollapseDistinguisher (M := Bool) (T := Bool) (Y := Bool) false true) : ℝ) =
        (1 / 4 : ℝ) ∧
      ¬ Game.IndistinguishableWithin
          (fun (A : ROAdversary Bool Bool Bool Bool) _ =>
            ProbComp.eval (roRealExperiment (prependKey fun k x : Bool => k && x) A))
          (fun A _ => ProbComp.eval (roIdealExperiment A))
          (fun (_ : ℕ) (_ : ULift Unit) A => ProbOracleComp.IsQueryBounded A 2)
          (fun _ _ => (1 / 8 : ℝ≥0)) := by
  have hqb : ProbOracleComp.IsQueryBounded
      (roCollapseDistinguisher (M := Bool) (T := Bool) (Y := Bool) false true) 2 := by
    rw [roCollapseDistinguisher]
    have hq0 := ProbOracleComp.isCostBounded_query (spec := ROSpec Bool Bool Bool Bool)
      (fun _ => 1) (Sum.inl false)
    have hq1 := ProbOracleComp.isCostBounded_query (spec := ROSpec Bool Bool Bool Bool)
      (fun _ => 1) (Sum.inl true)
    simpa [ProbOracleComp.IsQueryBounded] using
      hq0.bind fun _ => hq1.bind fun _ => IsCostBounded.pure _ 0
  have hcoll : (Finset.univ.filter fun k : Bool => (k && false) = (k && true)).card = 1 := by
    decide
  refine ⟨hqb, ?_, ?_⟩
  · have h := roAdvantage_roCollapseDistinguisher (M := Bool) (T := Bool)
      (encode := fun k x : Bool => k && x) Bool.false_ne_true
    dsimp only at h
    rw [h, hcoll]
    norm_num
  · refine not_roPrependKey_indistinguishableWithin_of_collapse (M := Bool) (T := Bool)
      (Resource := ULift Unit) (encode := fun k x : Bool => k && x) Bool.false_ne_true
      ⟨0, ULift.up (), hqb, ?_⟩
    rw [hcoll]
    norm_num

end CslibFrontierTests.Crypto.ConcreteRomPrf
