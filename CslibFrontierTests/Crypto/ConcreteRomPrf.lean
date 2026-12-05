/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Primitives.PRF.RandomOracleModel.Concrete

/-!
# Concrete tests for RandomOracleModel

Finite-parameter instantiations checking positive `ROWithinQueries` key-prefix PRF bounds and
exact `roKeySearchDistinguisher` / `roCollapseDistinguisher` refutations in
`CslibFrontier.Crypto.Primitives.PRF.RandomOracleModel.Concrete` without `False` or refutable
premises.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteRomPrf

open Cslib Cslib.BitString
open Cslib.Crypto Cslib.Crypto.PRF
open Cslib.Probability
open scoped NNReal

theorem prod_mk_inj2 : Function.Injective2 (Prod.mk : Bool → Bool → Bool × Bool) :=
  fun _ _ _ _ h => Prod.mk.inj h

theorem roPrependKey_bool_concrete_bound :
    Game.IndistinguishableWithin
      (fun (A : ROAdversary Bool Bool (Bool × Bool) Bool) _ =>
        ProbComp.eval (roRealExperiment (prependKey Prod.mk) A))
      (fun A _ => ProbComp.eval (roIdealExperiment A))
      ROWithinQueries (fun _ Q => min 1 ((Q : ℝ≥0) / 2)) := by
  simpa [Fintype.card_bool] using roPrependKey_indistinguishableWithin_min_one
    (T := Bool) (encode := Prod.mk) prod_mk_inj2

theorem roPrependKey_keyAppend_concrete_bound :
    Game.IndistinguishableWithin
      (fun (A : ROAdversary (shortWords 1) Bool (shortWords 3) Bool) _ =>
        ProbComp.eval (roRealExperiment (prependKey (keyAppend 2 1)) A))
      (fun A _ => ProbComp.eval (roIdealExperiment A))
      ROWithinQueries (fun _ Q => min 1 ((Q : ℝ≥0) / 4)) := by
  simpa [show ((2 : ℝ≥0) ^ 2) = 4 by norm_num] using
    roPrependKey_keyAppend_indistinguishableWithin (T := Bool) 2 1

theorem roKeySearch_bool_exact_and_refutes :
    ROWithinQueries 0 1 (roKeySearchDistinguisher (T := Bool) Prod.mk false [false]) ∧
      (roAdvantage (prependKey Prod.mk)
        (roKeySearchDistinguisher (T := Bool) Prod.mk false [false]) : ℝ) = (1 / 4 : ℝ) ∧
      ¬ Game.IndistinguishableWithin
          (fun (A : ROAdversary Bool Bool (Bool × Bool) Bool) _ =>
            ProbComp.eval (roRealExperiment (prependKey Prod.mk) A))
          (fun A _ => ProbComp.eval (roIdealExperiment A))
          ROWithinQueries (fun _ _ => (1 / 8 : ℝ≥0)) := by
  refine ⟨roWithinQueries_roKeySearchDistinguisher Bool Prod.mk false [false] 0, ?_, ?_⟩
  · have h := roAdvantage_roKeySearchDistinguisher (T := Bool) prod_mk_inj2 false
      (List.nodup_singleton false)
    rw [h]
    norm_num
  · refine not_roPrependKey_indistinguishableWithin_of_keySearch (T := Bool) prod_mk_inj2 false
      (List.nodup_singleton false) ⟨0, 1, ?_, ?_⟩
    · exact roWithinQueries_roKeySearchDistinguisher Bool Prod.mk false [false] 0
    · norm_num

theorem roCollapse_exact_and_refutes :
    ROWithinQueries 0 0 (roCollapseDistinguisher (M := Bool) (T := Bool) (Y := Bool) false true) ∧
      (roAdvantage (prependKey (fun (_ : Bool) (_ : Bool) => false))
        (roCollapseDistinguisher (M := Bool) (T := Bool) (Y := Bool) false true) : ℝ) =
        (1 / 2 : ℝ) ∧
      ¬ Game.IndistinguishableWithin
          (fun (A : ROAdversary Bool Bool Bool Bool) _ =>
            ProbComp.eval (roRealExperiment (prependKey (fun (_ : Bool) (_ : Bool) => false)) A))
          (fun A _ => ProbComp.eval (roIdealExperiment A))
          ROWithinQueries (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine ⟨roWithinQueries_roCollapseDistinguisher Bool Bool Bool false true 0, ?_, ?_⟩
  · have h := roAdvantage_roCollapseDistinguisher (M := Bool) (T := Bool)
      (encode := fun (_ : Bool) (_ : Bool) => false) Bool.false_ne_true (fun _ => rfl)
    rw [h]
    norm_num
  · refine not_roPrependKey_indistinguishableWithin_of_collapse (M := Bool) (T := Bool)
      (encode := fun (_ : Bool) (_ : Bool) => false) Bool.false_ne_true (fun _ => rfl)
      ⟨0, 0, ?_, ?_⟩
    · exact roWithinQueries_roCollapseDistinguisher Bool Bool Bool false true 0
    · norm_num

end CslibFrontierTests.Crypto.ConcreteRomPrf
