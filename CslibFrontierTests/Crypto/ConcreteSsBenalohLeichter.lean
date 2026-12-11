/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Crypto.Protocols.SecretSharing.BenalohLeichterConcrete
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Checked concrete security bounds and separations for Benaloh–Leichter sharing

Non-vacuous concrete checks for
`CslibFrontier.Crypto.Protocols.SecretSharing.BenalohLeichterConcrete` on a 5-party read-once
formula `treeReadOnce5` over `ZMod 5` and the degenerate `ZMod 1` (`|G| = 1`) boundary, using
`OracleComp.IsQueryBounded` resource predicates, concrete evaluations of computable
`reconstructGuesser` / `reconstructTest` / `reconstructPairTest`, and direct
`Game.SuccWithin.not_of_lt` / `Game.IndistinguishableWithin.not_of_lt` refutations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteSsBenalohLeichter

open Cslib Cslib.Circuits.Boolean Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter
open scoped NNReal ENNReal

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def treeReadOnce5 : PosFormula 5 :=
  ((PosFormula.var 0).and (.var 1)).or ((PosFormula.var 2).and ((PosFormula.var 3).or (.var 4)))

private theorem treeReadOnce5_isReadOnce : treeReadOnce5.IsReadOnce := by
  simp only [treeReadOnce5, PosFormula.isReadOnce_or, PosFormula.isReadOnce_and,
    PosFormula.isReadOnce_var, PosFormula.leafSupport_or, PosFormula.leafSupport_and,
    PosFormula.leafSupport_var]
  decide

/-! ### 1. Share-view cardinalities (`ZMod 5`) -/

private theorem treeReadOnce5_view_card_checks :
    Fintype.card ((p : ({0, 1} : Finset (Fin 5))) → Share (ZMod 5) p.val treeReadOnce5) = 25 ∧
    Fintype.card ((p : ({0, 3} : Finset (Fin 5))) → Share (ZMod 5) p.val treeReadOnce5) ≤
      5 ^ 5 ∧
    Fintype.card ((p : ({0, 3} : Finset (Fin 5))) → Share (ZMod 5) p.val treeReadOnce5) ≤
      5 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_coalitionView]
    decide
  · simpa only [ZMod.card, show treeReadOnce5.leafSize = 5 from rfl] using
      card_coalitionView_le (ZMod 5) treeReadOnce5 {0, 3}
  · simpa only [ZMod.card, show ({0, 3} : Finset (Fin 5)).card = 2 from rfl] using
      card_coalitionView_le_of_isReadOnce (ZMod 5) treeReadOnce5_isReadOnce {0, 3}

/-! ### 2. Computable distinguisher/guesser evaluation on concrete shares -/

private theorem concrete_computable_adversary_eval :
    let r : Randomness (ZMod 5) treeReadOnce5 := ((2, PUnit.unit, PUnit.unit), (4, PUnit.unit,
      (PUnit.unit, PUnit.unit)))
    let v : (p : ({2, 4} : Finset (Fin 5))) → Share (ZMod 5) p.val treeReadOnce5 :=
      fun p => share r (3 : ZMod 5) p.val
    Id.run (OracleComp.interpret (m := Id) (fun _ => 0)
        (reconstructGuesser (fun _ => treeReadOnce5) (G := fun _ => ZMod 5) (fun _ => {2, 4})
          0 v)) = (3 : ZMod 5) ∧
      Id.run (OracleComp.interpret (m := Id) (fun _ => 0)
        (reconstructTest (fun _ => treeReadOnce5) (fun _ => {2, 4})
          (fun _ => (3 : ZMod 5)) 0 v)) = true ∧
      Id.run (OracleComp.interpret (m := Id) (fun _ => 0)
        (reconstructTest (fun _ => treeReadOnce5) (fun _ => {2, 4})
          (fun _ => (1 : ZMod 5)) 0 v)) = false ∧
      Id.run (OracleComp.interpret (m := Id) (fun _ => 0)
        (reconstructPairTest (fun _ => treeReadOnce5) (G := fun _ => ZMod 5) (fun _ => {2, 4})
          0 ((3 : ZMod 5), v))) = true ∧
      Id.run (OracleComp.interpret (m := Id) (fun _ => 0)
        (reconstructPairTest (fun _ => treeReadOnce5) (G := fun _ => ZMod 5) (fun _ => {2, 4})
          0 ((1 : ZMod 5), v))) = false := by
  simp only [reconstructGuesser, reconstructTest, reconstructPairTest, OracleComp.interpret_pure,
    Id.run_pure]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ### 3. Bounded-query `Game.SuccWithin`, privacy, and refutations (`ZMod 5` & `ZMod 1`) -/

private theorem treeReadOnce5_reconstruction_and_predict_witnesses :
    let P := fun _ : ℕ => PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5)
    let auth := fun _ : ℕ => ({2, 4} : Finset (Fin 5))
    let unauth := fun _ : ℕ => ({0, 3} : Finset (Fin 5))
    let withinProg : ℕ → ℕ →
        (∀ _κ, ProbComp (Randomness (ZMod 5) treeReadOnce5 × ZMod 5)) → Prop :=
      fun κ q A => (A κ).IsQueryBounded q
    let withinViewProg : ℕ → ℕ →
        (∀ _κ, ProbComp ((p : ({0, 3} : Finset (Fin 5))) →
          Share (ZMod 5) p.val treeReadOnce5)) → Prop :=
      fun κ q A => (A κ).IsQueryBounded q
    let withinPred : ∀ (S : Finset (Fin 5)), ℕ → ℕ →
        (∀ _κ, ((p : S) → Share (ZMod 5) p.val treeReadOnce5) → ProbComp (ZMod 5)) → Prop :=
      fun _ κ q A => ∀ v, (A κ v).IsQueryBounded q
    Game.SuccWithin (reconstructErrorGame (fun _ => treeReadOnce5) (fun _ => ZMod 5) auth)
        withinProg (fun _ _ => 0) ∧
      ¬ Game.SuccWithin (reconstructErrorGame (fun _ => treeReadOnce5) (fun _ => ZMod 5) unauth)
        withinProg (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      Game.SuccWithin (reconstructSomeGame (fun _ => treeReadOnce5) (fun _ => ZMod 5) unauth)
        withinViewProg (fun _ _ => 0) ∧
      Game.SuccWithin (predictGame (fun _ => treeReadOnce5) P unauth)
        (withinPred {0, 3}) (fun _ _ => (1 / 5 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (predictGame (fun _ => treeReadOnce5) P auth)
        (withinPred {2, 4}) (fun _ _ => (4 / 5 : ℝ≥0)) := by
  have h24 : treeReadOnce5.eval (fun i => decide (i ∈ ({2, 4} : Finset (Fin 5)))) = true := by
    decide
  have h03 : treeReadOnce5.eval (fun i => decide (i ∈ ({0, 3} : Finset (Fin 5)))) = false := by
    decide
  let errAdv : ∀ _κ : ℕ, ProbComp (Randomness (ZMod 5) treeReadOnce5 × ZMod 5) :=
    fun _ => return (← sampleRandomness (ZMod 5) treeReadOnce5, 0)
  have herrQb : (errAdv 0).IsQueryBounded 2 := by
    have hrand : (sampleRandomness (ZMod 5) treeReadOnce5).IsQueryBounded 2 := by
      simpa [show treeReadOnce5.numAnd = 2 from rfl] using
        isQueryBounded_sampleRandomness (ZMod 5) treeReadOnce5
    exact (OracleComp.IsCostBounded.bind hrand fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  refine ⟨reconstructError_succWithin _ _ _ (fun _ => h24) _,
    Game.SuccWithin.not_of_lt 0 2 errAdv herrQb
      (by rw [succProbability_reconstructErrorGame_of_eval_false _ _ _ 0 h03]; norm_num),
    reconstructSome_succWithin _ _ _ (fun _ => h03) _,
    ?_,
    Game.SuccWithin.not_of_lt 0 0 (reconstructGuesser _ _)
      (fun _ => OracleComp.IsCostBounded.pure _ 0)
      (by rw [succProbability_predictGame_reconstructGuesser _ _ _ 0 h24]; norm_num)⟩
  refine (predict_succWithin _ _
    (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _)
    _ (fun _ => h03) _).mono fun _ _ => ?_
  rw [ZMod.card]
  norm_num

private theorem treeReadOnce5_view_and_pair_separations :
    let P5 := fun _ : ℕ => PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5)
    let auth := fun _ : ℕ => ({2, 4} : Finset (Fin 5))
    let unauth := fun _ : ℕ => ({0, 3} : Finset (Fin 5))
    let withinDist : ∀ (S : Finset (Fin 5)), ℕ → ℕ →
        (∀ _κ, ((p : S) → Share (ZMod 5) p.val treeReadOnce5) → ProbComp Bool) → Prop :=
      fun _ κ q D => ∀ v, (D κ v).IsQueryBounded q
    let withinPairDist : ∀ (S : Finset (Fin 5)), ℕ → ℕ →
        (∀ _κ, ZMod 5 × ((p : S) → Share (ZMod 5) p.val treeReadOnce5) → ProbComp Bool) → Prop :=
      fun _ κ q D => ∀ sv, (D κ sv).IsQueryBounded q
    Game.IndistinguishableWithin
        (viewGame (fun _ => treeReadOnce5) P5 unauth (fun _ => (1 : ZMod 5)))
        (viewGame (fun _ => treeReadOnce5) P5 unauth (fun _ => (4 : ZMod 5)))
        (withinDist {0, 3}) (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin
        (viewGame (fun _ => treeReadOnce5) P5 auth (fun _ => (1 : ZMod 5)))
        (viewGame (fun _ => treeReadOnce5) P5 auth (fun _ => (4 : ZMod 5)))
        (withinDist {2, 4}) (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (jointSecretViewGame (fun _ => treeReadOnce5) P5 unauth true)
        (jointSecretViewGame (fun _ => treeReadOnce5) P5 unauth false)
        (withinPairDist {0, 3}) (fun _ _ => 0) ∧
      Game.advantage
        (jointSecretViewGame (fun _ => treeReadOnce5) P5 auth true
          (reconstructPairTest (fun _ => treeReadOnce5) auth) 0)
        (jointSecretViewGame (fun _ => treeReadOnce5) P5 auth false
          (reconstructPairTest (fun _ => treeReadOnce5) auth) 0) = (4 / 5 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
        (jointSecretViewGame (fun _ => treeReadOnce5) P5 auth true)
        (jointSecretViewGame (fun _ => treeReadOnce5) P5 auth false)
        (withinPairDist {2, 4}) (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      Game.advantage
        (jointSecretViewGame (fun _ => treeReadOnce5)
          (fun _ => PMF.uniformOfFintype (Randomness (ZMod 1) treeReadOnce5)) auth true
          (reconstructPairTest (fun _ => treeReadOnce5) auth) 0)
        (jointSecretViewGame (fun _ => treeReadOnce5)
          (fun _ => PMF.uniformOfFintype (Randomness (ZMod 1) treeReadOnce5)) auth false
          (reconstructPairTest (fun _ => treeReadOnce5) auth) 0) = 0 := by
  have h24 : treeReadOnce5.eval (fun i => decide (i ∈ ({2, 4} : Finset (Fin 5)))) = true := by
    decide
  have h03 : treeReadOnce5.eval (fun i => decide (i ∈ ({0, 3} : Finset (Fin 5)))) = false := by
    decide
  have hadv5 :
      Game.advantage
        (jointSecretViewGame (fun _ => treeReadOnce5)
          (fun _ => PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5))
          (fun _ => {2, 4}) true (reconstructPairTest _ _) 0)
        (jointSecretViewGame (fun _ => treeReadOnce5)
          (fun _ => PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5))
          (fun _ => {2, 4}) false (reconstructPairTest _ _) 0) = (4 / 5 : ℝ≥0) := by
    have h := advantage_jointSecretViewGame_reconstructPairTest (fun _ => treeReadOnce5)
      (fun _ => PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5))
      (fun _ => {2, 4}) 0 h24
    rw [ZMod.card] at h
    refine h.trans (NNReal.eq ?_)
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by exact_mod_cast (by decide : 1 ≤ 5)))]
    norm_num
  refine ⟨view_indistinguishableWithin _ _
      (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _) _ (fun _ => h03) _ _ _,
    Game.IndistinguishableWithin.not_of_lt 0 0 (reconstructTest _ _ _)
      (fun _ => OracleComp.IsCostBounded.pure _ 0)
      (by rw [advantage_viewGame_reconstructTest _ _ _ _ _ 0 h24 (by decide)]; norm_num),
    jointSecretView_indistinguishableWithin _ _
      (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _) _ (fun _ => h03) _,
    hadv5,
    Game.IndistinguishableWithin.not_of_lt 0 0 (reconstructPairTest _ _)
      (fun _ => OracleComp.IsCostBounded.pure _ 0)
      (by rw [hadv5]; norm_num),
    ?_⟩
  have h1 := advantage_jointSecretViewGame_reconstructPairTest (fun _ => treeReadOnce5)
    (fun _ => PMF.uniformOfFintype (Randomness (ZMod 1) treeReadOnce5))
    (fun _ => {2, 4}) 0 h24
  simpa [ZMod.card] using h1

end CslibFrontierTests.Crypto.ConcreteSsBenalohLeichter
