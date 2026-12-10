/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.MPC.RandomOTConcrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Data.ZMod.Basic

/-!
# Concrete Security, Query-Cost, and Tightness Tests for `MPC.RandomOTConcrete`

Ordinary-import `module` test client (`0` user exports) exercising all `25` public declarations
of `CslibFrontier.Crypto.Protocols.MPC.RandomOTConcrete`:

1. **Query-cost bounds on `randomOTWorld` (`isCostBounded_randomOTWorld`,
   `isQueryBounded_randomOTWorld_iff`, `isQueryBounded_run_randomOTWorld`):** checks `81 + 4 = 85`
   cost over `Fin 2` / `ZMod 3`, tight `2`-vs-`1` query threshold (even at `k = 0`), and
   `1 + 2 * 2 = 5` closed budget for a 2-query, 1-coin client.
2. **Distribution equivalence (`randomOTDist_map_split_eq`, `randomOTReparam`,
   `eval_randomOTReparam`, `randomOTWorld_closeTo_reparam`,
   `randomOTWorld_indistinguishableWithin_reparam`):** checks `0`-error `CloseTo` and
   `Game.IndistinguishableWithin` linking `randomOTWorld`, `randomOTReparam`, and `randomOTDist`
   at `(k = 2, R = ZMod 3)` and `(k = 1, R = Bool)`.
3. **Unpredictability & tightness (`k = 1, R = Bool`, `k = 2, R = ZMod 3`, `k = 0`, `R = PUnit`):**
   checks all four guessing games under both `randomOTDist` and `randomOTWorld`, realistic
   `0`-query deterministic admissibility, sharp `< ε` impossibility refutations (`1 / 3 < 1 / 2`,
   `1 / 5 < 1 / 4`, `1 / 10 < 1 / 9`, `1 / 4 < 1 / 3`, `< 1` at `k = 0`), selected-vs-unselected
   pad separation (`1` vs `1 / 2`), and leaky constant-pad separation (`1 / 2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMpcRandomOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.ProbComp
open scoped ENNReal NNReal

private abbrev trueWithin (Adv : Type*) : ℕ → Unit → Adv → Prop :=
  fun _ _ _ => True

private abbrev zeroCoinChoiceWithin (k : ℕ → ℕ) (R : ℕ → Type) :
    ℕ → ℕ → (∀ n, (Fin (k n) → Bool → R n) → ProbComp (Fin (k n) → Bool)) → Prop :=
  fun n q A => ∀ r, (A n r).IsQueryBounded q

private abbrev zeroCoinPadWithin (k : ℕ → ℕ) (R : ℕ → Type) :
    ℕ → ℕ → (∀ n, (Fin (k n) → Bool) × (Fin (k n) → R n) → ProbComp (Fin (k n) → R n)) → Prop :=
  fun n q A => ∀ v, (A n v).IsQueryBounded q

/-! ### 1. Query-cost bounds and client composition on `randomOTWorld` -/

private theorem zmod3_randomOTWorld_cost :
    OracleComp.IsCostBounded (fun m => m + 1)
      (randomOTWorld 2 (ZMod 3) () fun _ => ()) 85 := by
  have h := isCostBounded_randomOTWorld (fun m => m + 1) 2 (ZMod 3) () fun _ => ()
  simpa [ZMod.card] using h

private theorem bool1_randomOTWorld_query_tight :
    (randomOTWorld 1 Bool () fun _ => ()).IsQueryBounded 2 ∧
      ¬ (randomOTWorld 1 Bool () fun _ => ()).IsQueryBounded 1 := by
  refine ⟨(isQueryBounded_randomOTWorld_iff 1 Bool () (fun _ => ()) 2).mpr le_rfl, ?_⟩
  rw [isQueryBounded_randomOTWorld_iff]
  omega

private theorem zero_k_randomOTWorld_still_needs_two_queries :
    ¬ (randomOTWorld 0 Bool () fun _ => ()).IsQueryBounded 1 := by
  rw [isQueryBounded_randomOTWorld_iff]
  omega

private noncomputable def twoQueryRandomOTClient :
    ProbOracleComp (randomOTSpec 1 Bool).toOracleSpec Bool := do
  let bit ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let ans₁ ← ProbOracleComp.query (spec := (randomOTSpec 1 Bool).toOracleSpec) ⟨(), fun _ => ()⟩
  let ans₂ ← ProbOracleComp.query (spec := (randomOTSpec 1 Bool).toOracleSpec) ⟨(), fun _ => ()⟩
  return decide ((ans₁ 1).1 0 = (ans₂ 1).1 0) && bit

private theorem isQueryBounded_run_twoQueryClient :
    (ProbOracleComp.run twoQueryRandomOTClient fun r => randomOTWorld 1 Bool r.1 r.2).IsQueryBounded
      5 := by
  have hcoin : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      twoQueryRandomOTClient 1 := by
    have hs : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
        (ProbOracleComp.sample (spec := (randomOTSpec 1 Bool).toOracleSpec)
          (ProbComp.uniform Bool)) 1 :=
      (ProbComp.isQueryBounded_uniform Bool).liftLeft fun _ => le_rfl
    have hq0 : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
        (ProbOracleComp.query (spec := (randomOTSpec 1 Bool).toOracleSpec)
          ⟨(), fun _ => ()⟩) 0 :=
      OracleComp.IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl)
        (OracleComp.query (spec := (randomOTSpec 1 Bool).toOracleSpec) ⟨(), fun _ => ()⟩)
    exact (hs.bind fun _ => hq0.bind fun _ => hq0.bind fun _ => .pure _ 0).mono (by omega)
  have hq : twoQueryRandomOTClient.IsQueryBounded 2 := by
    have hq1 : (ProbOracleComp.query (spec := (randomOTSpec 1 Bool).toOracleSpec)
        ⟨(), fun _ => ()⟩).IsQueryBounded 1 :=
      ProbOracleComp.IsQueryBounded.query (spec := (randomOTSpec 1 Bool).toOracleSpec)
        ⟨(), fun _ => ()⟩
    exact ((ProbOracleComp.IsQueryBounded.sample (ProbComp.uniform Bool)).bind fun _ =>
      hq1.bind fun _ => hq1.bind fun _ => .pure _ 0).mono (by omega)
  simpa using isQueryBounded_run_randomOTWorld hcoin hq

/-! ### 2. Distribution equivalence (`CloseTo` and `Game.IndistinguishableWithin`) -/

private theorem randomOTWorld_zmod3_closeTo_and_indist :
    CloseTo (ProbComp.eval (randomOTWorld 2 (ZMod 3) () fun _ => ()))
      (ProbComp.eval (randomOTReparam 2 (ZMod 3))) 0 ∧
    Game.IndistinguishableWithin
      (randomOTAnswerGame (fun _ => 2) (fun _ => ZMod 3)
        fun _ => ProbComp.eval (randomOTWorld 2 (ZMod 3) () fun _ => ()))
      (randomOTAnswerGame (fun _ => 2) (fun _ => ZMod 3)
        fun _ => randomOTDist 2 (ZMod 3))
      (trueWithin _) (fun _ _ => 0) := by
  refine ⟨randomOTWorld_closeTo_reparam 2 (ZMod 3) () _, ?_⟩
  have hreparam := randomOTWorld_indistinguishableWithin_reparam
    (fun _ => 2) (fun _ => ZMod 3) (fun _ => ()) (fun _ _ => ()) (trueWithin _)
  simpa only [eval_randomOTReparam] using hreparam

private theorem randomOTDist_zmod3_split_apply :
    (randomOTDist 2 (ZMod 3)).map (fun ans => (ans 1, fun j => ans 0 j (!(ans 1).1 j)))
      ((fun _ => false, fun _ => (1 : ZMod 3)), fun _ => (2 : ZMod 3)) =
      (Fintype.card (((Fin 2 → Bool) × (Fin 2 → ZMod 3)) × (Fin 2 → ZMod 3)) : ℝ≥0∞)⁻¹ := by
  rw [randomOTDist_map_split_eq, Probability.PMF.uniformOfFintype_apply]

/-! ### 3. Unpredictability bounds and sharp `< ε` impossibility witnesses -/

private theorem bool1_choice_and_pad_exact_half :
    let worldSrc : ℕ → PMF ((i : Fin 2) → (randomOTSpec 1 Bool).Answer () i) :=
      fun _ => ProbComp.eval (randomOTWorld 1 Bool () fun _ => ())
    Game.SuccWithin (randomOTChoiceGuessGame (fun _ => 1) (fun _ => Bool) worldSrc)
      (zeroCoinChoiceWithin (fun _ => 1) (fun _ => Bool)) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (randomOTChoiceGuessGame (fun _ => 1) (fun _ => Bool) worldSrc)
      (zeroCoinChoiceWithin (fun _ => 1) (fun _ => Bool)) (fun _ _ => (1 / 3 : ℝ≥0)) ∧
    Game.SuccWithin (randomOTPadGuessGame (fun _ => 1) (fun _ => Bool) worldSrc)
      (zeroCoinPadWithin (fun _ => 1) (fun _ => Bool)) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (randomOTPadGuessGame (fun _ => 1) (fun _ => Bool) worldSrc)
      (zeroCoinPadWithin (fun _ => 1) (fun _ => Bool)) (fun _ _ => (1 / 3 : ℝ≥0)) := by
  intro worldSrc
  have hsrc : ∀ n, worldSrc n = randomOTDist 1 Bool :=
    fun _ => eval_randomOTWorld 1 Bool () _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using randomOTChoiceGuess_succWithin (fun _ => 1) (fun _ => Bool) worldSrc hsrc
      (zeroCoinChoiceWithin (fun _ => 1) (fun _ => Bool))
  · exact not_randomOTChoiceGuess_succWithin_lt (fun _ => 1) (fun _ => Bool) 0 0
      (fun _ => OracleComp.IsCostBounded.pure _ 0) (hsrc 0) (by norm_num)
  · simpa using randomOTPadGuess_succWithin (fun _ => 1) (fun _ => Bool) worldSrc hsrc
      (zeroCoinPadWithin (fun _ => 1) (fun _ => Bool))
  · exact not_randomOTPadGuess_succWithin_lt (fun _ => 1) (fun _ => Bool) 0 0 (fun _ => false)
      (fun _ => OracleComp.IsCostBounded.pure _ 0) (hsrc 0) (by norm_num)

private theorem zmod3_k2_asymmetric_bounds_and_refutations :
    let distSrc : ℕ → PMF ((i : Fin 2) → (randomOTSpec 2 (ZMod 3)).Answer () i) :=
      fun _ => randomOTDist 2 (ZMod 3)
    let j0 : ℕ → Fin 2 := fun _ => 0
    Game.SuccWithin (randomOTChoiceGuessGame (fun _ => 2) (fun _ => ZMod 3) distSrc)
      (trueWithin _) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (randomOTChoiceGuessGame (fun _ => 2) (fun _ => ZMod 3) distSrc)
      (trueWithin _) (fun _ _ => (1 / 5 : ℝ≥0)) ∧
    Game.SuccWithin (randomOTChoiceCoordGuessGame (fun _ => 2) (fun _ => ZMod 3) distSrc j0)
      (trueWithin _) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (randomOTChoiceCoordGuessGame (fun _ => 2) (fun _ => ZMod 3) distSrc j0)
      (trueWithin _) (fun _ _ => (2 / 5 : ℝ≥0)) ∧
    Game.SuccWithin (randomOTPadGuessGame (fun _ => 2) (fun _ => ZMod 3) distSrc)
      (trueWithin _) (fun _ _ => (1 / 9 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (randomOTPadGuessGame (fun _ => 2) (fun _ => ZMod 3) distSrc)
      (trueWithin _) (fun _ _ => (1 / 10 : ℝ≥0)) ∧
    Game.SuccWithin (randomOTPadCoordGuessGame (fun _ => 2) (fun _ => ZMod 3) distSrc j0)
      (trueWithin _) (fun _ _ => (1 / 3 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (randomOTPadCoordGuessGame (fun _ => 2) (fun _ => ZMod 3) distSrc j0)
      (trueWithin _) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    ((1 / 9 : ℝ≥0) < 1 / 4 ∧ (1 / 3 : ℝ≥0) < 1 / 2) := by
  intro distSrc j0
  have hsrc : ∀ n, distSrc n = randomOTDist 2 (ZMod 3) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · convert randomOTChoiceGuess_succWithin (fun _ => 2) (fun _ => ZMod 3) distSrc hsrc
      (trueWithin _) using 2
    norm_num
  · exact not_randomOTChoiceGuess_succWithin_lt (fun _ => 2) (fun _ => ZMod 3) 0 () trivial
      (hsrc 0) (by norm_num)
  · simpa using randomOTChoiceCoordGuess_succWithin (fun _ => 2) (fun _ => ZMod 3) distSrc hsrc j0
      (trueWithin _)
  · exact not_randomOTChoiceCoordGuess_succWithin_lt (fun _ => 2) (fun _ => ZMod 3) j0 0 ()
      trivial (hsrc 0) (by norm_num)
  · convert randomOTPadGuess_succWithin (fun _ => 2) (fun _ => ZMod 3) distSrc hsrc
      (trueWithin _) using 2
    norm_num [ZMod.card]
  · refine not_randomOTPadGuess_succWithin_lt (fun _ => 2) (fun _ => ZMod 3) 0 ()
      (fun _ => (0 : ZMod 3)) trivial (hsrc 0) ?_
    simp [ZMod.card]
    norm_num
  · simpa [ZMod.card] using randomOTPadCoordGuess_succWithin (fun _ => 2) (fun _ => ZMod 3)
      distSrc hsrc j0 (trueWithin _)
  · refine not_randomOTPadCoordGuess_succWithin_lt (fun _ => 2) (fun _ => ZMod 3) j0 0 ()
      (fun _ => (0 : ZMod 3)) trivial (hsrc 0) ?_
    simp [ZMod.card]
    norm_num

private theorem zmod3_k2_exact_succProbabilities :
    let worldSrc : ℕ → PMF ((i : Fin 2) → (randomOTSpec 2 (ZMod 3)).Answer () i) :=
      fun _ => ProbComp.eval (randomOTWorld 2 (ZMod 3) () fun _ => ())
    let j0 : ℕ → Fin 2 := fun _ => 0
    Game.succProbability (randomOTChoiceGuessGame (fun _ => 2) (fun _ => ZMod 3) worldSrc
      (fun _ _ => pure (fun _ => false)) 0) = (1 / 4 : ℝ≥0) ∧
    Game.succProbability (randomOTChoiceCoordGuessGame (fun _ => 2) (fun _ => ZMod 3) worldSrc j0
      (fun _ _ => pure false) 0) = (1 / 2 : ℝ≥0) ∧
    Game.succProbability (randomOTPadGuessGame (fun _ => 2) (fun _ => ZMod 3) worldSrc
      (fun _ _ => pure (fun _ => 0)) 0) = (1 / 9 : ℝ≥0) ∧
    Game.succProbability (randomOTPadCoordGuessGame (fun _ => 2) (fun _ => ZMod 3) worldSrc j0
      (fun _ _ => pure 0) 0) = (1 / 3 : ℝ≥0) := by
  intro worldSrc j0
  have hsrc : worldSrc 0 = randomOTDist 2 (ZMod 3) := eval_randomOTWorld 2 (ZMod 3) () _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [succProbability_randomOTChoiceGuessGame hsrc]
    norm_num
  · rw [succProbability_randomOTChoiceCoordGuessGame j0 hsrc]
    norm_num
  · rw [succProbability_randomOTPadGuessGame hsrc]
    simp only [ZMod.card]
    norm_num
  · rw [succProbability_randomOTPadCoordGuessGame j0 hsrc]
    simp only [ZMod.card]
    norm_num

private theorem degenerate_k0_and_punit_boundaries :
    ¬ Game.SuccWithin (randomOTChoiceGuessGame (fun _ => 0) (fun _ => Bool)
        fun _ => randomOTDist 0 Bool) (trueWithin _) (fun _ _ => (3 / 4 : ℝ≥0)) ∧
    Game.SuccWithin (randomOTPadGuessGame (fun _ => 2) (fun _ => PUnit)
        fun _ => randomOTDist 2 PUnit) (trueWithin _) (fun _ _ => 1) ∧
    Game.SuccWithin (randomOTChoiceGuessGame (fun _ => 2) (fun _ => PUnit)
        fun _ => randomOTDist 2 PUnit) (trueWithin _) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact not_randomOTChoiceGuess_succWithin_lt (fun _ => 0) (fun _ => Bool) 0 () trivial rfl
      (by norm_num)
  · simpa using randomOTPadGuess_succWithin (fun _ => 2) (fun _ => PUnit)
      (fun _ => randomOTDist 2 PUnit) (fun _ => rfl) (trueWithin _)
  · convert randomOTChoiceGuess_succWithin (fun _ => 2) (fun _ => PUnit)
      (fun _ => randomOTDist 2 PUnit) (fun _ => rfl) (trueWithin _) using 2
    norm_num

/-- Selected-vs-unselected pad boundary witness: flipping `!((ans 1).1 0)` to `(ans 1).1 0` lets
the receiver return `v.2 0` and win with probability `1` instead of `1 / 2`. -/
private theorem selected_pad_recovers_with_prob_one :
    Game.succProbability
      ((ProbComp.eval (randomOTWorld 1 Bool () fun _ => ())).bind fun ans =>
        (ProbComp.eval (pure ((ans 1).2 0) : ProbComp Bool)).map fun x' =>
          decide (x' = ans 0 0 ((ans 1).1 0))) = 1 := by
  rw [eval_randomOTWorld, randomOTDist]
  have h1 :
      ((PMF.uniformOfFintype ((Fin 1 → Bool → Bool) × (Fin 1 → Bool))).map
          fun p => randomOTAnswer p.1 p.2).bind
        (fun ans => (ProbComp.eval (pure ((ans 1).2 0) : ProbComp Bool)).map fun x' =>
          decide (x' = ans 0 0 ((ans 1).1 0))) = PMF.pure true := by
    rw [PMF.bind_map]
    have hfun :
        ((fun ans : (i : Fin 2) → (randomOTSpec 1 Bool).Answer () i =>
            (ProbComp.eval (pure ((ans 1).2 0) : ProbComp Bool)).map fun x' =>
              decide (x' = ans 0 0 ((ans 1).1 0))) ∘
          fun p : (Fin 1 → Bool → Bool) × (Fin 1 → Bool) => randomOTAnswer p.1 p.2) =
          fun _ => PMF.pure true := by
      funext p
      simp [randomOTAnswer, ProbComp.eval_pure]
    rw [hfun, PMF.bind_const]
  rw [h1, Game.succProbability]
  simp

/-- Broken correlated-pad separation witness: copying the selected pad onto the unselected entry
yields distinguishing advantage `1 / 2` against `randomOTWorld 1 Bool`. -/
private theorem leaky_constant_pad_separation :
    let brokenSrc : ℕ → PMF ((i : Fin 2) → (randomOTSpec 1 Bool).Answer () i) :=
      fun _ => (PMF.uniformOfFintype (Bool × Bool)).map fun p =>
        randomOTAnswer (fun _ _ => p.1) (fun _ => p.2)
    let worldSrc : ℕ → PMF ((i : Fin 2) → (randomOTSpec 1 Bool).Answer () i) :=
      fun _ => ProbComp.eval (randomOTWorld 1 Bool () fun _ => ())
    ¬ Game.IndistinguishableWithin
        (randomOTAnswerGame (fun _ => 1) (fun _ => Bool) brokenSrc)
        (randomOTAnswerGame (fun _ => 1) (fun _ => Bool) worldSrc)
        (trueWithin _) (fun _ _ => (1 / 3 : ℝ≥0)) := by
  intro brokenSrc worldSrc
  let eqDist : ℕ → ((i : Fin 2) → (randomOTSpec 1 Bool).Answer () i) → ProbComp Bool :=
    fun _ ans => pure (decide (ans 0 0 false = ans 0 0 true))
  refine Game.IndistinguishableWithin.not_of_lt 0 () eqDist trivial ?_
  have hb : randomOTAnswerGame (fun _ => 1) (fun _ => Bool) brokenSrc eqDist 0 = PMF.pure true := by
    dsimp only [randomOTAnswerGame, brokenSrc, eqDist]
    rw [PMF.bind_map]
    have hfun :
        ((fun ans : (i : Fin 2) → (randomOTSpec 1 Bool).Answer () i =>
            ProbComp.eval (pure (decide (ans 0 0 false = ans 0 0 true)))) ∘
          fun p : Bool × Bool => randomOTAnswer (fun _ _ => p.1) (fun _ => p.2)) =
          fun _ => PMF.pure true := by
      funext p
      simp [randomOTAnswer, ProbComp.eval_pure]
    rw [hfun, PMF.bind_const]
  have hw : (randomOTAnswerGame (fun _ => 1) (fun _ => Bool) worldSrc eqDist 0) true =
      (1 / 2 : ℝ≥0∞) := by
    dsimp only [randomOTAnswerGame, worldSrc, eqDist]
    rw [eval_randomOTWorld, randomOTDist, PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod,
      PMF.bind_bind]
    simp_rw [PMF.bind_map]
    change ((PMF.uniformOfFintype (Fin 1 → Bool → Bool)).bind fun r =>
      (PMF.uniformOfFintype (Fin 1 → Bool)).bind fun _ =>
        PMF.pure (decide (r 0 false = r 0 true))) true = (1 / 2 : ℝ≥0∞)
    have hconst :
        ((PMF.uniformOfFintype (Fin 1 → Bool → Bool)).bind fun r =>
          (PMF.uniformOfFintype (Fin 1 → Bool)).bind fun _ =>
            PMF.pure (decide (r 0 false = r 0 true))) =
          (PMF.uniformOfFintype Bool).bind fun a =>
            (PMF.uniformOfFintype Bool).bind fun b => PMF.pure (decide (a = b)) := by
      simp_rw [PMF.bind_const]
      have hmap0 :
          ((PMF.uniformOfFintype (Fin 1 → Bool → Bool)).bind fun r =>
              PMF.pure (decide (r 0 false = r 0 true))) =
            ((PMF.uniformOfFintype (Fin 1 → Bool → Bool)).map fun r => r 0).bind
              fun g => PMF.pure (decide (g false = g true)) := by
        rw [PMF.bind_map]
        rfl
      rw [hmap0, Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin 1 => Bool → Bool) 0,
        ← Probability.PMF.uniformOfFintype_map_equiv (Equiv.boolArrowEquivProd Bool).symm,
        PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
      simp_rw [PMF.bind_map, Function.comp_def]
      have hsymm : ∀ a b : Bool,
          decide (((Equiv.boolArrowEquivProd Bool).symm (a, b)) false =
            ((Equiv.boolArrowEquivProd Bool).symm (a, b)) true) = decide (a = b) := by
        intro a b
        cases a <;> cases b <;> rfl
      simp_rw [hsymm]
    rw [hconst, PMF.bind_apply]
    simp_rw [Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true,
      ENNReal.tsum_mul_right, _root_.PMF.tsum_coe, one_mul]
    norm_num
  have hadv : Game.advantage
      (randomOTAnswerGame (fun _ => 1) (fun _ => Bool) brokenSrc eqDist 0)
      (randomOTAnswerGame (fun _ => 1) (fun _ => Bool) worldSrc eqDist 0) = (1 / 2 : ℝ≥0) := by
    have hp1 : (PMF.pure true) true = (1 : ℝ≥0∞) := by simp
    rw [Game.advantage, NNReal.nnDist_eq, Game.succProbability, Game.succProbability, hb, hw, hp1,
      ENNReal.toNNReal_one, one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    have hle : (2⁻¹ : ℝ≥0) ≤ 1 := by norm_num
    rw [tsub_eq_zero_of_le hle, max_eq_left (by positivity)]
    exact NNReal.coe_injective (by rw [NNReal.coe_sub hle]; norm_num)
  rw [hadv]
  norm_num

end CslibFrontierTests.Crypto.ConcreteMpcRandomOT
