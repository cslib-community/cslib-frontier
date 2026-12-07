/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Functionality.CRSConcrete

/-!
# Checked Sampler TV Transfer and `1`-Query Sharpness Tests for `fcrs`

Standalone private tests exercising:
1. Tight `1/4` `1×` total-variation transfer across `ProbComp.uniform Bool` and a `3/4`-biased
   Boolean sampler, paired with a matching `1`-query `crsDistinguishEnv` refutation against
   `Game.WithinQueries` at fixed `z := fun _ => []` via `Game.IndistinguishableWithin.not_of_lt`.
2. Non-empty auxiliary word (`z = [true, false]`) evaluation of `crsDistinguishEnv`, single-`κ`
   `1/4` guessing probability (`succProbability_exec_fcrs_dummy_unifFin`), and `1/2` Boolean TV
   sharpness at fixed `z := fun _ => []`.
3. Non-zero decaying `2 ^ -(κ + 1)` asymptotic transfer via `fcrs_close_of_closeTo`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcCrs

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

/-- Biased Boolean sampler outputting `true` with probability `3/4` and `false` with `1/4`. -/
private noncomputable def biasBoolSampler : ℕ → ProbComp Bool :=
  fun _ => (fun i : Fin 4 => decide (i.val < 3)) <$> ProbComp.unifFin 3

private theorem biasBoolSampler_eval (κ : ℕ) :
    (biasBoolSampler κ).eval true = (3 : ℝ≥0∞) / 4 := by
  suffices (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + 4⁻¹ = (3 : ℝ≥0∞) / 4 by
    simpa [biasBoolSampler, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply,
      PMF.uniformOfFintype_apply, Fin.sum_univ_four] using this
  rw [div_eq_mul_inv, show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]

private theorem closeTo_uniform_biasBoolSampler (k : ℕ) :
    CloseTo (ProbComp.uniform Bool).eval (biasBoolSampler k).eval (4⁻¹ : ℝ≥0) := by
  rw [Game.closeTo_iff_advantage_le]
  have h1 : (ProbComp.uniform Bool).eval true = (2 : ℝ≥0∞)⁻¹ := by
    simp [PMF.uniformOfFintype_apply]
  have h2 : (biasBoolSampler k).eval true = (3 : ℝ≥0∞) / 4 := biasBoolSampler_eval k
  have hadv :
      Game.advantage (ProbComp.uniform Bool).eval (biasBoolSampler k).eval = (4⁻¹ : ℝ≥0) := by
    apply NNReal.coe_inj.mp
    rw [Game.coe_advantage]
    simp only [Game.succProbability, h1, h2, ENNReal.toNNReal_inv, ENNReal.toNNReal_div,
      ENNReal.toNNReal_ofNat, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_ofNat]
    norm_num
  exact le_of_eq hadv

/-- Arbitrary adversary and arbitrary auxiliary input `z` cannot distinguish `ProbComp.uniform Bool`
from `biasBoolSampler` in `fcrs` with advantage exceeding `1/4`. -/
private theorem fcrs_tight_tv_transfer_bound {AdvQ AdvR : Type}
    (A : ExecAdversary 3 Unit Bool Unit Bool AdvQ AdvR)
    (C : Finset (Fin 3)) (Z : Environment 3 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (fcrs 3 (fun _ => ProbComp.uniform Bool)).toProtocol A C Z κ z).eval
      (exec (fcrs 3 biasBoolSampler).toProtocol A C Z κ z).eval ≤ (4⁻¹ : ℝ≥0) :=
  advantage_fcrs_le_of_closeTo A C Z κ z (closeTo_uniform_biasBoolSampler κ)

/-- Sharpness matching `fcrs_tight_tv_transfer_bound`: under `Game.WithinQueries` with fixed empty
auxiliary input `z := fun _ => []`, `1`-query `crsDistinguishEnv` refutes any bound `< 1/4`. -/
private theorem fcrs_tight_tv_transfer_sharp (C : Finset (Fin 3)) (κ : ℕ) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (fcrs 3 (fun _ => ProbComp.uniform Bool)).toProtocol
        (dummyAdversary 3 _ _) C Z κ' []).eval)
      (fun Z κ' => (exec (fcrs 3 biasBoolSampler).toProtocol
        (dummyAdversary 3 _ _) C Z κ' []).eval)
      Game.WithinQueries (fun _ _ => (5⁻¹ : ℝ≥0)) := by
  let pred : ℕ → Bool → Bool := fun _ b => b
  have h1 : ((ProbComp.uniform Bool).eval.map (pred κ)) = (ProbComp.uniform Bool).eval := by
    change PMF.map id (ProbComp.uniform Bool).eval = _
    exact PMF.map_id _
  have h2 : ((biasBoolSampler κ).eval.map (pred κ)) = (biasBoolSampler κ).eval := by
    change PMF.map id (biasBoolSampler κ).eval = _
    exact PMF.map_id _
  have hgap : Game.advantage ((ProbComp.uniform Bool).eval.map (pred κ))
      ((biasBoolSampler κ).eval.map (pred κ)) = (4⁻¹ : ℝ≥0) := by
    rw [h1, h2]
    apply NNReal.coe_inj.mp
    rw [Game.coe_advantage]
    simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, biasBoolSampler_eval κ, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat, NNReal.coe_inv, NNReal.coe_div,
      NNReal.coe_ofNat]
    norm_num
  refine Game.IndistinguishableWithin.not_of_lt κ 1 (crsDistinguishEnv pred)
    (crsDistinguishEnv_isQueryBounded pred κ []) ?_
  rw [advantage_exec_fcrs_crsDistinguishEnv, hgap]
  norm_num

/-- Non-empty auxiliary word `z = [true, false]` check for `crsDistinguishEnv`, single-`κ` `1/4`
guessing probability against `unifFin`, and `1/2` Boolean TV sharpness at fixed `z := []`. -/
private theorem fcrs_nonempty_aux_unifFin_and_bool_sharp (C : Finset (Fin 3)) (κ : ℕ) :
    (crsDistinguishEnv (n := 3) (fun _ b => b) κ [true, false]).IsQueryBounded 1 ∧
      (exec (fcrs 3 (fun _ => ProbComp.uniform Bool)).toProtocol (dummyAdversary 3 _ _) C
        (crsDistinguishEnv (n := 3) (fun _ b => b)) κ [true, false]).eval =
        PMF.uniformOfFintype Bool ∧
      Game.succProbability
        (exec (fcrs 3 (fun _ => Fin.val <$> ProbComp.unifFin 3)).toProtocol
          (dummyAdversary 3 _ _) C
          (crsDistinguishEnv (fun _ crs => decide (crs = (2 : Fin 4).val)))
          κ [true, false]).eval = (4⁻¹ : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
        (fun Z κ' => (exec (fcrs 3 (fun _ => ProbComp.uniform Bool)).toProtocol
          (dummyAdversary 3 _ _) C Z κ' []).eval)
        (fun Z κ' => (exec (fcrs 3 (fun _ => (pure true : ProbComp Bool))).toProtocol
          (dummyAdversary 3 _ _) C Z κ' []).eval)
        Game.WithinQueries (fun _ _ => (3⁻¹ : ℝ≥0)) := by
  refine ⟨crsDistinguishEnv_isQueryBounded _ κ [true, false], ?_, ?_, ?_⟩
  · rw [exec_fcrs_dummy_crsDistinguishEnv]
    change PMF.map id (ProbComp.uniform Bool).eval = _
    rw [PMF.map_id, ProbComp.eval_uniform]
  · simpa using succProbability_exec_fcrs_dummy_unifFin (n := 3) (by decide : 0 < 4)
      (2 : Fin 4) C κ [true, false]
  · let pred : ℕ → Bool → Bool := fun _ b => b
    have h1 : ((ProbComp.uniform Bool).eval.map (pred κ)) = PMF.uniformOfFintype Bool := by
      change PMF.map id (ProbComp.uniform Bool).eval = _
      rw [PMF.map_id, ProbComp.eval_uniform]
    have h2 : ((pure true : ProbComp Bool).eval.map (pred κ)) = PMF.pure true := by
      simp [pred]
    have hgap : Game.advantage ((ProbComp.uniform Bool).eval.map (pred κ))
        ((pure true : ProbComp Bool).eval.map (pred κ)) = (2⁻¹ : ℝ≥0) := by
      rw [h1, h2, Game.advantage_pure_true]
      exact NNReal.coe_inj.mp (by simp [Game.coe_failProbability, PMF.uniformOfFintype_apply])
    refine Game.IndistinguishableWithin.not_of_lt κ 1 (crsDistinguishEnv pred)
      (crsDistinguishEnv_isQueryBounded pred κ []) ?_
    rw [advantage_exec_fcrs_crsDistinguishEnv, hgap]
    norm_num

/-- Distinct Boolean sampler outputting `true` with decaying probability `(2 ^ (κ + 1))⁻¹`. -/
private noncomputable def decayingBoolSampler (κ : ℕ) : ProbComp Bool :=
  (fun i : Fin (2 ^ (κ + 1) - 1 + 1) => decide (i.val = 0)) <$>
    ProbComp.unifFin (2 ^ (κ + 1) - 1)

private theorem closeTo_pure_false_decayingBoolSampler (κ : ℕ) :
    CloseTo (pure false : ProbComp Bool).eval (decayingBoolSampler κ).eval
      ((2⁻¹ : ℝ≥0) ^ (κ + 1)) := by
  have hpos : 0 < 2 ^ (κ + 1) := pow_pos (by decide) _
  have htrue : (decayingBoolSampler κ).eval true = ((2 ^ (κ + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [decayingBoolSampler, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply]
    let z0 : Fin (2 ^ (κ + 1) - 1 + 1) := 0
    rw [tsum_eq_single z0]
    · simp [z0, PMF.uniformOfFintype_apply, Nat.sub_add_cancel hpos]
    · intro a ha
      have hne : a.val ≠ 0 := fun hv => ha (Fin.ext (by simpa [z0] using hv))
      simp [hne]
  rw [← ENNReal.coe_pow, Game.closeTo_iff_advantage_le]
  apply NNReal.coe_le_coe.mp
  rw [Game.coe_advantage]
  have hf : Game.succProbability (pure false : ProbComp Bool).eval = 0 := by
    simp [Game.succProbability]
  have ht : Game.succProbability (decayingBoolSampler κ).eval = (2⁻¹ : ℝ≥0) ^ (κ + 1) := by
    apply NNReal.coe_inj.mp
    rw [Game.coe_succProbability, htrue, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow,
      Nat.cast_ofNat, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, inv_pow]
  rw [hf, ht]
  simp

/-- Distinct samplers within non-zero negligible `CloseTo` distance `(2⁻¹) ^ (κ + 1)` induce
asymptotically `Computational.Close` `fcrs` executions. -/
private theorem fcrs_close_decaying_test {AdvQ AdvR : Type}
    (A : ExecAdversary 3 Unit Bool Unit Bool AdvQ AdvR)
    (C : Finset (Fin 3)) (Z : Environment 3 Unit Bool AdvQ AdvR) :
    Computational.Close (exec (fcrs 3 (fun _ => pure false)).toProtocol A C Z)
      (exec (fcrs 3 decayingBoolSampler).toProtocol A C Z) :=
  fcrs_close_of_closeTo closeTo_pure_false_decayingBoolSampler
    ((negligible_geometric (by norm_num : (2⁻¹ : ℝ≥0) < 1)).shift 1) A C Z

end CslibFrontierTests.Crypto.ConcreteUcCrs
