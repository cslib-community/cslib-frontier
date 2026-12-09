/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.PushPropertiesConcrete

/-!
# Concrete Tests for Push-Execution Fuel Bounds and Sharpness

End-to-end tests exercising every public definition and theorem in
`Cslib.Crypto.Protocols.UC.Push` from
`CslibFrontier.Crypto.Protocols.UC.PushPropertiesConcrete`:
* `threshold_truncation_and_halting`, `threshold_sharpness_refutations`: concrete truncation
  bounds, halting stability (`f₀ = 4` vs `f = 6`), monotonicity, `pushFuelGame` trial bounds, and
  `Game.IndistinguishableWithin.not_of_lt` / `Game.SuccWithin.not_of_lt` refutations on
  `thresholdSystem 3`.
* `tailSharp_truncation_and_refutations`: tight `3/8` timeout-tail witness for
  `tailSharpSystem 3 7` and `1/2` separation for `tailSharpSystem 1 1` with `not_of_lt`
  refutations and deterministic `fuel = 2` halting.
* `ucPush_multiQuery_transfers`, `ucFuel_singleQuery_and_zero_separation`: multi-query
  (`bZ = 2, tA = 2`, `fuel = 13`) and single-query (`bZ = 1, tA = 0`, `fuel = 3` vs `fuel = 0`)
  pull-to-push transfers and `0` vs `1` advantage checks against `UC.ucGame`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcPushProperties

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Push
open Cslib.Probability
open scoped NNReal

/-! ### 1. Threshold System: Positive Truncation, Halting Stability, and Sharp Refutations -/

private theorem threshold_truncation_and_halting (κ : ℕ) (z : List Bool) :
    Game.IndistinguishableWithin (pushGame (thresholdSystem 3) (fun _ => 2))
        (pushGame (thresholdSystem 3) (fun _ => 4))
        (fun _ (r : Unit) z' => r = () ∧ z' = z) (fun _ _ => 1) ∧
      Game.IndistinguishableWithin (pushGame (thresholdSystem 3) (fun _ => 6))
        (pushGame (thresholdSystem 3) (fun _ => 4))
        (fun _ (r : Unit) z' => r = () ∧ z' = z) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (pushFuelGame (thresholdSystem 3))
        (fun cfg κ' => pushGame (thresholdSystem 3) (fun _ => 4) cfg.2 κ')
        (fun κ' bound cfg => bound ≤ 3 ∧ pushWithinFuel κ' bound cfg) (fun _ _ => 1) ∧
      Game.SuccWithin (pushTimeoutGame (thresholdSystem 3) (fun _ => 4))
        (fun _ (r : Unit) z' => r = () ∧ z' = z) (fun _ _ => 1) ∧
      Game.succProbability (pushGame (thresholdSystem 3) (fun _ => 2) z κ) ≤
        Game.succProbability (pushGame (thresholdSystem 3) (fun _ => 4) z κ) ∧
      pushGame (thresholdSystem 3) (fun _ => 4) z κ true ≤
        pushGame (thresholdSystem 3) (fun _ => 2) z κ true +
          pushTimeoutGame (thresholdSystem 3) (fun _ => 2) z κ true := by
  have htimeout2 : Game.SuccWithin (pushTimeoutGame (thresholdSystem 3) (fun _ => 2))
      (fun _ (r : Unit) z' => r = () ∧ z' = z) (fun _ _ => 1) :=
    fun _ _ _ _ => Game.succProbability_le_one _
  have htimeout4 : Game.SuccWithin (pushTimeoutGame (thresholdSystem 3) (fun _ => 4))
      (fun _ (r : Unit) z' => r = () ∧ z' = z) (fun _ _ => 1) :=
    pushTimeoutGame_succWithin_mono (thresholdSystem 3) (fun _ => by omega) htimeout2
  have htrunc := pushGame_indistinguishableWithin_of_timeout (thresholdSystem 3)
    (f₂ := fun _ => 4) (fun _ => by omega) htimeout2
  have hzero := pushGame_indistinguishableWithin_zero_of_timeout_zero (thresholdSystem 3)
    (f₀ := fun _ => 4) (f := fun _ => 6)
    (Within := fun _ (r : Unit) z' => r = () ∧ z' = z) (fun _ => by omega)
    fun κ' _ z' _ => by
      rw [eval_pushRun_thresholdSystem_of_gt 3 κ' z' (le_refl 4), PMF.pure_apply]
      simp
  have hfuel : Game.IndistinguishableWithin (pushFuelGame (thresholdSystem 3))
      (fun cfg κ' => pushGame (thresholdSystem 3) (fun _ => 4) cfg.2 κ')
      (fun κ' bound cfg => bound ≤ 3 ∧ pushWithinFuel κ' bound cfg) (fun _ _ => 1) :=
    pushFuelGame_indistinguishableWithin (thresholdSystem 3) (fun _ => 4)
      (fun _ _ cfg hw => le_trans hw.2 (le_trans hw.1 (by omega)))
      (fun _ _ _ _ => Game.succProbability_le_one _)
  exact ⟨htrunc, hzero, hfuel, htimeout4,
    pushGame_succProbability_mono (thresholdSystem 3) z (by omega),
    pushGame_eval_true_le_add_timeout (thresholdSystem 3) z (by omega)⟩

private theorem threshold_sharpness_refutations (κ : ℕ) (z : List Bool) :
    pushGame (thresholdSystem 3) (fun _ => 3) z κ = PMF.pure false ∧
      pushGame (thresholdSystem 3) (fun _ => 4) z κ = PMF.pure true ∧
      pushFuelTimeoutGame (thresholdSystem 3) (fun _ => 3, z) κ true = 1 ∧
      Game.advantage (pushGame (thresholdSystem 3) (fun _ => 3) z κ)
        (pushGame (thresholdSystem 3) (fun _ => 4) z κ) ≤
        Game.succProbability (pushTimeoutGame (thresholdSystem 3) (fun _ => 3) z κ) ∧
      ¬ Game.IndistinguishableWithin (pushFuelGame (thresholdSystem 3))
        (fun cfg κ' => pushGame (thresholdSystem 3) (fun _ => 4) cfg.2 κ')
        (fun κ' bound cfg => bound ≤ 3 ∧ pushWithinFuel κ' bound cfg)
        (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (pushFuelTimeoutGame (thresholdSystem 3))
        (fun κ' bound cfg => bound ≤ 3 ∧ pushWithinFuel κ' bound cfg)
        (fun _ _ => (3 / 4 : ℝ≥0)) := by
  obtain ⟨hadv, htout⟩ := advantage_thresholdSystem 3 κ z (f₁ := 3) (f₂ := 4)
    (le_refl 3) (le_refl 4)
  have hfalse : pushGame (thresholdSystem 3) (fun _ => 3) z κ = PMF.pure false :=
    eval_pushExec_thresholdSystem_of_le 3 κ z (le_refl 3)
  have htrue : pushGame (thresholdSystem 3) (fun _ => 4) z κ = PMF.pure true :=
    eval_pushExec_thresholdSystem_of_gt 3 κ z (le_refl 4)
  have hrun_tout : pushFuelTimeoutGame (thresholdSystem 3) (fun _ => 3, z) κ true = 1 := by
    rw [pushFuelTimeoutGame_apply_true, eval_pushRun_thresholdSystem_of_le 3 κ z (le_refl 3),
      PMF.pure_apply]
    simp
  exact ⟨hfalse, htrue, hrun_tout, advantage_pushGame_le_timeout (thresholdSystem 3) z (by omega),
    Game.IndistinguishableWithin.not_of_lt κ 3 (fun _ => 3, z) ⟨le_refl 3, le_refl 3⟩
      (by rw [hadv]; norm_num),
    Game.SuccWithin.not_of_lt κ 3 (fun _ => 3, z) ⟨le_refl 3, le_refl 3⟩
      (by rw [htout]; norm_num)⟩

/-! ### 2. Tail-Sharp System: Exact `3/8` and `1/2` Timeout Tails -/

private theorem tailSharp_truncation_and_refutations (κ : ℕ) (z : List Bool) :
    Game.IndistinguishableWithin (pushGame (tailSharpSystem 3 7) (fun _ => 1))
        (pushGame (tailSharpSystem 3 7) (fun _ => 2))
        (fun _ (r : Unit) z' => r = () ∧ z' = z) (fun _ _ => (3 / 8 : ℝ≥0)) ∧
      pushGame (tailSharpSystem 3 7) (fun _ => 2) z κ = PMF.pure true ∧
      ¬ Game.IndistinguishableWithin (pushGame (tailSharpSystem 3 7) (fun _ => 1))
        (pushGame (tailSharpSystem 3 7) (fun _ => 2))
        (fun _ (r : Unit) z' => r = () ∧ z' = z) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (pushTimeoutGame (tailSharpSystem 1 1) (fun _ => 1))
        (fun _ (r : Unit) z' => r = () ∧ z' = z) (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have hsucc37 : Game.SuccWithin (pushTimeoutGame (tailSharpSystem 3 7) (fun _ => 1))
      (fun _ (r : Unit) z' => r = () ∧ z' = z) (fun _ _ => (3 / 8 : ℝ≥0)) := by
    intro κ' _ z' _
    apply le_of_eq
    apply NNReal.eq
    rw [Game.coe_succProbability, pushTimeoutGame_apply_true,
      eval_pushRun_tailSharpSystem_one 3 7 (by omega) κ' z']
    norm_num
  have htrunc37 := pushGame_indistinguishableWithin_of_timeout (tailSharpSystem 3 7)
    (f₂ := fun _ => 2) (fun _ => by omega) hsucc37
  obtain ⟨hadv37, _⟩ := advantage_tailSharpSystem 3 7 (by omega) κ z
  obtain ⟨_, htout11⟩ := advantage_tailSharpSystem 1 1 (by omega) κ z
  exact ⟨htrunc37, eval_pushExec_tailSharpSystem_two 3 7 κ z,
    Game.IndistinguishableWithin.not_of_lt κ () z ⟨rfl, rfl⟩ (by rw [hadv37]; norm_num),
    Game.SuccWithin.not_of_lt κ () z ⟨rfl, rfl⟩ (by rw [htout11]; norm_num)⟩

/-! ### 3. UC Pull-to-Push Transfers (Multi-Query and Single-Query Exhaustion) -/

private abbrev testMultiProto : Protocol 2 Unit Bool Bool Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (_, ()), s => pure (some true, s)
        | .inr q, s => pure (!q, s) }

private abbrev testMultiAdv : ExecAdversary 2 Unit Bool Bool Bool Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun () s => do
        let r₁ : Option Bool ⊕ Bool ← ProbOracleComp.query (.inl ((1 : Fin 2), ()))
        let r₂ : Option Bool ⊕ Bool ← ProbOracleComp.query (.inr false)
        let b := match r₁, r₂ with
          | .inl (some b₁), .inr b₂ => b₁ && b₂
          | _, _ => false
        return (b, s) }

private abbrev testMultiEnv : Environment 2 Unit Bool Unit Bool :=
  fun _ _ => do
    let o ← queryParty (n := 2) 0 ()
    let a ← ProbOracleComp.query (.inr ())
    return (o.getD false && a)

private theorem testMultiAdv_bounded (κ : ℕ) (C : Finset (Fin 2)) :
    (testMultiAdv κ C).IsBounded 2 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 2, fun () () => ?_⟩
  dsimp only [testMultiAdv, StateT.run, OracleComp.IsQueryBounded, ProbOracleComp.query]
  exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((1 : Fin 2), ())))).bind fun _ =>
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr false))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

private theorem testMultiEnv_within (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ 2 ⟨{1}, testMultiEnv, z⟩ := by
  dsimp only [ucWithinCalls, testMultiEnv, queryParty, ProbOracleComp.query,
    ProbOracleComp.IsQueryBounded]
  exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr ()))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

private theorem testMulti_pull_eq_pure_true (κ : ℕ) (z : List Bool) :
    ucGame testMultiProto testMultiAdv ⟨{1}, testMultiEnv, z⟩ κ = PMF.pure true := by
  dsimp only [ucGame, exec, Machine.run, Machine.link, testMultiEnv, queryParty]
  rw [Machine.closeProgram_bind, Machine.closeProgram_sample]
  have hinit : (execMachine testMultiProto testMultiAdv κ {1}).init = pure ((), ()) := rfl
  erw [hinit, pure_bind, Machine.runFrom_bind]
  have h0 : (execMachine testMultiProto testMultiAdv κ {1}).runFrom
      (ProbOracleComp.query (.inl ((0 : Fin 2), ()))) ((), ()) =
      pure (some true, ((), ())) := rfl
  erw [h0, pure_bind, Machine.runFrom_bind]
  have hA : (execMachine testMultiProto testMultiAdv κ {1}).runFrom
      (ProbOracleComp.query (.inr ())) ((), ()) = pure (true, ((), ())) := by
    change Equiv.prodAssoc _ _ _ <$>
        ((corruptRouter {1} (testMultiProto κ {1})).runFrom
          (ProbOracleComp.query (Sum.inr (Sum.inl ((1 : Fin 2), ()))) >>=
            fun (r₁ : Option Bool ⊕ Bool) =>
            ProbOracleComp.query (Sum.inr (Sum.inr false)) >>=
              fun (r₂ : Option Bool ⊕ Bool) =>
              let b := match r₁, r₂ with
                | .inl (some b₁), .inr b₂ => b₁ && b₂
                | _, _ => false
              pure (b, ())) ()) = _
    erw [Machine.runFrom_bind]
    have hq1 : (corruptRouter {1} (testMultiProto κ {1})).runFrom
        (ProbOracleComp.query (.inr (.inl ((1 : Fin 2), ())))) () =
        pure (.inl (some true), ()) := rfl
    erw [hq1, pure_bind, Machine.runFrom_bind]
    have hq2 : (corruptRouter {1} (testMultiProto κ {1})).runFrom
        (ProbOracleComp.query (.inr (.inr false))) () = pure (.inr true, ()) := rfl
    erw [hq2, pure_bind]
    rfl
  erw [hA, pure_bind, Machine.runFrom_pure]
  simp [Machine.closeProgram_pure]

private theorem ucPush_multiQuery_transfers (κ : ℕ) (z : List Bool) :
    ucPushGame testMultiProto testMultiAdv (fun _ => 13) ⟨{1}, testMultiEnv, z⟩ κ =
        PMF.pure true ∧
      Game.IndistinguishableWithin (ucPushGame testMultiProto testMultiAdv (fun _ => 13))
        (ucGame testMultiProto testMultiAdv)
        (fun κ' qZ test => qZ ≤ 2 ∧ ucWithinCalls κ' qZ test) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (ucPushGame testMultiProto testMultiAdv (fun _ => 13))
        (ucGame testMultiProto testMultiAdv)
        (fun κ' (bZ : ℕ) test => bZ ≤ 2 ∧
          ProbOracleComp.IsQueryBounded (test.env κ' test.aux) bZ) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (ucPushGame testMultiProto testMultiAdv (fun _ => 0))
        (ucGame testMultiProto testMultiAdv)
        (fun κ' qZ test => qZ ≤ 2 ∧ ucWithinCalls κ' qZ test) (fun _ _ => 1) := by
  have hwithin : Game.IndistinguishableWithin (ucPushGame testMultiProto testMultiAdv (fun _ => 13))
      (ucGame testMultiProto testMultiAdv)
      (fun κ' qZ test => qZ ≤ 2 ∧ ucWithinCalls κ' qZ test) (fun _ _ => 0) :=
    ucPushGame_indistinguishableWithin_ucGame_of_ucWithinCalls testMultiProto testMultiAdv
      testMultiAdv_bounded (fun _ => by omega)
  have hpoly_A : testMultiAdv.PolyBounded (Polynomial.C 2) := by
    intro κ' C'
    simpa using testMultiAdv_bounded κ' C'
  have hpoly : Game.IndistinguishableWithin (ucPushGame testMultiProto testMultiAdv (fun _ => 13))
      (ucGame testMultiProto testMultiAdv)
      (fun κ' (bZ : ℕ) test => bZ ≤ 2 ∧
        ProbOracleComp.IsQueryBounded (test.env κ' test.aux) bZ) (fun _ _ => 0) :=
    ucPushGame_indistinguishableWithin_ucGame_of_polyBounded testMultiProto testMultiAdv hpoly_A
      fun _ bZ _ hb => ⟨bZ, hb.2, by simp only [Polynomial.eval_C]; omega⟩
  have hwithin_direct : Game.IndistinguishableWithin
      (ucPushGame testMultiProto testMultiAdv (fun _ => 13))
      (ucGame testMultiProto testMultiAdv)
      (fun κ' qZ test => qZ ≤ 2 ∧ ucWithinCalls κ' qZ test) (fun _ _ => 0) :=
    ucPushGame_indistinguishableWithin_ucGame_of_within testMultiProto testMultiAdv
      testMultiAdv_bounded
      fun _ qZ _ hw => ⟨qZ, hw.2.of_le fun q => by cases q <;> simp, by omega⟩
  have htimeout : Game.IndistinguishableWithin (ucPushGame testMultiProto testMultiAdv (fun _ => 0))
      (ucGame testMultiProto testMultiAdv)
      (fun κ' qZ test => qZ ≤ 2 ∧ ucWithinCalls κ' qZ test) (fun _ _ => 1) :=
    ucPushGame_indistinguishableWithin_ucGame_of_timeout testMultiProto testMultiAdv
      (qA := fun _ => 2) testMultiAdv_bounded
      (fun _ qZ _ hw => ⟨qZ, hw.2.of_le fun q => by cases q <;> simp⟩)
      (fun _ _ _ _ => Game.succProbability_le_one _)
  have hpush_eq : ucPushGame testMultiProto testMultiAdv (fun _ => 13) ⟨{1}, testMultiEnv, z⟩ κ =
      PMF.pure true := by
    have hz : ProbOracleComp.IsQueryBounded (testMultiEnv κ z) 2 :=
      (testMultiEnv_within κ z).of_le fun q => by cases q <;> simp
    rw [ucPushGame, eval_pushExec_ucPushSystem testMultiProto testMultiAdv {1} testMultiEnv κ z
      hz (testMultiAdv_bounded κ {1}) (by omega)]
    exact testMulti_pull_eq_pure_true κ z
  have _ : hwithin = hwithin_direct := rfl
  exact ⟨hpush_eq, hwithin_direct, hpoly, htimeout⟩

private theorem ucFuel_singleQuery_and_zero_separation (κ : ℕ) (z : List Bool) :
    ucGame ucFuelProto ucFuelAdv ⟨∅, ucFuelEnv, z⟩ κ = PMF.pure true ∧
      ucPushTimeoutGame ucFuelProto ucFuelAdv (fun _ => 0) ⟨∅, ucFuelEnv, z⟩ κ true = 1 ∧
      Game.IndistinguishableWithin (ucPushGame ucFuelProto ucFuelAdv (fun _ => 5))
        (ucGame ucFuelProto ucFuelAdv)
        (fun _ (r : Unit) test => r = () ∧ test = ⟨∅, ucFuelEnv, z⟩) (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin (ucPushGame ucFuelProto ucFuelAdv (fun _ => 0))
        (ucGame ucFuelProto ucFuelAdv)
        (fun _ (r : Unit) test => r = () ∧ test = ⟨∅, ucFuelEnv, z⟩)
        (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have hpull := ucFuel_pull_eq_pure_true (C := ∅) (by simp) κ z
  have htout0 : ucPushTimeoutGame ucFuelProto ucFuelAdv (fun _ => 0)
      ⟨∅, ucFuelEnv, z⟩ κ true = 1 := by
    rw [ucPushTimeoutGame_apply_true, eval_pushRun_zero, PMF.pure_apply]
    simp
  have ht0 : Game.IndistinguishableWithin (ucPushGame ucFuelProto ucFuelAdv (fun _ => 5))
      (ucGame ucFuelProto ucFuelAdv)
      (fun _ (r : Unit) test => r = () ∧ test = ⟨∅, ucFuelEnv, z⟩) (fun _ _ => 0) := by
    refine ucPushGame_indistinguishableWithin_ucGame_of_timeout_zero ucFuelProto ucFuelAdv
      (f₀ := fun _ => 3) (f := fun _ => 5) (fun _ => by omega)
      (fun κ' _ test hw => by
        rcases hw with ⟨_, rfl⟩
        exact ⟨⟨1, ucFuelEnv_isQueryBounded κ' z⟩, ⟨0, ucFuelAdv_isBounded κ' ∅⟩⟩)
      fun κ' _ test hw => by
        rcases hw with ⟨_, rfl⟩
        have hrun := eval_pushRun_ucPushSystem ucFuelProto ucFuelAdv ∅ ucFuelEnv κ' z
          (ucFuelEnv_isQueryBounded κ' z) (ucFuelAdv_isBounded κ' ∅) (le_refl 3)
        rw [hrun, PMF.map_apply, tsum_eq_zero_iff]
        intro b
        simp
  have hadv0 := advantage_ucFuel_zero (C := ∅) (by simp) κ z
  exact ⟨hpull, htout0, ht0,
    Game.IndistinguishableWithin.not_of_lt κ () ⟨∅, ucFuelEnv, z⟩ ⟨rfl, rfl⟩
      (by rw [hadv0]; norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteUcPushProperties
