/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.TypedPush.Simulation

/-!
# Tests for Stuttering Simulation and Node Reindexing (`UC.TypedPush.Simulation`)

Concrete witness suite exercising `Cslib.Crypto.Protocols.UC.TypedPush.Simulation`:

* **Stuttering `k = 2` burst simulation across distinct node types**: `directRelaySys` (1-hop node
  over `Unit`) vs. `bufferedRelaySys` (2-hop relay over `Bool`), proving a `BurstSim` with factor
  `k = 2`, fuel-3 halting vs. divergence separation (`run bufferedRelaySys aux 3 ≠ run
  directRelaySys aux 3`), and concrete `eval_run_burst_le` probability-1 transfer at `fuel = 6`.
* **Node reindexing & signature congruence**: `reindexSystem` along `boolSwapEquiv : Bool ≃ Bool`
  on `bufferedRelaySys`, verifying `run_congr_sig` (via `reindexDest_toEnv_heq` and
  `reindexDest_toNode_heq`) and end-to-end `eval_exec_reindexSystem` invariance on
  `bufferedRelaySys`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCTypedPushSimulation

open Cslib
open Cslib.Probability
open Cslib.Crypto.Protocols.UC.TypedPush

private instance : FinEnum Bool :=
  FinEnum.ofList [false, true] (by rintro (_ | _) <;> decide)

/-! ### Direct vs. 2-hop buffered relay systems -/

private abbrev relayPortSig : PortSig :=
  ⟨Unit, fun _ => Bool, Unit, fun _ => Bool⟩

private def relayEnv : EnvComponent relayPortSig :=
  EnvComponent.stateless fun
    | .start _ => .emit () true
    | .deliver ⟨(), b⟩ => .decide b
    | .resume => .decide false

private def relayNodeComp : PushComponent relayPortSig :=
  PushComponent.stateless fun ⟨(), b⟩ => .emit () b

private def directRelaySys : TypedSystem relayPortSig (fun _ : Unit => relayPortSig) where
  env := relayEnv
  comp _ := relayNodeComp
  wiring :=
    { fromEnv := fun _ => .toNode () ()
      fromNode := fun _ _ => .toEnv () }

private def bufferedRelaySys : TypedSystem relayPortSig (fun _ : Bool => relayPortSig) where
  env := relayEnv
  comp _ := relayNodeComp
  wiring :=
    { fromEnv := fun _ => .toNode false ()
      fromNode := fun i _ => if i then .toEnv () else .toNode true () }

private def relayInitState₁ : SystemState directRelaySys :=
  ⟨(), fun _ => ()⟩

private def relayInitState₂ : SystemState bufferedRelaySys :=
  ⟨(), fun _ => ()⟩

private theorem relayInitState₁_pure :
    (initSystem directRelaySys).eval = PMF.pure relayInitState₁ :=
  eval_initSystem_of_pure directRelaySys relayInitState₁ rfl (fun _ => rfl)

private theorem relayInitState₂_pure :
    (initSystem bufferedRelaySys).eval = PMF.pure relayInitState₂ :=
  eval_initSystem_of_pure bufferedRelaySys relayInitState₂ rfl (fun _ => rfl)

private theorem directRelay_run3 (aux : List Bool) :
    (run directRelaySys aux 3).eval = PMF.pure (some true) := by
  rw [run, ProbComp.eval_map,
    eval_runFull_of_pure_init directRelaySys aux 3 relayInitState₁ rfl (fun _ => rfl),
    runFrom_succ_env_of_pure directRelaySys 2 rfl rfl (by rfl),
    runFrom_succ_node_of_pure directRelaySys 1 rfl rfl (Finset.notMem_empty ()) (by rfl),
    runFrom_succ_env_of_pure directRelaySys 0 rfl rfl (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem bufferedRelay_run3 (aux : List Bool) :
    (run bufferedRelaySys aux 3).eval = PMF.pure none := by
  rw [run, ProbComp.eval_map,
    eval_runFull_of_pure_init bufferedRelaySys aux 3 relayInitState₂ rfl (fun _ => rfl),
    runFrom_succ_env_of_pure bufferedRelaySys 2 rfl rfl (by rfl),
    runFrom_succ_node_of_pure bufferedRelaySys 1 rfl rfl (Finset.notMem_empty false) (by rfl),
    runFrom_succ_node_of_pure bufferedRelaySys 0 rfl rfl (Finset.notMem_empty true) (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem bufferedRelay_run4 (aux : List Bool) :
    (run bufferedRelaySys aux 4).eval = PMF.pure (some true) := by
  rw [run, ProbComp.eval_map,
    eval_runFull_of_pure_init bufferedRelaySys aux 4 relayInitState₂ rfl (fun _ => rfl),
    runFrom_succ_env_of_pure bufferedRelaySys 3 rfl rfl (by rfl),
    runFrom_succ_node_of_pure bufferedRelaySys 2 rfl rfl (Finset.notMem_empty false) (by rfl),
    runFrom_succ_node_of_pure bufferedRelaySys 1 rfl rfl (Finset.notMem_empty true) (by rfl),
    runFrom_succ_env_of_pure bufferedRelaySys 0 rfl rfl (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

/-! ### Stuttering `k = 2` `BurstSim` witnessing `directRelaySys` vs. `bufferedRelaySys` -/

private def relayBurstRel (x₁ : SysCfg directRelaySys) (x₂ : SysCfg bufferedRelaySys) : Prop :=
  (x₁.1.output = none ∧ x₂.1.output = none ∧ x₁.1.halted = ∅ ∧ x₂.1.halted = ∅ ∧
    ((∃ d, x₁.1.token = .env d ∧ x₂.1.token = .env d) ∨
      (∃ b, x₁.1.token = .node () ⟨(), b⟩ ∧ x₂.1.token = .node false ⟨(), b⟩))) ∨
  (∃ c, x₁.1.output = some c ∧ x₂.1.output = some c)

private theorem relayBurst_envStep (x₁ : SysCfg directRelaySys) (x₂ : SysCfg bufferedRelaySys)
    (d : EnvDelivery relayPortSig)
    (ho₁ : x₁.1.output = none) (ho₂ : x₂.1.output = none)
    (hh₁ : x₁.1.halted = ∅) (hh₂ : x₂.1.halted = ∅)
    (ht₁ : x₁.1.token = .env d) (ht₂ : x₂.1.token = .env d) :
    BurstStepMatch 2 relayBurstRel x₁ x₂ := by
  let out : EnvOutcome relayPortSig :=
    match d with
    | .start _ => .emit () true
    | .deliver ⟨(), b⟩ => .decide b
    | .resume => .decide false
  let y₁ : SysCfg directRelaySys :=
    (x₁.1.stepEnv directRelaySys.wiring out, { x₁.2 with env := () })
  let y₂ : SysCfg bufferedRelaySys :=
    (x₂.1.stepEnv bufferedRelaySys.wiring out, { x₂.2 with env := () })
  refine BurstSim.step_of_eq (k := 2) (by decide) relayBurstRel (PMF.pure (y₁, y₂))
    (fun y hy => ?_) ?_ ?_
  · rw [PMF.mem_support_pure_iff] at hy
    subst hy
    cases d with
    | start aux =>
      exact Or.inl ⟨ho₁, ho₂, hh₁, hh₂, Or.inr ⟨true, rfl, rfl⟩⟩
    | deliver msg =>
      rcases msg with ⟨⟨⟩, b⟩
      exact Or.inr ⟨b, rfl, rfl⟩
    | resume =>
      exact Or.inr ⟨false, rfl, rfl⟩
  · rw [PMF.pure_map, step_env directRelaySys ho₁ ht₁, ProbComp.eval_bind]
    cases d <;>
      simp only [directRelaySys, relayEnv, EnvComponent.stateless, EnvComponent.ofPure,
        ProbComp.eval_pure, PMF.pure_bind] <;> rfl
  · rw [PMF.pure_map, step_env bufferedRelaySys ho₂ ht₂, ProbComp.eval_bind]
    cases d <;>
      simp only [bufferedRelaySys, relayEnv, EnvComponent.stateless, EnvComponent.ofPure,
        ProbComp.eval_pure, PMF.pure_bind] <;> rfl

private theorem relayBurst_hopStep (x₁ : SysCfg directRelaySys) (x₂ : SysCfg bufferedRelaySys)
    (b : Bool)
    (ho₁ : x₁.1.output = none) (ho₂ : x₂.1.output = none)
    (hh₁ : x₁.1.halted = ∅) (hh₂ : x₂.1.halted = ∅)
    (ht₁ : x₁.1.token = .node () ⟨(), b⟩) (ht₂ : x₂.1.token = .node false ⟨(), b⟩) :
    BurstStepMatch 2 relayBurstRel x₁ x₂ := by
  let y₁ : SysCfg directRelaySys :=
    (x₁.1.stepNode directRelaySys.wiring () (.emit () b), x₁.2.updateNode () ())
  let mid : SysCfg bufferedRelaySys :=
    (x₂.1.stepNode bufferedRelaySys.wiring false (.emit () b), x₂.2.updateNode false ())
  let y₂ : SysCfg bufferedRelaySys :=
    (mid.1.stepNode bufferedRelaySys.wiring true (.emit () b), mid.2.updateNode true ())
  have hmidOut : mid.1.output = none := ho₂
  have hmidHalted : true ∉ mid.1.halted := by simp only [mid, SchedulerState.stepNode_emit, hh₂,
    Finset.notMem_empty, not_false_eq_true]
  have hmidTok : mid.1.token = .node true ⟨(), b⟩ := rfl
  have hfnot : false ∉ x₂.1.halted := by simp only [hh₂, Finset.notMem_empty, not_false_eq_true]
  have hunot : () ∉ x₁.1.halted := by simp only [hh₁, Finset.notMem_empty, not_false_eq_true]
  refine ⟨PMF.pure (y₁, y₂), fun y hy => ?_, ?_, ?_, ?_⟩
  · rw [PMF.mem_support_pure_iff] at hy
    subst hy
    exact Or.inl ⟨ho₁, hmidOut, hh₁, hh₂, Or.inl ⟨.deliver ⟨(), b⟩, rfl, rfl⟩⟩
  · rw [PMF.pure_map, step_node_of_not_mem_halted directRelaySys ho₁ ht₁ hunot,
      ProbComp.eval_bind]
    simp only [directRelaySys, relayNodeComp, PushComponent.stateless, PushComponent.ofPure,
      ProbComp.eval_pure, PMF.pure_bind]
    rfl
  · intro m hm c
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [PMF.pure_map, PMF.pure_bind]
    have hrun : runFrom bufferedRelaySys (m' + 2) x₂.1 x₂.2 =
        runFrom bufferedRelaySys m' y₂.1 y₂.2 := by
      rw [runFrom_succ_node_of_pure bufferedRelaySys (m' + 1) ho₂ ht₂ hfnot (s' := ()) (by rfl),
        runFrom_succ_node_of_pure bufferedRelaySys m' hmidOut hmidTok hmidHalted (s' := ())
          (by rfl)]
    rw [hrun, show m' + 2 - 2 = m' by omega]
  · intro m hm c
    rw [PMF.pure_map, PMF.pure_bind]
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        have hrun1 : runFrom bufferedRelaySys 1 x₂.1 x₂.2 = pure mid := by
          rw [runFrom_succ_node_of_pure bufferedRelaySys 0 ho₂ ht₂ hfnot (s' := ()) (by rfl),
            runFrom_zero]
        rw [hrun1, ProbComp.eval_pure, PMF.pure_map, PMF.pure_apply, hmidOut]
        simp only [reduceCtorEq, ↓reduceIte, zero_le]
      | succ m'' =>
        have hrun : runFrom bufferedRelaySys (m'' + 2) x₂.1 x₂.2 =
            runFrom bufferedRelaySys m'' y₂.1 y₂.2 := by
          rw [runFrom_succ_node_of_pure bufferedRelaySys (m'' + 1) ho₂ ht₂ hfnot (s' := ())
              (by rfl),
            runFrom_succ_node_of_pure bufferedRelaySys m'' hmidOut hmidTok hmidHalted (s' := ())
              (by rfl)]
        rw [hrun, show m'' + 1 + 1 - 1 = m'' + 1 by omega]
        exact eval_runFrom_some_mono bufferedRelaySys (Nat.le_succ m'') y₂.1 y₂.2 c

private def relayBurstSim : BurstSim directRelaySys bufferedRelaySys 2 where
  Rel := relayBurstRel
  output_eq h := by
    rcases h with ⟨ho₁, ho₂, _⟩ | ⟨c, hc₁, hc₂⟩
    · exact ho₁.trans ho₂.symm
    · exact hc₁.trans hc₂.symm
  step_match {x₁ x₂} h hNone := by
    rcases h with ⟨ho₁, ho₂, hh₁, hh₂, ⟨d, ht₁, ht₂⟩ | ⟨b, ht₁, ht₂⟩⟩ | ⟨c, hc₁, _⟩
    · exact relayBurst_envStep x₁ x₂ d ho₁ ho₂ hh₁ hh₂ ht₁ ht₂
    · exact relayBurst_hopStep x₁ x₂ b ho₁ ho₂ hh₁ hh₂ ht₁ ht₂
    · cases hNone.symm.trans hc₁

private theorem relayBurst_distribution_and_separation (aux : List Bool) :
    (run bufferedRelaySys aux 3).eval ≠ (run directRelaySys aux 3).eval ∧
      (run bufferedRelaySys aux 6).eval (some true) = 1 ∧
      (exec bufferedRelaySys aux 4).eval = PMF.pure true := by
  have hInit : ∃ μ₀ : PMF (SystemState directRelaySys × SystemState bufferedRelaySys),
      (∀ st ∈ μ₀.support, relayBurstSim.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem directRelaySys).eval ∧
      μ₀.map Prod.snd = (initSystem bufferedRelaySys).eval := by
    refine ⟨PMF.pure (relayInitState₁, relayInitState₂), fun st hst => ?_, ?_, ?_⟩
    · rw [PMF.mem_support_pure_iff] at hst
      subst hst
      exact Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl ⟨.start aux, rfl, rfl⟩⟩
    · rw [PMF.pure_map, relayInitState₁_pure]
    · rw [PMF.pure_map, relayInitState₂_pure]
  have hle : (run directRelaySys aux 3).eval (some true) ≤
      (run bufferedRelaySys aux 6).eval (some true) :=
    (eval_run_burst_le relayBurstSim aux hInit).1 3 true
  simp only [directRelay_run3, PMF.pure_apply, ↓reduceIte] at hle
  have hRun6 : (run bufferedRelaySys aux 6).eval (some true) = 1 :=
    le_antisymm (PMF.coe_le_one _ _) hle
  have hSep : (run bufferedRelaySys aux 3).eval ≠ (run directRelaySys aux 3).eval := by
    rw [bufferedRelay_run3, directRelay_run3]
    intro heq
    have h := congrArg (fun p : PMF (Option Bool) => p none) heq
    simp only [PMF.pure_apply, ↓reduceIte, reduceCtorEq] at h
    exact one_ne_zero h
  have hExec4 : (exec bufferedRelaySys aux 4).eval = PMF.pure true := by
    rw [eval_exec, bufferedRelay_run4, PMF.pure_map]
    rfl
  exact ⟨hSep, hRun6, hExec4⟩

/-! ### `reindexSystem` and `congr_sig` tests -/

private def boolSwapEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private def bufferedRelaySwapped : TypedSystem relayPortSig (fun _ : Bool => relayPortSig) where
  env := relayEnv
  comp _ := relayNodeComp
  wiring :=
    { fromEnv := fun _ => .toNode true ()
      fromNode := fun i _ => if i then .toNode false () else .toEnv () }

private theorem bufferedRelay_congr_sig (aux : List Bool) (fuel : ℕ) :
    (exec (reindexSystem boolSwapEquiv bufferedRelaySys) aux fuel).eval =
        (exec bufferedRelaySwapped aux fuel).eval ∧
      (exec bufferedRelaySys aux fuel).eval = (exec bufferedRelaySwapped aux fuel).eval := by
  have hrun :
      run (reindexSystem boolSwapEquiv bufferedRelaySys) aux fuel =
        run bufferedRelaySwapped aux fuel := by
    refine run_congr_sig (rfl : (fun _ : Bool => relayPortSig) = fun _ : Bool => relayPortSig)
      (reindexSystem boolSwapEquiv bufferedRelaySys) bufferedRelaySwapped rfl
      (fun _ => HEq.rfl) (fun q => ?_) (fun i p₁ p₂ _ => ?_) aux fuel
    · cases q
      dsimp [reindexSystem, reindexWiring, bufferedRelaySys, bufferedRelaySwapped, boolSwapEquiv]
      exact reindexDest_toNode_heq boolSwapEquiv rfl rfl HEq.rfl
    · cases i <;> cases p₁ <;> cases p₂ <;>
        dsimp [reindexSystem, reindexWiring, bufferedRelaySys, bufferedRelaySwapped, boolSwapEquiv]
      · exact reindexDest_toEnv_heq boolSwapEquiv rfl
      · exact reindexDest_toNode_heq boolSwapEquiv rfl rfl HEq.rfl
  have hexec : (exec (reindexSystem boolSwapEquiv bufferedRelaySys) aux fuel).eval =
      (exec bufferedRelaySwapped aux fuel).eval := by
    rw [eval_exec, eval_exec, hrun]
  exact ⟨hexec, (eval_exec_reindexSystem boolSwapEquiv bufferedRelaySys aux fuel).symm.trans hexec⟩

end CslibFrontierTests.Crypto.UCTypedPushSimulation
