/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete

/-!
# Concrete Step-Budget Tests for `UC.TypedPush`

Standalone private test suite exercising every public definition and theorem in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`:

1. **Halting stability, node reindexing & factor-1 equivalence (`burstFastSystem`, `twoNodeSys`,
   `twoNodeSwapped`):** witnesses `typedPush_fuel_indistinguishableWithin`,
   `eval_typedPushGame_true`, `eval_typedPushTimeoutGame_true`,
   `typedPush_reindexSystem_indistinguishableWithin`, and
   `typedPush_burstSim_one_indistinguishableWithin` on two distinct `Fin 2` systems whose node
   roles and wiring are swapped via `Equiv.swap 0 1`.
2. **Stuttering burst transfer & sub-`k` sharpness (`burstSlowSystem`):** verifies `k * n` positive
   transfer via `typedPush_burstSim_indistinguishableWithin` (`burstFastSlowSim`,
   `burstFastSlow_coupledInit`) and refutes every sub-`k` factor `s < k` (`3 ≤ k`) via
   `advantage_burstFast_burstSlow_of_lt` and `Game.IndistinguishableWithin.not_of_lt`.
3. **Non-halting tail sharpness (`tailSharpSystem`):** directly exercises
   `tailSharp_eq_pure_false_one`, `succProbability_tailSharp_three`,
   `succProbability_tailSharpTimeout_one`, `advantage_tailSharp_eq`, `tailSharpSelfBurstSim`, and
   `tailSharp_coupledInit`, verifying positive `typedPush_fuel_indistinguishableWithin` and
   `typedPush_burstSim_indistinguishableWithin` bounds at `1 / 2 < 1` and refuting every bound
   strictly below `(m : ℝ≥0) / (d + 1)` (at `1 / 4 < 1 / 2` and `3 / 4 < 1`) via
   `Game.IndistinguishableWithin.not_of_lt`.
4. **Pull-to-push step transfers (`ucTypedPushGame`):** instantiates
   `ucTypedPushGame_eq_ucGame_of_withinCalls`, `ucTypedPushGame_indistinguishableWithin_ucGame`,
   `ucTypedPushGame_indistinguishableWithin`, and `ucTypedPushGame_compSim_indistinguishableWithin`
   with a `1`-query `echoProto` / `altEchoProto` pair, concrete `PMF.pure true` evaluation on
   `echoProbeEnv`, a `1`-query adversary `pingAdv`, and a `1`-advantage break when honest party
   outputs diverge.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcTypedPush

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Halting stability, node reindexing, and factor-1 equivalence -/

private theorem burstFast_halts_within_one (n : ℕ) (hn : 1 ≤ n) (aux : List Bool) :
    Game.succProbability (typedPushTimeoutGame burstFastSystem aux n) ≤ 0 := by
  rw [Game.succProbability, eval_typedPushTimeoutGame_true, eval_run_burstFast aux hn,
    PMF.pure_apply]
  simp

private theorem burstFast_fuel_zero_witness :
    typedPushGame burstFastSystem [] 1 true = 1 ∧
    typedPushTimeoutGame burstFastSystem [] 1 true = 0 ∧
    Game.advantage (typedPushGame burstFastSystem [] 1)
      (typedPushGame burstFastSystem [] 5) = 0 := by
  have hind := typedPush_fuel_indistinguishableWithin burstFastSystem (fun n => n + 4)
    (fun n => by omega) (Within := fun n (_ : Unit) _ => 1 ≤ n) (tail := fun _ _ => 0)
    fun n _ aux hn => burstFast_halts_within_one n hn aux
  have h0 : Game.advantage (typedPushGame burstFastSystem [] 1)
      (typedPushGame burstFastSystem [] 5) = 0 :=
    nonpos_iff_eq_zero.mp (hind 1 () [] (le_refl 1))
  refine ⟨?_, ?_, h0⟩
  · rw [eval_typedPushGame_true, eval_run_burstFast [] (le_refl 1)]
    simp
  · rw [eval_typedPushTimeoutGame_true, eval_run_burstFast [] (le_refl 1)]
    simp

private def twoNodeSys : TypedSystem burstEnvSig (fun _ : Fin 2 => burstNodeSig) where
  env := EnvComponent.stateless fun
    | .start _ => .emit () ()
    | .deliver _ => .decide true
    | .resume => .decide false
  comp j := PushComponent.stateless fun _ => .emit (decide (j = 1)) ()
  wiring :=
    { fromEnv _ := .toNode 0 ()
      fromNode
        | 0, false => .toNode 1 ()
        | 0, true => .toNode 1 ()
        | 1, _ => .toEnv () }

private def twoNodeSwapped : TypedSystem burstEnvSig (fun _ : Fin 2 => burstNodeSig) where
  env := twoNodeSys.env
  comp j := PushComponent.stateless fun _ => .emit (decide (j = 0)) ()
  wiring :=
    { fromEnv _ := .toNode 1 ()
      fromNode
        | 1, false => .toNode 0 ()
        | 1, true => .toNode 0 ()
        | 0, _ => .toEnv () }

private theorem eval_run_twoNodeSys_four (aux : List Bool) :
    (run twoNodeSys aux 4).eval = PMF.pure (some true) := by
  have hinit : (initSystem twoNodeSys).eval = PMF.pure ⟨(), fun _ => ()⟩ :=
    eval_initSystem_of_pure twoNodeSys ⟨(), fun _ => ()⟩ rfl fun _ => rfl
  rw [eval_run, hinit, PMF.pure_bind]
  have hE1 : twoNodeSys.env.handle (.start aux) () = pure (.emit () (), ()) := rfl
  have hN0 : (twoNodeSys.comp 0).handle ⟨(), ()⟩ () = pure (.emit false (), ()) := rfl
  have hN1 : (twoNodeSys.comp 1).handle ⟨(), ()⟩ () = pure (.emit true (), ()) := rfl
  have hE2 : twoNodeSys.env.handle (.deliver ⟨(), ()⟩) () = pure (.decide true, ()) := rfl
  rw [runFrom_succ_env_of_pure twoNodeSys 3 rfl rfl hE1,
    runFrom_succ_node_of_pure twoNodeSys 2
      (by simp [SchedulerState.stepEnv_emit, SchedulerState.initial]) rfl
      (by simp [SchedulerState.stepEnv_emit, SchedulerState.initial]) hN0,
    runFrom_succ_node_of_pure twoNodeSys 1
      (by simp [SchedulerState.stepNode_emit, SchedulerState.stepEnv_emit,
        SchedulerState.initial]) rfl
      (by simp [SchedulerState.stepNode_emit, SchedulerState.stepEnv_emit,
        SchedulerState.initial]) hN1,
    runFrom_succ_env_of_pure twoNodeSys 0
      (by simp [SchedulerState.stepNode_emit, SchedulerState.stepEnv_emit,
        SchedulerState.initial]) rfl hE2,
    runFrom_zero]
  simp [SchedulerState.stepEnv_decide]

private theorem twoNode_reindex_witness :
    typedPushGame twoNodeSys [] 4 true = 1 ∧
    typedPushGame (reindexSystem (Equiv.swap (0 : Fin 2) 1) twoNodeSys) [] 4 true = 1 ∧
    Game.advantage
      (typedPushGame (reindexSystem (Equiv.swap (0 : Fin 2) 1) twoNodeSys) [] 4)
      (typedPushGame twoNodeSys [] 4) = 0 := by
  have hind := typedPush_reindexSystem_indistinguishableWithin
    (Equiv.swap (0 : Fin 2) 1) twoNodeSys (fun _ (_ : Unit) _ => True)
  have h0 : Game.advantage
      (typedPushGame (reindexSystem (Equiv.swap (0 : Fin 2) 1) twoNodeSys) [] 4)
      (typedPushGame twoNodeSys [] 4) = 0 :=
    nonpos_iff_eq_zero.mp (hind 4 () [] trivial)
  have hsys : typedPushGame twoNodeSys [] 4 true = 1 := by
    rw [eval_typedPushGame_true, eval_run_twoNodeSys_four]
    simp
  have hre : typedPushGame (reindexSystem (Equiv.swap (0 : Fin 2) 1) twoNodeSys) [] 4 true = 1 := by
    rw [typedPushGame, eval_exec_reindexSystem]
    exact hsys
  exact ⟨hsys, hre, h0⟩

private def swapTok (t : ActiveToken burstEnvSig (fun _ : Fin 2 => burstNodeSig)) :
    ActiveToken burstEnvSig (fun _ : Fin 2 => burstNodeSig) :=
  match t with
  | .env d => .env d
  | .node i inp => .node (Equiv.swap (0 : Fin 2) 1 i) inp

private def TwoNodeSwapRel (x₁ : SysCfg twoNodeSys) (x₂ : SysCfg twoNodeSwapped) : Prop :=
  x₂.1.token = swapTok x₁.1.token ∧
  x₂.1.halted = x₁.1.halted.map (Equiv.swap (0 : Fin 2) 1).toEmbedding ∧
  x₂.1.output = x₁.1.output

private theorem twoNodeSwap_step_rel {x₁ : SysCfg twoNodeSys} {x₂ : SysCfg twoNodeSwapped}
    (hrel : TwoNodeSwapRel x₁ x₂) (ho₁ : x₁.1.output = none) :
    ∃ y₁ y₂, step twoNodeSys x₁.1 x₁.2 = pure y₁ ∧
      step twoNodeSwapped x₂.1 x₂.2 = pure y₂ ∧ TwoNodeSwapRel y₁ y₂ := by
  rcases x₁ with ⟨ts₁, st₁⟩
  rcases x₂ with ⟨ts₂, st₂⟩
  dsimp only [TwoNodeSwapRel] at hrel ho₁
  rcases hrel with ⟨htok, hhalt, hout⟩
  have ho₂ : ts₂.output = none := hout.trans ho₁
  cases ht₁ : ts₁.token with
  | env d =>
    have ht₂ : ts₂.token = .env d := by simpa [swapTok, ht₁] using htok
    rw [step_env twoNodeSys ho₁ ht₁ st₁, step_env twoNodeSwapped ho₂ ht₂ st₂]
    cases d with
    | start aux =>
      refine ⟨_, _, rfl, rfl, ?_, hhalt, hout⟩
      simp [SchedulerState.stepEnv_emit, ActiveToken.ofDest, swapTok, twoNodeSys, twoNodeSwapped]
    | deliver msg =>
      exact ⟨_, _, rfl, rfl, htok, hhalt, rfl⟩
    | resume =>
      exact ⟨_, _, rfl, rfl, htok, hhalt, rfl⟩
  | node i inp =>
    have ht₂ : ts₂.token = .node (Equiv.swap (0 : Fin 2) 1 i) inp := by
      simpa [swapTok, ht₁] using htok
    have hmem : Equiv.swap (0 : Fin 2) 1 i ∈ ts₂.halted ↔ i ∈ ts₁.halted := by
      simp [hhalt]
    by_cases hh : i ∈ ts₁.halted
    · rw [step_node_of_mem_halted twoNodeSys ho₁ ht₁ hh st₁,
        step_node_of_mem_halted twoNodeSwapped ho₂ ht₂ (hmem.mpr hh) st₂]
      exact ⟨_, _, rfl, rfl, rfl, hhalt, hout⟩
    · rw [step_node_of_not_mem_halted twoNodeSys ho₁ ht₁ hh st₁,
        step_node_of_not_mem_halted twoNodeSwapped ho₂ ht₂ (fun h => hh (hmem.mp h)) st₂]
      fin_cases i
      · refine ⟨_, _, rfl, rfl, ?_, hhalt, hout⟩
        simp [SchedulerState.stepNode_emit, ActiveToken.ofDest, swapTok, twoNodeSys, twoNodeSwapped]
      · refine ⟨_, _, rfl, rfl, ?_, hhalt, hout⟩
        simp [SchedulerState.stepNode_emit, ActiveToken.ofDest, swapTok, twoNodeSys, twoNodeSwapped]

private def twoNodeSwapBurstOne : BurstSim twoNodeSys twoNodeSwapped 1 where
  Rel := TwoNodeSwapRel
  output_eq h := h.2.2.symm
  step_match := by
    intro x₁ x₂ hrel hnone
    rcases twoNodeSwap_step_rel hrel hnone with ⟨y₁, y₂, h1, h2, hy⟩
    refine BurstSim.step_of_eq (le_refl 1) TwoNodeSwapRel (PMF.pure (y₁, y₂)) ?_ ?_ ?_
    · intro p hp
      simp only [PMF.mem_support_pure_iff] at hp
      subst hp
      exact hy
    · simp [h1]
    · simp [h2]

private theorem twoNode_burst_one_witness :
    Game.IndistinguishableWithin (typedPushGame twoNodeSys) (typedPushGame twoNodeSwapped)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    typedPushGame twoNodeSwapped [] 4 true = 1 := by
  have hinit : ∀ aux, ∃ μ₀ : PMF (SystemState twoNodeSys × SystemState twoNodeSwapped),
      (∀ st ∈ μ₀.support, twoNodeSwapBurstOne.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem twoNodeSys).eval ∧
      μ₀.map Prod.snd = (initSystem twoNodeSwapped).eval := fun aux => by
    let s₁ : SystemState twoNodeSys := ⟨(), fun _ => ()⟩
    let s₂ : SystemState twoNodeSwapped := ⟨(), fun _ => ()⟩
    refine ⟨PMF.pure (s₁, s₂), ?_, ?_, ?_⟩
    · intro st hst
      simp only [PMF.mem_support_pure_iff] at hst
      subst hst
      exact ⟨rfl, rfl, rfl⟩
    · rw [PMF.pure_map]
      exact (eval_initSystem_of_pure twoNodeSys s₁ rfl fun _ => rfl).symm
    · rw [PMF.pure_map]
      exact (eval_initSystem_of_pure twoNodeSwapped s₂ rfl fun _ => rfl).symm
  have hind := typedPush_burstSim_one_indistinguishableWithin twoNodeSwapBurstOne hinit
    (fun _ (_ : Unit) _ => True)
  have heq : (run twoNodeSys [] 4).eval = (run twoNodeSwapped [] 4).eval :=
    eval_run_burst_eq_of_one twoNodeSwapBurstOne [] 4 (hinit [])
  have htrue : typedPushGame twoNodeSwapped [] 4 true = 1 := by
    rw [eval_typedPushGame_true, ← heq, eval_run_twoNodeSys_four]
    simp
  exact ⟨hind, htrue⟩

/-! ### 2. `k`-burst transfer and exact sub-`k` sharpness separations -/

private theorem burstFastSlow_positive_withinSteps {k : ℕ} (hk : 3 ≤ k) :
    Game.IndistinguishableWithin (typedPushGame burstFastSystem)
      (fun aux n => typedPushGame (burstSlowSystem k) aux (k * n))
      (fun n (_ : Unit) _ => 1 ≤ n) (fun _ _ => 0) :=
  typedPush_burstSim_indistinguishableWithin (by omega : 1 ≤ k) (burstFastSlowSim hk)
    (burstFastSlow_coupledInit hk) fun n _ aux hn => burstFast_halts_within_one n hn aux

private theorem burstSlow_four_reaches_true (aux : List Bool) :
    typedPushGame (burstSlowSystem 4) aux 4 = PMF.pure true := by
  simp [typedPushGame, eval_exec, eval_run_burstSlow_ge (by omega : 3 ≤ 4) (le_refl 4) aux]

private theorem burstSlow_three_misses_four (aux : List Bool) :
    typedPushGame (burstSlowSystem 4) aux 3 = PMF.pure false := by
  simp [typedPushGame, eval_exec, eval_run_burstSlow_lt (by omega : 3 ≤ 4) (by omega : 3 < 4) aux]

private theorem not_burstFastSlow_sub_k {k s : ℕ} (hk : 3 ≤ k) (hs : s < k)
    {ε : ℕ → Unit → ℝ≥0} (hε : ε 1 () < 1) :
    ¬ Game.IndistinguishableWithin (typedPushGame burstFastSystem)
        (fun aux n => typedPushGame (burstSlowSystem k) aux (s * n))
        (fun n (_ : Unit) _ => 1 ≤ n) ε := by
  refine Game.IndistinguishableWithin.not_of_lt 1 () ([] : List Bool) (le_refl 1) ?_
  simpa only [Nat.mul_one, advantage_burstFast_burstSlow_of_lt hk hs] using hε

private theorem not_burstSlow_sub_four :
    ¬ Game.IndistinguishableWithin (typedPushGame burstFastSystem)
        (fun aux n => typedPushGame (burstSlowSystem 4) aux (3 * n))
        (fun n (_ : Unit) _ => 1 ≤ n) (fun _ _ => 1 / 2) :=
  not_burstFastSlow_sub_k (k := 4) (s := 3) (by omega) (by omega) (by norm_num)

/-! ### 3. Non-halting tail bounds and exact tail-mass sharpness -/

private theorem tailSharp_fuel_and_burst_concrete :
    typedPushGame (tailSharpSystem 1 1) [] 1 = PMF.pure false ∧
    Game.succProbability (typedPushGame (tailSharpSystem 1 1) [] 3) = 1 / 2 ∧
    Game.succProbability (typedPushTimeoutGame (tailSharpSystem 1 1) [] 1) = 1 / 2 ∧
    Game.advantage (typedPushGame (tailSharpSystem 1 1) [] 1)
      (typedPushGame (tailSharpSystem 1 1) [] 3) = 1 / 2 ∧
    ((1 : ℝ≥0) / 2 < 1) ∧
    Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 1))
      (fun aux n => typedPushGame (tailSharpSystem 1 1) aux (3 * n))
      (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 2) ∧
    ¬ Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 1))
        (fun aux n => typedPushGame (tailSharpSystem 1 1) aux (3 * n))
        (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 4) ∧
    ¬ Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 0))
        (fun aux n => typedPushGame (tailSharpSystem 1 0) aux (3 * n))
        (fun n (_ : Unit) _ => n = 1) (fun _ _ => 3 / 4) := by
  have h1 : typedPushGame (tailSharpSystem 1 1) [] 1 = PMF.pure false :=
    tailSharp_eq_pure_false_one 1 1 []
  have h3 : Game.succProbability (typedPushGame (tailSharpSystem 1 1) [] 3) = 1 / 2 := by
    rw [succProbability_tailSharp_three 1 1 (by omega) []]
    norm_num
  have hto : Game.succProbability (typedPushTimeoutGame (tailSharpSystem 1 1) [] 1) = 1 / 2 := by
    rw [succProbability_tailSharpTimeout_one 1 1 (by omega) []]
    norm_num
  have hadv : Game.advantage (typedPushGame (tailSharpSystem 1 1) [] 1)
      (typedPushGame (tailSharpSystem 1 1) [] 3) = 1 / 2 := by
    rw [advantage_tailSharp_eq 1 1 (by omega) [], hto]
  have hTail : Game.SuccWithin (typedPushTimeoutGame (tailSharpSystem 1 1))
      (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 2) := by
    rintro n _ aux rfl
    rw [succProbability_tailSharpTimeout_one 1 1 (by omega) aux]
    norm_num
  have hfuel : Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 1))
      (fun aux n => typedPushGame (tailSharpSystem 1 1) aux (3 * n))
      (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 2) :=
    typedPush_fuel_indistinguishableWithin (tailSharpSystem 1 1) (fun n => 3 * n)
      (fun n => by omega) hTail
  have hburst : Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 1))
      (fun aux n => typedPushGame (tailSharpSystem 1 1) aux (3 * n))
      (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 2) :=
    typedPush_burstSim_indistinguishableWithin (by omega : 1 ≤ 3)
      (tailSharpSelfBurstSim 1 1 (k := 3) (by omega))
      (fun aux => tailSharp_coupledInit 1 1 (k := 3) (by omega) aux) hTail
  have hnotHalf : ¬ Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 1))
      (fun aux n => typedPushGame (tailSharpSystem 1 1) aux (3 * n))
      (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 4) := by
    refine Game.IndistinguishableWithin.not_of_lt 1 () ([] : List Bool) rfl ?_
    simpa only [Nat.mul_one, hadv] using (by norm_num : (1 : ℝ≥0) / 4 < 1 / 2)
  have hnotOne : ¬ Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 0))
      (fun aux n => typedPushGame (tailSharpSystem 1 0) aux (3 * n))
      (fun n (_ : Unit) _ => n = 1) (fun _ _ => 3 / 4) := by
    refine Game.IndistinguishableWithin.not_of_lt 1 () ([] : List Bool) rfl ?_
    rw [Nat.mul_one, advantage_tailSharp_eq 1 0 (by omega) [],
      succProbability_tailSharpTimeout_one 1 0 (by omega) []]
    norm_num
  have _ := hfuel
  exact ⟨h1, h3, hto, hadv, by norm_num, hburst, hnotHalf, hnotOne⟩

/-! ### 4. Pull-to-push concrete transfers via `ucTypedPushGame` -/

private def echoProto : UC.Protocol 1 Bool Bool Bool Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl (_, x) => return some x
        | .inr q => return q }

private def altEchoProto : UC.Protocol 1 Bool Bool Bool Bool :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle := fun
        | .inl (_, x) => return some x
        | .inr q => do
          modify Bool.not
          return q }

private def constProto (b : Bool) : UC.Protocol 1 Bool Bool Bool Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl _ => return some b
        | .inr _ => return b }

private def pingAdv : UC.ExecAdversary 1 Bool Bool Bool Bool Bool Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun q s => (fun _ => (q, s)) <$> ProbOracleComp.query (.inr q) }

private theorem pingAdv_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (pingAdv κ C).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure () 1, fun q s => ?_⟩
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr q)))

private def idSim : UC.Adversary 1 (UC.RoutedNetQ 1 Bool Bool) (UC.RoutedNetR Bool Bool)
    (UC.RoutedNetQ 1 Bool Bool) (UC.RoutedNetR Bool Bool) :=
  UC.dummyAdversary 1 _ _

private theorem idSim_isBounded (κ : ℕ) (C : Finset (Fin 1)) : (idSim κ C).IsBounded 1 :=
  Machine.isBounded_id _

private theorem echo_altEcho_dummy_indist :
    Game.IndistinguishableWithin (ucDummyGame echoProto) (ucGame altEchoProto idSim)
      ucWithinCalls (fun _ _ => 0) := by
  intro κ _ test _
  let P₁ := corruptRouter test.corrupted (echoProto κ test.corrupted)
  let P₂ := corruptRouter test.corrupted (altEchoProto κ test.corrupted)
  have hstep :
      ∀ (q : (Fin 1 × Bool) ⊕ UC.RoutedNetQ 1 Bool Bool) (s₁ : Unit) (s₂ : Bool)
        (k₁ : (protocolSpec 1 Bool Bool (UC.RoutedNetQ 1 Bool Bool)
            (UC.RoutedNetR Bool Bool)) q × Unit → ProbOracleComp OracleSpec.empty Bool)
        (k₂ : (protocolSpec 1 Bool Bool (UC.RoutedNetQ 1 Bool Bool)
            (UC.RoutedNetR Bool Bool)) q × Bool → ProbOracleComp OracleSpec.empty Bool),
        True → True → (∀ r s₁' s₂', True → k₁ (r, s₁') = k₂ (r, s₂')) →
        ((P₁.handle q).run s₁ >>= k₁) = ((P₂.handle q).run s₂ >>= k₂) := by
    intro q s₁ s₂ k₁ k₂ _ _ hk
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | b⟩
    · dsimp only [P₁, P₂, corruptRouter, routeNet, echoProto, altEchoProto]
      by_cases hi : i ∈ test.corrupted
      · simp only [hi, ↓reduceIte]
        rw [StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
        exact hk none s₁ s₂ trivial
      · simp only [hi, ↓reduceIte]
        rw [StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
        exact hk (some x) s₁ s₂ trivial
    · dsimp only [P₁, P₂, corruptRouter, routeNet, echoProto, altEchoProto]
      by_cases hi : i ∈ test.corrupted
      · simp only [hi, ↓reduceIte]
        rw [StateT.run_map, StateT.run_map, StateT.run_pure, StateT.run_pure, map_pure, map_pure,
          pure_bind, pure_bind]
        exact hk (Sum.inl (some x)) s₁ s₂ trivial
      · simp only [hi, ↓reduceIte]
        rw [StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
        exact hk (Sum.inl none) s₁ s₂ trivial
    · dsimp only [P₁, P₂, corruptRouter, routeNet, echoProto, altEchoProto]
      rw [StateT.run_map, StateT.run_map, StateT.run_pure, StateT.run_bind,
        show (modify Bool.not : StateT Bool (ProbOracleComp OracleSpec.empty) Unit).run s₂ =
          pure ((), !s₂) from rfl,
        pure_bind, StateT.run_pure, map_pure, map_pure, pure_bind, pure_bind]
      exact hk (Sum.inr b) s₁ (!s₂) trivial
  let s₁₀ : P₁.State := ()
  let s₂₀ : P₂.State := false
  have hrun := Machine.runFrom_intertwine P₁ P₂ (fun _ => True) (fun _ _ => True)
    (test.env κ test.aux) (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    s₁₀ s₂₀ trivial (fun x => pure x.1) (fun x => pure x.1)
    (fun a _ _ _ => rfl) hstep
  have hcl := congrArg Machine.closeEval hrun
  simp only [bind_pure_comp, Machine.closeEval_map] at hcl
  have heval :
      (UC.exec echoProto (dummyAdversary 1 _ _) test.corrupted test.env κ test.aux).eval =
        (UC.exec altEchoProto idSim test.corrupted test.env κ test.aux).eval := by
    simp only [UC.exec_dummyAdversary, idSim, Machine.eval_run_eq_bind_closeEval]
    change P₁.init.eval.bind (fun s => (Machine.closeEval (P₁.runFrom (test.env κ test.aux) s)).map
        Prod.fst) =
      P₂.init.eval.bind (fun s => (Machine.closeEval (P₂.runFrom (test.env κ test.aux) s)).map
        Prod.fst)
    rw [show P₁.init.eval = PMF.pure s₁₀ from ProbComp.eval_pure s₁₀,
      show P₂.init.eval = PMF.pure s₂₀ from ProbComp.eval_pure s₂₀,
      PMF.pure_bind, PMF.pure_bind]
    exact hcl
  rw [ucDummyGame, ucGame, ucGame, heval, Game.advantage_self]

private theorem pingAdv_push_transfer :
    (∀ κ C, ((UC.compSim idSim pingAdv) κ C).IsBounded (ucCompSimBound 1 1)) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame echoProto pingAdv (fun _ _ => 25))
        (ucTypedPushGame altEchoProto (UC.compSim idSim pingAdv) (fun _ _ => 25))
        (fun κ (_ : Unit) test => ucWithinCalls κ 3 test) (fun _ _ => 0) :=
  ucTypedPushGame_compSim_indistinguishableWithin idSim_isBounded echo_altEcho_dummy_indist
    pingAdv pingAdv_isBounded (bZ := fun _ => 3) (fun _ _ _ h => h)
    (fun _ _ _ _ => by decide) (fun _ _ _ _ => by simp [ucCompSimBound])

private theorem echo_altEcho_push_direct :
    Game.IndistinguishableWithin
      (ucTypedPushGame echoProto pingAdv (fun _ _ => 25))
      (ucTypedPushGame altEchoProto (UC.compSim idSim pingAdv) (fun _ _ => 25))
      (fun κ (_ : Unit) test => ucWithinCalls κ 3 test) (fun _ _ => 0) := by
  have hEm : Game.IndistinguishableWithin (ucGame echoProto pingAdv)
      (ucGame altEchoProto (UC.compSim idSim pingAdv))
      (fun κ (_ : Unit) test => ucWithinCalls κ 3 test) (fun _ _ => 0) :=
    (compSim_indistinguishableWithin_of_dummy echo_altEcho_dummy_indist pingAdv
      pingAdv_isBounded).of_within (fun _ _ => 3) fun _ _ _ h => h
  exact ucTypedPushGame_indistinguishableWithin hEm
    (bZ := fun _ _ => 3) (fun _ _ _ h => h)
    (fun κ C q s => ((pingAdv_isBounded κ C).2 q s).of_le fun q' => by cases q' <;> simp)
    (fun κ C q s => (((compSim_indistinguishableWithin idSim_isBounded echo_altEcho_dummy_indist
      pingAdv pingAdv_isBounded).1 κ C).2 q s).of_le fun q' => by cases q' <;> simp)
    (fun _ _ _ _ => by decide) (fun _ _ _ _ => by simp [ucCompSimBound])

private def echoProbeEnv : UC.Environment 1 Bool Bool Bool Bool :=
  fun _ _ => do
    let o ← queryParty 0 true
    return o == some true

private theorem echoProbe_withinCalls (κ : ℕ) :
    ucWithinCalls κ 1 ⟨∅, echoProbeEnv, []⟩ := by
  rw [ucWithinCalls]
  dsimp only [echoProbeEnv, queryParty, ProbOracleComp.query]
  exact (OracleComp.IsCostBounded.query (spec := probOracleSpec (execSpec 1 Bool Bool Bool Bool))
    (cost := fun _ => 1) (Sum.inr (Sum.inl (0, true)))).bind fun o =>
    OracleComp.IsCostBounded.pure (o == some true) 0

private theorem echo_push_concrete_eval_and_zero_gap :
    Game.advantage
      (ucTypedPushGame echoProto pingAdv (fun _ _ => 25) ⟨∅, echoProbeEnv, []⟩ 0)
      (ucGame echoProto pingAdv ⟨∅, echoProbeEnv, []⟩ 0) = 0 ∧
    ucTypedPushGame echoProto pingAdv (fun _ _ => 25) ⟨∅, echoProbeEnv, []⟩ 0 = PMF.pure true := by
  have hind := ucTypedPushGame_indistinguishableWithin_ucGame echoProto pingAdv (fun _ _ => 25)
    (Within := fun κ (_ : Unit) test => ucWithinCalls κ 3 test)
    (bZ := fun _ _ => 3) (tA := fun _ => 1) (fun _ _ _ h => h)
    (fun κ C q s => ((pingAdv_isBounded κ C).2 q s).of_le fun q' => by cases q' <;> simp)
    (fun _ _ _ _ => by decide)
  have hprobe3 : ucWithinCalls 0 3 ⟨∅, echoProbeEnv, []⟩ :=
    (echoProbe_withinCalls 0).mono (by omega)
  have h0 : Game.advantage
      (ucTypedPushGame echoProto pingAdv (fun _ _ => 25) ⟨∅, echoProbeEnv, []⟩ 0)
      (ucGame echoProto pingAdv ⟨∅, echoProbeEnv, []⟩ 0) = 0 :=
    nonpos_iff_eq_zero.mp (hind 0 () ⟨∅, echoProbeEnv, []⟩ hprobe3)
  have heq : ucTypedPushGame echoProto pingAdv (fun _ _ => 25) ⟨∅, echoProbeEnv, []⟩ 0 =
      ucGame echoProto pingAdv ⟨∅, echoProbeEnv, []⟩ 0 :=
    ucTypedPushGame_eq_ucGame_of_withinCalls echoProto pingAdv (fun _ _ => 25)
      (echoProbe_withinCalls 0)
      (fun q s => ((pingAdv_isBounded 0 ∅).2 q s).of_le fun q' => by cases q' <;> simp)
      (by decide)
  have huc : ucGame echoProto pingAdv ⟨∅, echoProbeEnv, []⟩ 0 = PMF.pure true := by
    let M := execMachine echoProto pingAdv 0 ∅
    let s₀ : M.State := ((), ())
    have hinit : M.init.eval = PMF.pure s₀ := by
      dsimp only [M, execMachine, Machine.comp, corruptRouter, echoProto, liftAdversary,
        Machine.liftRight, pingAdv, s₀]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hrun : M.runFrom (echoProbeEnv 0 []) s₀ = pure (true, s₀) := by
      change M.runFrom (ProbOracleComp.query (.inl (0, true)) >>= fun o =>
        pure (o == some true)) s₀ = pure (true, s₀)
      rw [Machine.runFrom_bind, Machine.runFrom_query,
        execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0)]
      dsimp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        echoProto, pingAdv, s₀]
      rw [StateT.run_pure, map_pure, pure_bind, Machine.runFrom_pure]
      rfl
    rw [ucGame, UC.exec]
    change (M.run (echoProbeEnv 0 [])).eval = PMF.pure true
    rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind, hrun, Machine.closeEval_pure,
      PMF.pure_map]
  exact ⟨h0, heq.trans huc⟩

private theorem ucTypedPushGame_const_separation (κ : ℕ) :
    Game.advantage
      (ucTypedPushGame (constProto true) pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ κ)
      (ucTypedPushGame (constProto false) pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ κ) = 1 := by
  have ht : ucTypedPushGame (constProto true) pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ κ =
      ucGame (constProto true) pingAdv ⟨∅, echoProbeEnv, []⟩ κ :=
    ucTypedPushGame_eq_ucGame_of_withinCalls (constProto true) pingAdv (fun _ _ => 5)
      (echoProbe_withinCalls κ)
      (fun q s => ((pingAdv_isBounded κ ∅).2 q s).of_le fun q' => by cases q' <;> simp)
      (by decide)
  have hf : ucTypedPushGame (constProto false) pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ κ =
      ucGame (constProto false) pingAdv ⟨∅, echoProbeEnv, []⟩ κ :=
    ucTypedPushGame_eq_ucGame_of_withinCalls (constProto false) pingAdv (fun _ _ => 5)
      (echoProbe_withinCalls κ)
      (fun q s => ((pingAdv_isBounded κ ∅).2 q s).of_le fun q' => by cases q' <;> simp)
      (by decide)
  rw [ht, hf, ucGame, ucGame]
  have heq (b : Bool) :
      (UC.exec (constProto b) pingAdv ∅ echoProbeEnv κ []).eval = PMF.pure b := by
    let M := execMachine (constProto b) pingAdv κ ∅
    let s₀ : M.State := ((), ())
    have hinit : M.init.eval = PMF.pure s₀ := by
      dsimp only [M, execMachine, Machine.comp, corruptRouter, constProto, liftAdversary,
        Machine.liftRight, pingAdv, s₀]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hrun : M.runFrom (echoProbeEnv κ []) s₀ = pure (b, s₀) := by
      change M.runFrom (ProbOracleComp.query (.inl (0, true)) >>= fun o =>
        pure (o == some true)) s₀ = pure (b, s₀)
      rw [Machine.runFrom_bind, Machine.runFrom_query,
        execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0)]
      dsimp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        constProto, pingAdv, s₀]
      rw [StateT.run_pure, map_pure, pure_bind, Machine.runFrom_pure]
      cases b <;> rfl
    rw [UC.exec]
    change (M.run (echoProbeEnv κ [])).eval = PMF.pure b
    rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind, hrun, Machine.closeEval_pure,
      PMF.pure_map]
  rw [heq true, heq false]
  simp [Game.advantage_pure_false, Game.succProbability]

end CslibFrontierTests.Crypto.ConcreteUcTypedPush
