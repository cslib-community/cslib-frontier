/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Simulation
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Step-Budget Security, Burst Transfers, and Sharpness for `UC.TypedPush`

This module equips the statically typed single-token push runtime (`UC.TypedPush`) with concrete,
non-asymptotic `Game.IndistinguishableWithin` and `Game.SuccWithin` characterizations over
explicit step budgets `fuel` (`n : ℕ`) and arbitrary resource predicates `{Resource : Type*}`.

All theorems are original library infrastructure in the statistical, unbounded-local-computation,
call-bounded, single-token push runtime (`CslibFrontier.Crypto.Protocols.UC.TypedPush.Link`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Simulation`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridge`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`; no cited quantitative theorem).

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.typedPushGame`: concrete Boolean `(exec S aux fuel).eval`
  game for a closed `TypedSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPushTimeoutGame`: concrete timeout-indicator game
  recording whether `(run S aux fuel).eval` has not yet decided (`none`).
* `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushGame`: `Game` adapter for `ucTypedPushSystem`
  embedded from pull-based `UC.exec` via
  `CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`.
* `Cslib.Crypto.Protocols.UC.TypedPush.burstFastSystem`, `burstSlowSystem`: concrete minimal
  `1`-step vs `k`-step (`k ≥ 3`) stuttering-burst witness systems.
* `Cslib.Crypto.Protocols.UC.TypedPush.tailSharpSystem`: concrete probabilistic witness system
  achieving exact non-halting tail loss `m / (d + 1)` across both fuel truncation and `BurstSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_fuel_indistinguishableWithin`: two-fuel truncation
  bound over arbitrary `{Resource : Type*}` and `Within`.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_reindexSystem_indistinguishableWithin`: exact
  zero-error equivalence under node-index equivalences `e : Node₁ ≃ Node₂`.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_burstSim_indistinguishableWithin`,
  `typedPush_burstSim_one_indistinguishableWithin`: concrete `k * n` step-budget scaling under
  `BurstSim S₁ S₂ k` with explicit timeout tail loss, and exact `k = 1` equivalence.
* `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushGame_eq_ucGame_of_withinCalls`,
  `ucTypedPushGame_indistinguishableWithin_ucGame`,
  `ucTypedPushGame_indistinguishableWithin`,
  `ucTypedPushGame_compSim_indistinguishableWithin`: concrete pull-to-push step transfers lifting
  `ucGame` and `compSim` realizations over
  `CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`.
* `Cslib.Crypto.Protocols.UC.TypedPush.burstFastSlowSim`,
  `advantage_burstFast_burstSlow_of_lt`: exact advantage `1` separation refuting sub-`k` step
  scaling via `Game.IndistinguishableWithin.not_of_lt`.
* `Cslib.Crypto.Protocols.UC.TypedPush.succProbability_tailSharpTimeout_one`,
  `advantage_tailSharp_eq`, `tailSharpSelfBurstSim`: exact tail equality `= m / (d + 1)`
  in both fuel truncation and `BurstSim`.

## Interface lemmas

`eval_typedPushGame_true`, `eval_typedPushTimeoutGame_true`, `burstFastSlow_coupledInit`,
`eval_run_burstFast`, `eval_run_burstSlow_lt`, `eval_run_burstSlow_ge`,
`tailSharp_eq_pure_false_one`, `succProbability_tailSharp_three`, `tailSharp_coupledInit`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation).
* Original concrete `Game.IndistinguishableWithin` and sharpness infrastructure over `UC.TypedPush`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

section GamesAndTruncation

variable {Node : Type} [DecidableEq Node] [FinEnum Node]
  {envSig : PortSig} {nodeSig : Node → PortSig}

/-- Concrete Boolean game view of a fuel-bounded `TypedSystem` run (`exec S aux fuel`). -/
@[expose] noncomputable def typedPushGame (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) : Game :=
  (exec S aux fuel).eval

/-- Concrete timeout-indicator game: outputs `true` exactly when `run S aux fuel` remains undecided
(`none`). -/
@[expose] noncomputable def typedPushTimeoutGame (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) : Game :=
  ((fun r : Option Bool => r.isNone) <$> run S aux fuel).eval

/-- Acceptance probability of `typedPushGame S aux fuel` equals `(run S aux fuel).eval (some true)`.
-/
theorem eval_typedPushGame_true (S : TypedSystem envSig nodeSig) (aux : List Bool) (fuel : ℕ) :
    typedPushGame S aux fuel true = (run S aux fuel).eval (some true) := by
  rw [typedPushGame, eval_exec, PMF.map_apply, tsum_eq_single (some true)]
  · simp
  · intro r hr
    cases r with
    | none => simp
    | some b => cases b <;> simp_all

/-- Timeout probability of `typedPushTimeoutGame S aux fuel` equals `(run S aux fuel).eval none`. -/
theorem eval_typedPushTimeoutGame_true (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) :
    typedPushTimeoutGame S aux fuel true = (run S aux fuel).eval none := by
  rw [typedPushTimeoutGame, ProbComp.eval_map, PMF.map_apply, tsum_eq_single none]
  · simp
  · intro r hr
    cases r with
    | none => exact absurd rfl hr
    | some _ => simp

private theorem advantage_le_of_timeout_bound {S : TypedSystem envSig nodeSig}
    {aux : List Bool} {n : ℕ} {G : Game} {bound : ℝ≥0}
    (h1 : typedPushGame S aux n true ≤ G true + (run S aux n).eval none)
    (h2 : G true ≤ typedPushGame S aux n true + (run S aux n).eval none)
    (hsucc : Game.succProbability (typedPushTimeoutGame S aux n) ≤ bound) :
    Game.advantage (typedPushGame S aux n) G ≤ bound := by
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top _ none) h1 h2
  rw [Game.succProbability, eval_typedPushTimeoutGame_true] at hsucc
  refine NNReal.coe_le_coe.mp (hadv.trans ?_)
  rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top ((run S aux n).eval) none)]
  exact NNReal.coe_le_coe.mpr hsucc

/-- **Concrete two-fuel truncation bound**: enlarging fuel along `f` (`∀ n, n ≤ f n`) shifts
`typedPushGame S` by at most the timeout bound `tail n r` across arbitrary `{Resource : Type*}`
and `Within`. -/
theorem typedPush_fuel_indistinguishableWithin {Resource : Type*}
    (S : TypedSystem envSig nodeSig) (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n)
    {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (hTail : Game.SuccWithin (typedPushTimeoutGame S) Within tail) :
    Game.IndistinguishableWithin (typedPushGame S)
      (fun aux n => typedPushGame S aux (f n)) Within tail := by
  intro n r aux hw
  refine advantage_le_of_timeout_bound ?_ ?_ (hTail n r aux hw)
  · rw [eval_typedPushGame_true, eval_typedPushGame_true]
    exact (eval_run_some_mono S aux (hf n) true).trans le_self_add
  · rw [eval_typedPushGame_true, eval_typedPushGame_true]
    exact eval_run_some_le_add_none S aux (hf n) true

end GamesAndTruncation

section ReindexingConcrete

/-- **Concrete node-reindexing invariance**: transport along `e : Node₁ ≃ Node₂` has exact zero
distinguishing advantage for any `{Resource : Type*}` and `Within`. -/
theorem typedPush_reindexSystem_indistinguishableWithin
    {Node₁ Node₂ : Type} [DecidableEq Node₁] [FinEnum Node₁]
    [DecidableEq Node₂] [FinEnum Node₂] {Resource : Type*}
    {envSig : PortSig} {nodeSig : Node₁ → PortSig}
    (e : Node₁ ≃ Node₂) (S : TypedSystem envSig nodeSig)
    (Within : ℕ → Resource → List Bool → Prop) :
    Game.IndistinguishableWithin (typedPushGame (reindexSystem e S)) (typedPushGame S)
      Within (fun _ _ => 0) := by
  intro n _ aux _
  simp only [typedPushGame, eval_exec_reindexSystem, Game.advantage_self, le_rfl]

end ReindexingConcrete

section BurstSimulationConcrete

variable {Node₁ Node₂ : Type} [DecidableEq Node₁] [FinEnum Node₁]
  [DecidableEq Node₂] [FinEnum Node₂]
  {eSig₁ : PortSig} {nSig₁ : Node₁ → PortSig}
  {eSig₂ : PortSig} {nSig₂ : Node₂ → PortSig}

/-- **Concrete `k`-burst simulation transfer**: for `1 ≤ k`, a coupled `BurstSim S₁ S₂ k` induces
`Game.IndistinguishableWithin` between `S₁` at `n` steps and `S₂` at `k * n` steps with loss bounded
by `tail n r` across any `{Resource : Type*}` and `Within`. -/
theorem typedPush_burstSim_indistinguishableWithin {Resource : Type*} {k : ℕ} (hk : 1 ≤ k)
    {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}
    (bs : BurstSim S₁ S₂ k)
    (hInit : ∀ aux, ∃ μ₀ : PMF (SystemState S₁ × SystemState S₂),
      (∀ st ∈ μ₀.support, bs.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₁).eval ∧ μ₀.map Prod.snd = (initSystem S₂).eval)
    {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (hTail : Game.SuccWithin (typedPushTimeoutGame S₁) Within tail) :
    Game.IndistinguishableWithin (typedPushGame S₁)
      (fun aux n => typedPushGame S₂ aux (k * n)) Within tail := by
  intro n r aux hw
  have hburst := eval_run_burst_le bs aux (hInit aux)
  have hle_mul : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  refine advantage_le_of_timeout_bound ?_ ?_ (hTail n r aux hw)
  · rw [eval_typedPushGame_true, eval_typedPushGame_true, Nat.mul_comm k n]
    exact (hburst.1 n true).trans le_self_add
  · rw [eval_typedPushGame_true, eval_typedPushGame_true, Nat.mul_comm k n]
    exact (hburst.2 (n * k) true).trans
      (eval_run_some_le_add_none S₁ aux (Nat.mul_comm k n ▸ hle_mul) true)

/-- **Factor-`1` concrete equivalence**: a `BurstSim S₁ S₂ 1` yields zero distinguishing error at
equal step budgets for arbitrary `{Resource : Type*}` and `Within`. -/
theorem typedPush_burstSim_one_indistinguishableWithin {Resource : Type*}
    {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}
    (bs : BurstSim S₁ S₂ 1)
    (hInit : ∀ aux, ∃ μ₀ : PMF (SystemState S₁ × SystemState S₂),
      (∀ st ∈ μ₀.support, bs.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₁).eval ∧ μ₀.map Prod.snd = (initSystem S₂).eval)
    (Within : ℕ → Resource → List Bool → Prop) :
    Game.IndistinguishableWithin (typedPushGame S₁) (typedPushGame S₂)
      Within (fun _ _ => 0) := by
  intro n _ aux _
  simp only [typedPushGame, eval_exec, eval_run_burst_eq_of_one bs aux n (hInit aux),
    Game.advantage_self, le_rfl]

end BurstSimulationConcrete

section PullToPushConcrete

/-- Concrete `Game` adapter for `ucTypedPushSystem π A` from
`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`. -/
@[expose] noncomputable def ucTypedPushGame {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol m In Out NetQ NetR)
    (A : UC.ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ)
    (test : UCTest m In Out AdvQ AdvR) (κ : ℕ) : Game :=
  typedPushGame (ucTypedPushSystem π A test.corrupted test.env κ) test.aux (fuel κ test.aux)

/-- Pointwise pull-to-push game equality under `ucWithinCalls` and sufficient scheduler fuel
`ucPullBridgeFuel qZ tA ≤ fuel κ test.aux`. -/
theorem ucTypedPushGame_eq_ucGame_of_withinCalls {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol m In Out NetQ NetR)
    (A : UC.ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) {κ qZ tA : ℕ}
    {test : UCTest m In Out AdvQ AdvR}
    (hZ : ucWithinCalls κ qZ test)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ test.corrupted).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel qZ tA ≤ fuel κ test.aux) :
    ucTypedPushGame π A fuel test κ = ucGame π A test κ :=
  eval_exec_ucTypedPushSystem π A test.corrupted test.env κ test.aux
    (hZ.of_le fun q => by cases q <;> simp) hA hfuel

/-- Zero-error `Game.IndistinguishableWithin` equivalence between `ucTypedPushGame` and `ucGame`
over any `{Resource : Type*}` and `Within` satisfying `ucWithinCalls` and sufficient fuel. -/
theorem ucTypedPushGame_indistinguishableWithin_ucGame {m : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (π : UC.Protocol m In Out NetQ NetR)
    (A : UC.ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UCTest m In Out AdvQ AdvR → Prop}
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ test.aux) test)
    (hA : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hfuel : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ test.aux) (tA κ) ≤ fuel κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame π A fuel) (ucGame π A)
      Within (fun _ _ => 0) := by
  intro κ r test hw
  rw [ucTypedPushGame_eq_ucGame_of_withinCalls π A fuel
    (hZ κ r test hw) (hA κ test.corrupted) (hfuel κ r test hw)]
  simp only [Game.advantage_self, le_rfl]

/-- Transfer any concrete `ucGame` security theorem over arbitrary `{Resource : Type*}` and
`Within` into `ucTypedPushGame` once `fuel₁` and `fuel₂` meet the pull-to-push step thresholds. -/
theorem ucTypedPushGame_indistinguishableWithin {m : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {Resource : Type*}
    {π : UC.Protocol m In Out NetQ₁ NetR₁} {φ : UC.Protocol m In Out NetQ₂ NetR₂}
    {A : UC.ExecAdversary m In Out NetQ₁ NetR₁ AdvQ AdvR}
    {S : UC.ExecAdversary m In Out NetQ₂ NetR₂ AdvQ AdvR}
    {Within : ℕ → Resource → UCTest m In Out AdvQ AdvR → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hEm : Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) Within ε)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {bZ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ test.aux) test)
    (hA : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hS : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((S κ C).handle q).run s) (tS κ))
    (hfuel₁ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ test.aux) (tA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ test.aux) (tS κ) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁) (ucTypedPushGame φ S fuel₂)
      Within ε := by
  have h1 := ucTypedPushGame_indistinguishableWithin_ucGame π A fuel₁ hZ hA hfuel₁
  have h2 := (ucTypedPushGame_indistinguishableWithin_ucGame φ S fuel₂ hZ hS hfuel₂).symm
  simpa only [zero_add, add_zero] using (h1.trans hEm).trans h2

/-- Concrete black-box dummy-to-general pull-to-push compiler lifting `compSim S_D A` into
`ucTypedPushGame` over arbitrary `{Resource : Type*}` and `Within`. -/
theorem ucTypedPushGame_compSim_indistinguishableWithin {m : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {Resource : Type*}
    {π : UC.Protocol m In Out NetQ₁ NetR₁} {φ : UC.Protocol m In Out NetQ₂ NetR₂}
    {S_D : UC.Adversary m (UC.RoutedNetQ m In NetQ₁) (UC.RoutedNetR Out NetR₁)
      (UC.RoutedNetQ m In NetQ₂) (UC.RoutedNetR Out NetR₂)}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (A : UC.ExecAdversary m In Out NetQ₁ NetR₁ AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Within : ℕ → Resource → UCTest m In Out AdvQ AdvR → Prop}
    {bZ : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ) test)
    (hfuel₁ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ) (ucCompSimBound (qD κ) (qA κ)) ≤ fuel₂ κ test.aux) :
    (∀ κ C, ((UC.compSim S_D A) κ C).IsBounded (ucCompSimBound (qD κ) (qA κ))) ∧
      Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁)
        (ucTypedPushGame φ (UC.compSim S_D A) fuel₂)
        Within (fun κ _ => ε κ (ucAbsorbBound (bZ κ) (qA κ))) := by
  have hcomp := compSim_indistinguishableWithin hSD hReal A hA
  refine ⟨hcomp.1, ucTypedPushGame_indistinguishableWithin
    (hcomp.2.of_within (fun κ _ => bZ κ) hZ) (bZ := fun κ _ => bZ κ) hZ ?_ ?_ hfuel₁ hfuel₂⟩
  · intro κ C q s
    exact ((hA κ C).2 q s).of_le fun q' => by cases q' <;> simp
  · intro κ C q s
    exact ((hcomp.1 κ C).2 q s).of_le fun q' => by cases q' <;> simp

end PullToPushConcrete

section BurstSharpness

/-- Minimal environment port signature for the concrete sharpness systems. -/
abbrev burstEnvSig : PortSig where
  InPort := Unit
  inMsg _ := Unit
  OutPort := Unit
  outMsg _ := Unit

/-- Minimal node port signature: port `false` loops back to the node, `true` replies to `Z`. -/
abbrev burstNodeSig : PortSig where
  InPort := Unit
  inMsg _ := Unit
  OutPort := Bool
  outMsg _ := Unit

/-- Single-node wiring routing environment emissions to node `0` and node emissions back. -/
@[expose, reducible] def burstWiring :
    Wiring burstEnvSig (fun _ : Fin 1 => burstNodeSig) where
  fromEnv _ := .toNode 0 ()
  fromNode _ b := if b then .toEnv () else .toNode 0 ()

/-- Fast `1`-step witness system whose environment decides `true` on its very first step. -/
@[expose, reducible] def burstFastSystem :
    TypedSystem burstEnvSig (fun _ : Fin 1 => burstNodeSig) where
  env := EnvComponent.stateless fun _ => .decide true
  comp _ := PushComponent.stateless fun _ => .emit true ()
  wiring := burstWiring

/-- Slow `k`-step witness system: `Z` delegates to node `0`, which loops `k - 3` times before
returning to `Z` for `.decide true`. -/
@[expose, reducible] def burstSlowSystem (k : ℕ) :
    TypedSystem burstEnvSig (fun _ : Fin 1 => burstNodeSig) where
  env := EnvComponent.stateless fun
    | .start _ => .emit () ()
    | .deliver _ => .decide true
    | .resume => .decide true
  comp _ :=
    { State := ℕ
      init := pure 0
      handle := fun _ c =>
        if c + 3 < k then pure (.emit false (), c + 1) else pure (.emit true (), c) }
  wiring := burstWiring

private theorem runFrom_burstSlow_node {k : ℕ} :
    ∀ (r m : ℕ) (ts : SchedulerState burstEnvSig (fun _ : Fin 1 => burstNodeSig))
      (st : SystemState (burstSlowSystem k)) (c : ℕ),
      ts.output = none → ts.token = .node 0 ⟨(), ()⟩ → (0 : Fin 1) ∉ ts.halted →
      c + r + 3 = k → st.node 0 = c →
      ((runFrom (burstSlowSystem k) m ts st).eval.map (·.1.output)) =
        PMF.pure (if r + 2 ≤ m then some true else none) := by
  intro r
  induction r with
  | zero =>
    intro m ts st c ho ht hh hsum hc
    rcases m with _ | m
    · simp [ho]
    · have hnot : ¬ c + 3 < k := by omega
      have hstep : ((burstSlowSystem k).comp 0).handle ⟨(), ()⟩ (st.node 0) =
          pure (.emit true (), st.node 0) := by
        simp only [burstSlowSystem, hc, hnot, ↓reduceIte]
      rw [runFrom_succ_node_of_pure (burstSlowSystem k) m ho ht hh hstep]
      rcases m with _ | m
      · rw [runFrom_zero]
        simp [SchedulerState.stepNode_emit, ho]
      · have hstepE : (burstSlowSystem k).env.handle (.deliver ⟨(), ()⟩) () =
            pure (.decide true, ()) := rfl
        rw [runFrom_succ_env_of_pure (burstSlowSystem k) m
          (by simp [SchedulerState.stepNode_emit, ho]) (by rfl) hstepE,
          runFrom_of_output_isSome (burstSlowSystem k) m (by simp [SchedulerState.stepEnv_decide])]
        simp [SchedulerState.stepEnv_decide]
  | succ r ih =>
    intro m ts st c ho ht hh hsum hc
    rcases m with _ | m
    · simp [ho]
    · have hlt : c + 3 < k := by omega
      have hstep : ((burstSlowSystem k).comp 0).handle ⟨(), ()⟩ (st.node 0) =
          pure (.emit false (), c + 1) := by
        simp only [burstSlowSystem, hc, hlt, ↓reduceIte]
      rw [runFrom_succ_node_of_pure (burstSlowSystem k) m ho ht hh hstep,
        ih m _ _ (c + 1) (by simp [SchedulerState.stepNode_emit, ho]) (by rfl)
          (by simp [SchedulerState.stepNode_emit, hh]) (by omega)
          (by simp [SystemState.updateNode])]
      simp only [show (r + 2 ≤ m) ↔ (r + 1 + 2 ≤ m + 1) by omega]

private theorem runFrom_burstSlow_start {k m : ℕ} (hk : 3 ≤ k) (aux : List Bool)
    (ts : SchedulerState burstEnvSig (fun _ : Fin 1 => burstNodeSig))
    (ho : ts.output = none) (ht : ts.token = .env (.start aux)) (hh : (0 : Fin 1) ∉ ts.halted)
    (st : SystemState (burstSlowSystem k)) (hc : st.node 0 = 0) :
    ((runFrom (burstSlowSystem k) m ts st).eval.map (·.1.output)) =
      PMF.pure (if k ≤ m then some true else none) := by
  rcases m with _ | m
  · have hnot : ¬ k ≤ 0 := by omega
    simp [ho, hnot]
  · have hstepE : (burstSlowSystem k).env.handle (.start aux) st.env =
        pure (.emit () (), st.env) := rfl
    rw [runFrom_succ_env_of_pure (burstSlowSystem k) m ho ht hstepE]
    simpa only [show (k - 3 + 2 ≤ m) ↔ (k ≤ m + 1) by omega] using
      runFrom_burstSlow_node (k - 3) m _ _ 0 (by simp [SchedulerState.stepEnv_emit, ho]) rfl
        (by simp [SchedulerState.stepEnv_emit, hh]) (by omega) hc

/-- For `n ≥ 1`, `burstFastSystem` always outputs `some true`. -/
theorem eval_run_burstFast (aux : List Bool) {n : ℕ} (hn : 1 ≤ n) :
    (run burstFastSystem aux n).eval = PMF.pure (some true) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hinit : (initSystem burstFastSystem).eval = PMF.pure ⟨(), fun _ => ()⟩ :=
    eval_initSystem_of_pure burstFastSystem ⟨(), fun _ => ()⟩ rfl fun _ => rfl
  rw [eval_run, hinit, PMF.pure_bind]
  have hstep : burstFastSystem.env.handle (.start aux) () = pure (.decide true, ()) := rfl
  rw [runFrom_succ_env_of_pure burstFastSystem n' rfl rfl hstep,
    runFrom_of_output_isSome burstFastSystem n' (by simp [SchedulerState.stepEnv_decide])]
  simp [SchedulerState.stepEnv_decide]

private theorem eval_run_burstSlow {k m : ℕ} (hk : 3 ≤ k) (aux : List Bool) :
    (run (burstSlowSystem k) aux m).eval = PMF.pure (if k ≤ m then some true else none) := by
  have hinit : (initSystem (burstSlowSystem k)).eval = PMF.pure ⟨(), fun _ => 0⟩ :=
    eval_initSystem_of_pure (burstSlowSystem k) ⟨(), fun _ => 0⟩ rfl fun _ => rfl
  rw [eval_run, hinit, PMF.pure_bind]
  exact runFrom_burstSlow_start hk aux (SchedulerState.initial aux) rfl rfl
    (Finset.notMem_empty _) _ rfl

/-- For `m < k` (with `k ≥ 3`), `burstSlowSystem k` always times out (`none`). -/
theorem eval_run_burstSlow_lt {k m : ℕ} (hk : 3 ≤ k) (hm : m < k) (aux : List Bool) :
    (run (burstSlowSystem k) aux m).eval = PMF.pure none := by
  rw [eval_run_burstSlow (m := m) hk aux]
  simp [Nat.not_le.mpr hm]

/-- For `m ≥ k` (with `k ≥ 3`), `burstSlowSystem k` always decides `some true`. -/
theorem eval_run_burstSlow_ge {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) (aux : List Bool) :
    (run (burstSlowSystem k) aux m).eval = PMF.pure (some true) := by
  rw [eval_run_burstSlow (m := m) hk aux]
  simp [hm]

private def BurstFastSlowRel (k : ℕ)
    (x₁ : SysCfg burstFastSystem) (x₂ : SysCfg (burstSlowSystem k)) : Prop :=
  (x₁.1.output = none ∧ x₂.1.output = none ∧
    (∃ d, x₁.1.token = .env d) ∧
    (∃ aux, x₂.1.token = .env (.start aux)) ∧
    (0 : Fin 1) ∉ x₂.1.halted ∧ x₂.2.node 0 = 0) ∨
    (x₁.1.output = some true ∧ x₂.1.output = some true)

private theorem burstFastSlow_step_match {k : ℕ} (hk : 3 ≤ k) :
    ∀ {x₁ : SysCfg burstFastSystem} {x₂ : SysCfg (burstSlowSystem k)},
      BurstFastSlowRel k x₁ x₂ → x₁.1.output = none →
      BurstStepMatch k (BurstFastSlowRel k) x₁ x₂ := by
  rintro ⟨ts₁, st₁⟩ ⟨ts₂, st₂⟩
    (⟨ho1, ho2, ⟨d, ht1⟩, ⟨aux, ht2⟩, hh2, hc2⟩ | ⟨ho1, _⟩) hnone
  · have hst1 : step burstFastSystem ts₁ st₁ =
        pure (ts₁.stepEnv burstWiring (.decide true), st₁) := by
      rw [step_env burstFastSystem ho1 ht1 st₁]
      have hhd : burstFastSystem.env.handle d st₁.env = pure (.decide true, st₁.env) := rfl
      rw [hhd, pure_bind]
    let x₁' : SysCfg burstFastSystem := (ts₁.stepEnv burstWiring (.decide true), st₁)
    let x₂' : SysCfg (burstSlowSystem k) := ({ ts₂ with output := some true }, st₂)
    have hx2 (r' : ℕ) : ((runFrom (burstSlowSystem k) r' x₂'.1 x₂'.2).eval.map (·.1.output)) =
        PMF.pure (some true) := by
      rw [runFrom_of_output_isSome (burstSlowSystem k) _ (by simp [x₂'])]
      simp [x₂']
    have hts (r' : ℕ) (hge : k ≤ r') :
        ((runFrom (burstSlowSystem k) r' ts₂ st₂).eval.map (·.1.output)) =
          PMF.pure (some true) := by
      rw [runFrom_burstSlow_start hk aux ts₂ ho2 ht2 hh2 st₂ hc2]
      simp [hge]
    refine ⟨PMF.pure (x₁', x₂'), ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [PMF.mem_support_pure_iff] at hy
      subst hy
      exact Or.inr ⟨rfl, rfl⟩
    · simp [hst1, x₁']
    · intro m hm b
      rw [PMF.pure_map]
      dsimp only
      rw [PMF.pure_bind, hx2 (m - k), hts m hm]
    · intro m _ b
      by_cases hmk : m < k
      · rw [runFrom_burstSlow_start hk aux ts₂ ho2 ht2 hh2 st₂ hc2]
        simp [Nat.not_le.mpr hmk, PMF.pure_apply]
      · rw [PMF.pure_map]
        dsimp only
        rw [PMF.pure_bind, hts m (Nat.le_of_not_lt hmk), hx2 (m - 1)]
  · exact absurd (ho1.symm.trans hnone) (by decide)

/-- Explicit `BurstSim burstFastSystem (burstSlowSystem k) k` for every `k ≥ 3`. -/
def burstFastSlowSim {k : ℕ} (hk : 3 ≤ k) :
    BurstSim burstFastSystem (burstSlowSystem k) k where
  Rel := BurstFastSlowRel k
  output_eq := by
    rintro x₁ x₂ (⟨h1, h2, -⟩ | ⟨h1, h2⟩) <;> rw [h1, h2]
  step_match := burstFastSlow_step_match hk

/-- Coupled initializers for `burstFastSystem` and `burstSlowSystem k`. -/
theorem burstFastSlow_coupledInit {k : ℕ} (hk : 3 ≤ k) (aux : List Bool) :
    ∃ μ₀ : PMF (SystemState burstFastSystem × SystemState (burstSlowSystem k)),
      (∀ st ∈ μ₀.support,
        (burstFastSlowSim hk).Rel (SchedulerState.initial aux, st.1)
          (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem burstFastSystem).eval ∧
      μ₀.map Prod.snd = (initSystem (burstSlowSystem k)).eval := by
  let s₁ : SystemState burstFastSystem := ⟨(), fun _ => ()⟩
  let s₂ : SystemState (burstSlowSystem k) := ⟨(), fun _ => 0⟩
  refine ⟨PMF.pure (s₁, s₂), ?_, ?_, ?_⟩
  · intro st hst
    simp only [PMF.mem_support_pure_iff] at hst
    subst hst
    exact Or.inl ⟨rfl, rfl, ⟨.start aux, rfl⟩, ⟨aux, rfl⟩, Finset.notMem_empty _, rfl⟩
  · rw [PMF.pure_map]
    exact (eval_initSystem_of_pure burstFastSystem s₁ rfl fun _ => rfl).symm
  · rw [PMF.pure_map]
    exact (eval_initSystem_of_pure (burstSlowSystem k) s₂ rfl fun _ => rfl).symm

/-- **Burst-factor `k` sharpness**: at step budget `1` on `burstFastSystem` vs any sub-`k` step
budget `m < k` on `burstSlowSystem k` (`k ≥ 3`), the distinguishing advantage is `1`. -/
theorem advantage_burstFast_burstSlow_of_lt {k m : ℕ} (hk : 3 ≤ k) (hm : m < k)
    (aux : List Bool) :
    Game.advantage (typedPushGame burstFastSystem aux 1)
      (typedPushGame (burstSlowSystem k) aux m) = 1 := by
  have h1 : typedPushGame burstFastSystem aux 1 = PMF.pure true := by
    simp [typedPushGame, eval_exec, eval_run_burstFast aux (le_refl 1)]
  have h2 : typedPushGame (burstSlowSystem k) aux m = PMF.pure false := by
    simp [typedPushGame, eval_exec, eval_run_burstSlow_lt hk hm aux]
  rw [h1, h2, Game.advantage_pure_false, Game.succProbability]
  simp

end BurstSharpness

section TailSharpness

/-- Minimal probabilistic witness system where with probability `m / (d + 1)` the environment
delegates to node `0` (requiring `3` steps to decide `true`), and otherwise decides `false` on its
first step. -/
@[expose, reducible] def tailSharpSystem (m d : ℕ) :
    TypedSystem burstEnvSig (fun _ : Fin 1 => burstNodeSig) where
  env :=
    { State := Unit
      init := pure ()
      handle := fun
        | .start _, () => do
          let r ← ProbComp.unifFin d
          if r.val < m then return (.emit () (), ())
          else return (.decide false, ())
        | _, () => return (.decide true, ()) }
  comp _ := PushComponent.stateless fun _ => .emit true ()
  wiring := burstWiring

private theorem tailSharp_handle_start (m d : ℕ) (aux : List Bool) :
    (tailSharpSystem m d).env.handle (.start aux) () =
      (ProbComp.unifFin d >>= fun r : Fin (d + 1) =>
        if r.val < m then pure (EnvOutcome.emit () (), ()) else pure (.decide false, ())) :=
  rfl

private theorem eval_run_tailSharp_succ (m d n : ℕ) (aux : List Bool)
    (f : Bool → PMF (Option Bool))
    (htrue : ((runFrom (tailSharpSystem m d) n
        ((SchedulerState.initial aux).stepEnv burstWiring (.emit () ()))
        ⟨(), fun _ => ()⟩).eval.map (·.1.output)) = f true)
    (hfalse : ((runFrom (tailSharpSystem m d) n
        ((SchedulerState.initial aux).stepEnv burstWiring (.decide false))
        ⟨(), fun _ => ()⟩).eval.map (·.1.output)) = f false) :
    (run (tailSharpSystem m d) aux (n + 1)).eval =
      (ProbComp.unifFin d).eval.bind fun r => f (decide (r.val < m)) := by
  let st₀ : SystemState (tailSharpSystem m d) := ⟨(), fun _ => ()⟩
  have hinit : (initSystem (tailSharpSystem m d)).eval = PMF.pure st₀ :=
    eval_initSystem_of_pure (tailSharpSystem m d) st₀ rfl fun _ => rfl
  rw [eval_run, hinit, PMF.pure_bind, runFrom_succ_env (tailSharpSystem m d) n rfl rfl,
    tailSharp_handle_start, bind_assoc, ProbComp.eval_bind, PMF.map_bind]
  refine congrArg (ProbComp.unifFin d).eval.bind (funext fun r => ?_)
  by_cases hr : r.val < m
  · simp only [hr, ↓reduceIte, decide_true, pure_bind]
    exact htrue
  · simp only [hr, ↓reduceIte, decide_false, pure_bind]
    exact hfalse

private theorem eval_run_tailSharp_one (m d : ℕ) (aux : List Bool) :
    (run (tailSharpSystem m d) aux 1).eval =
      (ProbComp.unifFin d).eval.bind fun r =>
        PMF.pure (if r.val < m then none else some false) := by
  refine (eval_run_tailSharp_succ m d 0 aux
    (fun b => PMF.pure (if b then none else some false)) ?_ ?_).trans ?_
  · simp [runFrom_zero, SchedulerState.stepEnv_emit, SchedulerState.initial]
  · simp [runFrom_zero, SchedulerState.stepEnv_decide]
  · simp

private theorem eval_run_tailSharp_three (m d : ℕ) (aux : List Bool) :
    (run (tailSharpSystem m d) aux 3).eval =
      (ProbComp.unifFin d).eval.bind fun r =>
        PMF.pure (some (decide (r.val < m))) := by
  refine eval_run_tailSharp_succ m d 2 aux (fun b => PMF.pure (some b)) ?_ ?_
  · have hstepN : ((tailSharpSystem m d).comp 0).handle ⟨(), ()⟩ () =
        pure (.emit true (), ()) := rfl
    rw [runFrom_succ_node_of_pure (tailSharpSystem m d) 1
      (by simp [SchedulerState.stepEnv_emit, SchedulerState.initial]) rfl
      (by simp [SchedulerState.stepEnv_emit, SchedulerState.initial]) hstepN]
    have hstepE : (tailSharpSystem m d).env.handle (.deliver ⟨(), ()⟩) () =
        pure (.decide true, ()) := rfl
    rw [runFrom_succ_env_of_pure (tailSharpSystem m d) 0
      (by simp [SchedulerState.stepNode_emit, SchedulerState.stepEnv_emit,
        SchedulerState.initial]) rfl hstepE,
      runFrom_zero]
    simp [SchedulerState.stepEnv_decide]
  · rw [runFrom_of_output_isSome (tailSharpSystem m d) 2 (by simp [SchedulerState.stepEnv_decide])]
    simp [SchedulerState.stepEnv_decide]

private theorem card_fin_val_lt (m d : ℕ) (hm : m ≤ d + 1) :
    (Finset.univ.filter fun r : Fin (d + 1) => r.val < m).card = m := by
  have heq : (Finset.univ.filter fun r : Fin (d + 1) => r.val < m) =
      Finset.image (Fin.castLE hm) Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hr
      exact ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.isLt
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]

private theorem unifFin_lt_prob (m d : ℕ) (hm : m ≤ d + 1) :
    ((ProbComp.unifFin d).eval.bind fun r =>
      PMF.pure (decide (r.val < m))) true =
      (((m : ℝ≥0) / (d + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply,
    eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, card_fin_val_lt m d hm, Nat.cast_add, Nat.cast_one]
  rw [ENNReal.coe_div (by positivity : (d + 1 : ℝ≥0) ≠ 0), ENNReal.coe_natCast,
    ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one, div_eq_mul_inv]

/-- At `fuel = 1`, `tailSharpSystem m d` always returns `false` under `typedPushGame`. -/
theorem tailSharp_eq_pure_false_one (m d : ℕ) (aux : List Bool) :
    typedPushGame (tailSharpSystem m d) aux 1 = PMF.pure false := by
  rw [typedPushGame, eval_exec, eval_run_tailSharp_one, PMF.map_bind]
  drop_uniform with r
  by_cases hr : r.val < m <;> simp [hr]

/-- Exact timeout probability of `tailSharpSystem m d` at `fuel = 1` when `m ≤ d + 1`. -/
theorem succProbability_tailSharpTimeout_one (m d : ℕ) (hm : m ≤ d + 1) (aux : List Bool) :
    Game.succProbability (typedPushTimeoutGame (tailSharpSystem m d) aux 1) =
      (m : ℝ≥0) / (d + 1 : ℝ≥0) := by
  rw [Game.succProbability, eval_typedPushTimeoutGame_true, eval_run_tailSharp_one]
  have hnone : ((ProbComp.unifFin d).eval.bind fun r =>
        PMF.pure (if r.val < m then none else some false)) none =
      ((ProbComp.unifFin d).eval.bind fun r => PMF.pure (decide (r.val < m))) true := by
    simp only [PMF.bind_apply]
    refine tsum_congr fun r => congrArg _ ?_
    by_cases hr : r.val < m <;> simp [hr]
  rw [hnone, unifFin_lt_prob m d hm, ENNReal.toNNReal_coe]

/-- Exact `true`-probability of `tailSharpSystem m d` at `fuel = 3` when `m ≤ d + 1`. -/
theorem succProbability_tailSharp_three (m d : ℕ) (hm : m ≤ d + 1) (aux : List Bool) :
    Game.succProbability (typedPushGame (tailSharpSystem m d) aux 3) =
      (m : ℝ≥0) / (d + 1 : ℝ≥0) := by
  rw [Game.succProbability, typedPushGame, eval_exec, eval_run_tailSharp_three, PMF.map_bind]
  simp only [PMF.pure_map, Option.getD_some]
  rw [unifFin_lt_prob m d hm, ENNReal.toNNReal_coe]

/-- **Non-halting tail sharpness**: between `fuel = 1` and `fuel = 3`, `tailSharpSystem m d`
achieves the exact timeout bound `m / (d + 1)` with equality. -/
theorem advantage_tailSharp_eq (m d : ℕ) (hm : m ≤ d + 1) (aux : List Bool) :
    Game.advantage (typedPushGame (tailSharpSystem m d) aux 1)
      (typedPushGame (tailSharpSystem m d) aux 3) =
      Game.succProbability (typedPushTimeoutGame (tailSharpSystem m d) aux 1) := by
  rw [tailSharp_eq_pure_false_one, Game.advantage_pure_false_left,
    succProbability_tailSharp_three m d hm aux, succProbability_tailSharpTimeout_one m d hm aux]

private theorem tailSharp_step_match (m d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ {x₁ x₂ : SysCfg (tailSharpSystem m d)},
      x₁ = x₂ → x₁.1.output = none →
      BurstStepMatch k (Eq : SysCfg (tailSharpSystem m d) → _ → Prop) x₁ x₂ := by
  intro x₁ x₂ hrel _
  subst hrel
  exact BurstSim.step_of_eq hk Eq
    ((step (tailSharpSystem m d) x₁.1 x₁.2).eval.map fun x => (x, x))
    (fun y hy => by
      simp only [PMF.mem_support_map_iff] at hy
      rcases hy with ⟨z, _, rfl⟩
      rfl)
    (by rw [PMF.map_comp]; exact PMF.map_id _)
    (by rw [PMF.map_comp]; exact PMF.map_id _)

/-- Identity `BurstSim` self-coupling of `tailSharpSystem m d` at any burst factor `k ≥ 1`,
allowing `advantage_tailSharp_eq` to witness tightness of
`typedPush_burstSim_indistinguishableWithin` at `k = 3`. -/
def tailSharpSelfBurstSim (m d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    BurstSim (tailSharpSystem m d) (tailSharpSystem m d) k where
  Rel := Eq
  output_eq h := h ▸ rfl
  step_match := tailSharp_step_match m d hk

/-- Coupled initializers for self-coupled `tailSharpSystem m d`. -/
theorem tailSharp_coupledInit (m d : ℕ) {k : ℕ} (hk : 1 ≤ k) (aux : List Bool) :
    ∃ μ₀ : PMF (SystemState (tailSharpSystem m d) × SystemState (tailSharpSystem m d)),
      (∀ st ∈ μ₀.support,
        (tailSharpSelfBurstSim m d hk).Rel (SchedulerState.initial aux, st.1)
          (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem (tailSharpSystem m d)).eval ∧
      μ₀.map Prod.snd = (initSystem (tailSharpSystem m d)).eval := by
  refine ⟨(initSystem (tailSharpSystem m d)).eval.map fun s => (s, s), ?_, ?_, ?_⟩
  · intro st hst
    simp only [PMF.mem_support_map_iff] at hst
    rcases hst with ⟨s, _, rfl⟩
    rfl
  · rw [PMF.map_comp]; exact PMF.map_id _
  · rw [PMF.map_comp]; exact PMF.map_id _

end TailSharpness

end Cslib.Crypto.Protocols.UC.TypedPush
