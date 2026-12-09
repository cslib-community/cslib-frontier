/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridge
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Rational

/-!
# Concrete Fuel Budgets, Closeness, Composition, and Sharpness for `UC.TypedPush.PullBridge`

This module equips the statically typed pull-to-push bridge
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`) with concrete non-asymptotic
sampling-call budgets, arbitrary-fuel `CloseTo` truncation bounds, `{Resource : Type*}`-general
`Game.IndistinguishableWithin` transfers (both partial-fuel and external-query), single-session
`UC.compose` dummy-adversary transport, and exact parametric fuel-boundary and interior-fractional
sharpness separations (toward `#11047`; original library infrastructure, no cited theorem).

## Model and scope

* **Exact fuel threshold (`ucPullBridgeFuel`):** `ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) + 1`
  tracks the scheduler step budget of `eval_run_ucTypedPushSystem` for an environment making at
  most `bZ` external queries and an adversary making at most `tA` external queries per activation.
* **Reachable-run sampling budgets:** `ucEnvComp` and `ucAdvComp` store arbitrary continuations in
  their state types, so `TypedPush.isQueryBounded_run` cannot apply directly. Instead,
  `isBounded_ucProtoComp` preserves protocol sampling budgets with zero overhead,
  `isQueryBounded_ucEnvComp_handle` and `isQueryBounded_ucAdvComp_handle` bound one step and
  preserve continuation budgets, and `isQueryBounded_run_ucTypedPushSystem` bounds the total
  sampling calls of any `fuel`-step run.
* **Arbitrary-fuel closeness and external-query transfers:** `closeTo_exec_ucTypedPushSystem_ucExec`
  bounds the total variation distance between `exec (ucTypedPushSystem ...)` at ANY `fuel : ℕ`
  and `UC.exec` by the timeout mass `(run ... fuel).eval none`. Lifting through
  `pullBridgeGame` and `pullBridgeTimeoutGame` yields `{Resource : Type*}`-general
  `Game.IndistinguishableWithin` transfers under partial fuel, under external-query bounds (where
  private environment coins consume zero scheduler fuel), and across single-session `UC.compose`.
* **Parametric and fractional sharpness:** For every `bZ tA : ℕ` and every `C : Finset (Fin 1)`,
  `(bridgeEchoProto, bridgeNetLoopAdv tA, bridgeAdvLoopEnv bZ)` times out with probability `1`
  at every `fuel < ucPullBridgeFuel bZ tA` (giving advantage `1`), while `bridgeBranchCoinEnv bZ p`
  achieves exact interior advantage `= timeout = p` for every rational `0 ≤ p ≤ 1` at every
  `1 ≤ fuel < ucPullBridgeFuel bZ tA` and `0` advantage at `ucPullBridgeFuel bZ tA`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.ucPullBridgeFuel`: exact pull-to-push scheduler fuel
  schedule `2 * bZ * (tA + 1) + 1`.
* `Cslib.Crypto.Protocols.UC.TypedPush.pullBridgeGame`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pullBridgeTimeoutGame`: `Game` adapters for
  `ucTypedPushSystem` execution and timeout (`Option.isNone`) indexed by `UC.UCTest`.
* `Cslib.Crypto.Protocols.UC.TypedPush.bridgeEchoProto`,
  `Cslib.Crypto.Protocols.UC.TypedPush.bridgeNetLoopAdv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.bridgeAdvLoopEnv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.bridgeBranchCoinEnv`: parametric `(bZ, tA)` fuel-boundary
  and rational fractional timeout witness components.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.ucPullBridgeFuel_mono`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_advance`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isBounded_ucProtoComp`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_ucEnvComp_handle`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_ucAdvComp_handle`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_step_ucTypedPushSystem`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_ucTypedPushSystem`: concrete fuel
  monotonicity, `UC.advance` sampling bound, component-level and single-step preservation, and
  reachable-run sampling budget for `ucTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPushSystem_none_eq_zero`,
  `Cslib.Crypto.Protocols.UC.TypedPush.closeTo_exec_ucTypedPushSystem_ucExec`,
  `Cslib.Crypto.Protocols.UC.TypedPush.closeTo_exec_ucTypedPushSystem_of_ucExec`: zero timeout at
  sufficient fuel and arbitrary-fuel `CloseTo` bridges to `UC.exec`.
* `Cslib.Crypto.Protocols.UC.TypedPush.pullBridgeGame_indistinguishableWithin_ucGame_of_timeout`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pullBridgeGame_indistinguishableWithin_of_timeout`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pullBridgeGame_indistinguishableWithin_of_extQueries`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pullBridgeGame_compose_dummy_indistinguishableWithin`:
  `{Resource : Type*}`-general concrete `Game.IndistinguishableWithin` transfers across partial
  fuel, external-query bounds, and single-session `UC.compose`.
* `Cslib.Crypto.Protocols.UC.TypedPush.bridgeNetLoopAdv_isBounded`,
  `Cslib.Crypto.Protocols.UC.TypedPush.bridgeAdvLoopEnv_withinCalls`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_bridgeLoop_lt`,
  `Cslib.Crypto.Protocols.UC.TypedPush.advantage_pullBridge_loop_eq_one`,
  `Cslib.Crypto.Protocols.UC.TypedPush.bridgeBranchCoinEnv_extQueryBounded`,
  `Cslib.Crypto.Protocols.UC.TypedPush.succProbability_pullBridgeTimeout_branchCoin`,
  `Cslib.Crypto.Protocols.UC.TypedPush.advantage_pullBridge_branchCoin_eq`: parametric exact
  `= 1` off-by-one fuel sharpness for all `(bZ, tA)` and exact `= p` interior timeout tightness
  composing directly with `Game.IndistinguishableWithin.not_of_lt`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section Budgets

/-- Exact scheduler step fuel `2 * bZ * (tA + 1) + 1` required by `eval_run_ucTypedPushSystem`
when the environment makes at most `bZ` external queries and each adversary activation makes at
most `tA` external queries. -/
@[expose] def ucPullBridgeFuel (bZ tA : ℕ) : ℕ :=
  2 * bZ * (tA + 1) + 1

/-- `ucPullBridgeFuel` is monotone in both the environment and adversary external-query bounds. -/
theorem ucPullBridgeFuel_mono {bZ₁ bZ₂ tA₁ tA₂ : ℕ} (hb : bZ₁ ≤ bZ₂) (ht : tA₁ ≤ tA₂) :
    ucPullBridgeFuel bZ₁ tA₁ ≤ ucPullBridgeFuel bZ₂ tA₂ := by
  unfold ucPullBridgeFuel
  nlinarith

/-- Advancing a `t`-call-bounded `ProbOracleComp` consumes at most `t` internal sampling calls. -/
theorem isQueryBounded_advance {ι : Type} {spec : ι → Type} {α : Type}
    {prog : ProbOracleComp spec α} {t : ℕ} (h : OracleComp.IsQueryBounded prog t) :
    (UC.advance prog).IsQueryBounded t := by
  induction prog using OracleComp.induction generalizing t with
  | pure a => exact OracleComp.IsCostBounded.pure _ t
  | query_bind u cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    rcases u with k | q
    · rw [UC.advance_sample]
      exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (spec := unifSpec) k).bind fun a =>
        ih a (show OracleComp.IsQueryBounded (cont a) (t - 1) from hcont a)).mono (by omega)
    · rw [UC.advance_query]
      exact OracleComp.IsCostBounded.pure _ t

private theorem mem_support_advance_wait_bounded {ι : Type} {spec : ι → Type} {α : Type}
    {prog : ProbOracleComp spec α} {t : ℕ} (h : OracleComp.IsQueryBounded prog t)
    {q : ι} {cont : spec q → ProbOracleComp spec α}
    (hmem : UC.CompStep.wait q cont ∈ (UC.advance prog).eval.support) :
    ∀ r, OracleComp.IsQueryBounded (cont r) t := by
  induction prog using OracleComp.induction generalizing t with
  | pure a => simp [UC.advance_pure, ProbComp.eval_pure] at hmem
  | query_bind u k ih =>
    obtain ⟨_, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    rcases u with m | q'
    · rw [UC.advance_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨a, _, ha⟩
      exact fun r => (ih a (show OracleComp.IsQueryBounded (k a) (t - 1) from hk a) ha r).mono
        (Nat.sub_le t 1)
    · rw [UC.advance_query, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
      cases hmem
      exact fun r => (show OracleComp.IsQueryBounded (cont r) (t - 1) from hk r).mono
        (Nat.sub_le t 1)

private theorem isQueryBounded_bind_of_mem_support {α β : Type} {p : ProbComp α}
    {f : α → ProbComp β} {m n : ℕ} (hp : p.IsQueryBounded m)
    (hf : ∀ a ∈ p.eval.support, (f a).IsQueryBounded n) :
    (p >>= f).IsQueryBounded (m + n) := by
  induction p using OracleComp.induction generalizing m with
  | pure a =>
    exact (hf a (by simp [ProbComp.eval_pure])).mono (Nat.le_add_left n m)
  | query_bind k cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    have hmem_k : ∀ i : Fin (k + 1), i ∈ (ProbComp.unifFin k).eval.support := fun i => by
      simp [PMF.mem_support_iff, ProbComp.eval_unifFin,
        Cslib.Probability.PMF.uniformOfFintype_apply]
    have hf' : ∀ i : Fin (k + 1), ∀ a ∈ (ProbComp.eval (cont i)).support,
        (f a).IsQueryBounded n := by
      intro i a ha
      refine hf a ?_
      change a ∈ (ProbComp.unifFin k >>= cont).eval.support
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
      exact ⟨i, hmem_k i, ha⟩
    change (ProbComp.unifFin k >>= fun i => cont i >>= f).IsQueryBounded (m + n)
    exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) k).bind fun i =>
      ih i (show OracleComp.IsQueryBounded (cont i) (m - 1) from hcont i) (hf' i)).mono (by omega)

/-- Wrapping a `tP`-call-bounded protocol in `ucProtoComp` preserves the sampling budget `tP` with
zero overhead for every static corruption set `C`. -/
theorem isBounded_ucProtoComp {n : ℕ} {In Out NetQ NetR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {κ tP : ℕ} {C : Finset (Fin n)}
    (hπ : (π κ C).IsBounded tP) :
    (ucProtoComp π κ C).IsBounded tP := by
  refine ⟨hπ.1, fun input sP => ?_⟩
  rcases input with ⟨p, q⟩
  cases p
  · rcases q with ⟨i, x⟩
    simp only [ucProtoComp, bind_pure_comp]
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr (Machine.isQueryBounded_closeProgram ?_)
    by_cases hi : i ∈ C
    · rw [UC.corruptRouter_handle_inl_of_mem _ _ hi]
      exact OracleComp.IsCostBounded.pure _ tP
    · rw [UC.corruptRouter_handle_inl_of_notMem _ _ hi]
      exact hπ.2 (.inl (i, x)) sP
  · simp only [ucProtoComp, bind_pure_comp]
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr (Machine.isQueryBounded_closeProgram ?_)
    rcases q with ⟨i, x⟩ | q
    · by_cases hi : i ∈ C
      · rw [UC.corruptRouter_handle_inr_inl_of_mem _ _ hi]
        erw [StateT.run_map]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hπ.2 (.inl (i, x)) sP)
      · rw [UC.corruptRouter_handle_inr_inl_of_notMem _ _ hi]
        exact OracleComp.IsCostBounded.pure _ tP
    · rw [UC.corruptRouter_handle_inr_inr]
      erw [StateT.run_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hπ.2 (.inr q) sP)

/-- Single-activation sampling bound and continuation-budget preservation for `ucEnvComp Z κ`:
whenever a `.start` delivery supplies a `tZ`-bounded environment run and any saved continuation is
`tZ`-bounded, handling `d` makes at most `tZ` sampling calls and every reachable next continuation
remains `tZ`-bounded. -/
theorem isQueryBounded_ucEnvComp_handle {n : ℕ} {In Out AdvQ AdvR : Type}
    {Z : UC.Environment n In Out AdvQ AdvR} {κ tZ : ℕ}
    {d : EnvDelivery (ucEnvSig n In Out AdvQ AdvR)}
    {sE : Option (UCEnvCont n In Out AdvQ AdvR)}
    (hstart : ∀ z, d = .start z → OracleComp.IsQueryBounded (Z κ z) tZ)
    (hsE : ∀ q cont, sE = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) :
    ((ucEnvComp Z κ).handle d sE).IsQueryBounded tZ ∧
      ∀ y ∈ ((ucEnvComp Z κ).handle d sE).eval.support,
        ∀ q cont, y.2 = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ := by
  have h_adv {prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool}
      (hp : OracleComp.IsQueryBounded prog tZ) :
      (ucEnvAction <$> UC.advance prog).IsQueryBounded tZ ∧
        ∀ y ∈ (ucEnvAction <$> UC.advance prog).eval.support,
          ∀ q cont, y.2 = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ := by
    refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_advance hp),
      fun y hy q cont hcont => ?_⟩
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hy
    rcases hy with ⟨cs, hcs, rfl⟩
    cases cs with
    | done b => simp [ucEnvAction] at hcont
    | wait q' k =>
      rcases q' with p | q'
      · simp only [ucEnvAction, Option.some.injEq, Sigma.mk.injEq] at hcont
        rcases hcont with ⟨rfl, hk⟩
        cases eq_of_heq hk
        exact mem_support_advance_wait_bounded hp hcs
      · simp only [ucEnvAction, Option.some.injEq, Sigma.mk.injEq] at hcont
        rcases hcont with ⟨rfl, hk⟩
        cases eq_of_heq hk
        exact mem_support_advance_wait_bounded hp hcs
  have h_pure :
      (pure (EnvOutcome.decide false, sE) :
        ProbComp (EnvOutcome (ucEnvSig n In Out AdvQ AdvR) ×
          Option (UCEnvCont n In Out AdvQ AdvR))).IsQueryBounded tZ ∧
      ∀ y ∈ (pure (EnvOutcome.decide false, sE) :
        ProbComp (EnvOutcome (ucEnvSig n In Out AdvQ AdvR) ×
          Option (UCEnvCont n In Out AdvQ AdvR))).eval.support,
        ∀ q cont, y.2 = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ :=
    ⟨OracleComp.IsCostBounded.pure _ tZ, fun y hy q cont hcont => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
      subst hy
      exact hsE q cont hcont⟩
  cases d with
  | start z => exact h_adv (hstart z rfl)
  | resume => exact h_pure
  | deliver inp =>
    rcases inp with ⟨p, m⟩
    cases p with
    | partyReply =>
      cases sE with
      | none => exact h_pure
      | some c =>
        rcases c with ⟨q | q, cont⟩
        · exact h_adv (hsE _ _ rfl m)
        · exact h_pure
    | advReply =>
      cases sE with
      | none => exact h_pure
      | some c =>
        rcases c with ⟨q | q, cont⟩
        · exact h_pure
        · exact h_adv (hsE _ _ rfl m)

/-- Single-activation sampling bound and continuation-budget preservation for `ucAdvComp A κ C`:
when `(A κ C).IsBounded tA` and any suspended continuation is `tA`-bounded, handling `inp` makes
at most `tA` sampling calls and every reachable next continuation remains `tA`-bounded. -/
theorem isQueryBounded_ucAdvComp_handle {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR} {κ tA : ℕ} {C : Finset (Fin n)}
    (hA : (A κ C).IsBounded tA)
    (inp : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (hsA : ∀ cont, sA = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA) :
    ((ucAdvComp A κ C).handle inp sA).IsQueryBounded tA ∧
      ∀ y ∈ ((ucAdvComp A κ C).handle inp sA).eval.support,
        ∀ cont, y.2 = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA := by
  have h_adv {sub : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ)
      (UC.RoutedNetR Out NetR)) (AdvR × (A κ C).State)}
      (hsub : OracleComp.IsQueryBounded sub tA) :
      (ucAdvAction (AdvQ := AdvQ) <$> UC.advance sub).IsQueryBounded tA ∧
        ∀ y ∈ (ucAdvAction (AdvQ := AdvQ) <$> UC.advance sub).eval.support,
          ∀ cont, y.2 = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA := by
    refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_advance hsub),
      fun y hy cont hcont => ?_⟩
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hy
    rcases hy with ⟨cs, hcs, rfl⟩
    cases cs with
    | done res =>
      cases res
      simp [ucAdvAction] at hcont
    | wait rq k =>
      simp only [ucAdvAction, UCAdvState.waiting.injEq] at hcont
      subst hcont
      exact mem_support_advance_wait_bounded hsub hcs
  have h_pure :
      (pure (PushOutcome.yield, sA) :
        ProbComp (PushOutcome (ucAdvSig n In Out NetQ NetR AdvQ AdvR) ×
          UCAdvState n In Out NetQ NetR AdvR (A κ C).State)).IsQueryBounded tA ∧
      ∀ y ∈ (pure (PushOutcome.yield, sA) :
        ProbComp (PushOutcome (ucAdvSig n In Out NetQ NetR AdvQ AdvR) ×
          UCAdvState n In Out NetQ NetR AdvR (A κ C).State)).eval.support,
        ∀ cont, y.2 = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA :=
    ⟨OracleComp.IsCostBounded.pure _ tA, fun y hy cont hcont => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
      subst hy
      exact hsA cont hcont⟩
  rcases inp with ⟨p, m⟩
  cases p with
  | advQuery =>
    cases sA with
    | idle s => exact h_adv (hA.2 m s)
    | waiting k => exact h_pure
  | netReply =>
    cases sA with
    | idle s => exact h_pure
    | waiting k => exact h_adv (hsA k rfl m)

/-- Single-step sampling bound and reachable-state invariant preservation for
`ucTypedPushSystem π A C Z κ`: from any reachable `(ts, st)` whose saved continuations are bounded
by `tZ` and `tA`, one scheduler step makes at most `max tZ (max tA tP)` sampling calls and
preserves the reachability invariant on every supported successor. -/
theorem isQueryBounded_step_ucTypedPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR} {κ tP tA tZ : ℕ}
    {z : List Bool} (hπ : (π κ C).IsBounded tP) (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ)
    (x : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR) ×
      SystemState (ucTypedPushSystem π A C Z κ))
    (hx : (∀ z', x.1.token = .env (.start z') → z' = z) ∧
      (∀ q cont, x.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
      (∀ cont, x.2.node .adv = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA)) :
    (step (ucTypedPushSystem π A C Z κ) x.1 x.2).IsQueryBounded (max tZ (max tA tP)) ∧
      ∀ y ∈ (step (ucTypedPushSystem π A C Z κ) x.1 x.2).eval.support,
        (∀ z', y.1.token = .env (.start z') → z' = z) ∧
        (∀ q cont, y.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
        (∀ cont, y.2.node .adv = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA) := by
  rcases x with ⟨ts, st⟩
  rcases hx with ⟨hts, hE, hAdv⟩
  have hbind : ∀ {α β : Type} {p : ProbComp α} {f : α → β} {y : β},
      y ∈ (p >>= fun a => pure (f a)).eval.support → ∃ a ∈ p.eval.support, y = f a := by
    intro α β p f y hy
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hy
    rcases hy with ⟨a, ha, hpy⟩
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpy
    exact ⟨a, ha, hpy⟩
  cases ho : ts.output with
  | some b =>
    simp only [step, ho]
    exact ⟨OracleComp.IsCostBounded.pure _ _, fun y hy => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
      exact hy ▸ ⟨hts, hE, hAdv⟩⟩
  | none =>
    cases ht : ts.token with
    | env d =>
      have he := isQueryBounded_ucEnvComp_handle (Z := Z) (κ := κ) (tZ := tZ)
        (fun z' hd => (hts z' (ht.trans (congrArg ActiveToken.env hd))) ▸ hZ) hE
      simp only [step, ho, ht, ucTypedPushSystem, execSystem]
      refine ⟨(he.1.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega),
        fun y hy => ?_⟩
      rcases hbind hy with ⟨⟨o, e'⟩, hsup, rfl⟩
      refine ⟨fun z' hz => ?_, he.2 _ hsup, hAdv⟩
      cases o with
      | decide _ =>
        simp only [SchedulerState.stepEnv] at hz
        exact hts z' hz
      | emit p _ => cases p <;> simp [SchedulerState.stepEnv, pushWiring, ActiveToken.ofDest] at hz
    | node i inp =>
      by_cases hhal : i ∈ ts.halted
      · simp only [step, ho, ht, hhal, ↓reduceIte]
        exact ⟨OracleComp.IsCostBounded.pure _ _, fun y hy => by
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
          exact hy ▸ ⟨fun _ hz => by simp at hz, hE, hAdv⟩⟩
      · have hns : ∀ (j : PushRole) (o : PushOutcome (ucNodeSig n In Out NetQ NetR AdvQ AdvR j))
            (z' : List Bool), (ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) j o).token ≠
              .env (.start z') := fun j o z' => by
          cases o with
          | yield | halt => simp [SchedulerState.stepNode]
          | emit p _ => cases j <;> cases p <;> simp [SchedulerState.stepNode, ucWiring,
              pushWiring, ActiveToken.ofDest]
        cases i with
        | proto =>
          have hP := (isBounded_ucProtoComp hπ).2 inp (st.node .proto)
          simp only [step, ho, ht, hhal, ↓reduceIte, ucTypedPushSystem, execSystem]
          refine ⟨(hP.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega),
            fun y hy => ?_⟩
          rcases hbind hy with ⟨⟨o, sP'⟩, _, rfl⟩
          exact ⟨fun z' hz => absurd hz (hns .proto o z'), hE, fun cont hc => hAdv cont hc⟩
        | adv =>
          have ha := isQueryBounded_ucAdvComp_handle hA inp (st.node .adv) hAdv
          simp only [step, ho, ht, hhal, ↓reduceIte, ucTypedPushSystem, execSystem]
          refine ⟨(ha.1.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega),
            fun y hy => ?_⟩
          rcases hbind hy with ⟨⟨o, sA'⟩, hsup, rfl⟩
          exact ⟨fun z' hz => absurd hz (hns .adv o z'), hE, fun cont hc => ha.2 _ hsup cont hc⟩

/-- **Reachable-run sampling budget for `ucTypedPushSystem`:** when `π κ C`, `A κ C`, and `Z κ z`
are call-bounded by `tP`, `tA`, and `tZ`, every `fuel`-step run of `ucTypedPushSystem π A C Z κ`
makes at most `tA + tP + fuel * max tZ (max tA tP)` sampling calls, for every `fuel : ℕ`
(including partial fuel below `ucPullBridgeFuel`). -/
theorem isQueryBounded_run_ucTypedPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR} {κ tP tA tZ : ℕ}
    {z : List Bool} (hπ : (π κ C).IsBounded tP) (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).IsQueryBounded
      (tA + tP + fuel * max tZ (max tA tP)) := by
  let S := ucTypedPushSystem π A C Z κ
  have hinit : (initSystem S).IsQueryBounded (tA + tP) := by
    unfold initSystem
    dsimp only
    have h0 : S.env.init.IsQueryBounded 0 := OracleComp.IsCostBounded.pure _ 0
    refine (h0.bind fun _ => ?_).mono (Nat.zero_add _).le
    have hpi : (OracleComp.pi fun k : Fin (FinEnum.card PushRole) =>
        (S.comp ((FinEnum.equiv (α := PushRole)).symm k)).init).IsQueryBounded (tA + tP) := by
      dsimp only [FinEnum.card, FinEnum.equiv]
      rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
      have ha : ((S.comp (pushRoleEquivFin2.symm 0)).init).IsQueryBounded tA :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr hA.1
      have hp : ((S.comp (pushRoleEquivFin2.symm (Fin.succ 0))).init).IsQueryBounded tP := hπ.1
      simpa only [Nat.add_zero] using ha.bind fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (hp.bind fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.pure _ 0))
    simpa only [Nat.add_zero] using hpi.bind fun _ => OracleComp.IsCostBounded.pure _ 0
  have hinit_reach : ∀ st₀ ∈ (initSystem S).eval.support,
      (∀ q cont, st₀.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
      (∀ cont, st₀.node .adv = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA) := by
    intro st₀ hst₀
    rw [eval_initSystem] at hst₀
    dsimp only [S, ucTypedPushSystem, execSystem, ucEnvComp, FinEnum.card, FinEnum.equiv] at hst₀
    rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero] at hst₀
    dsimp only [pushRoleEquivFin2, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Fin.succ] at hst₀
    simp only [ucAdvComp, ucProtoComp, pmf_norm] at hst₀
    erw [PMF.mem_support_bind_iff] at hst₀
    rcases hst₀ with ⟨sA, _, hst₀⟩
    erw [PMF.mem_support_bind_iff] at hst₀
    rcases hst₀ with ⟨sP, _, hst₀⟩
    erw [PMF.mem_support_pure_iff] at hst₀
    subst hst₀
    refine ⟨fun _ _ h => ?_, fun _ h => ?_⟩
    · cases h
    · dsimp only [Fin.cons] at h
      cases h
  have hiter : ∀ (f : ℕ) (x : SchedulerState _ _ × SystemState S),
      (∀ z', x.1.token = .env (.start z') → z' = z) ∧
      (∀ q cont, x.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
      (∀ cont, x.2.node .adv = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA) →
      (runFrom S f x.1 x.2).IsQueryBounded (f * max tZ (max tA tP)) := by
    intro f
    induction f with
    | zero =>
      intro _ _
      simp only [runFrom, OracleComp.iterate_zero, Nat.zero_mul]
      exact OracleComp.IsCostBounded.pure _ 0
    | succ f ih =>
      intro x hx
      rw [runFrom_succ]
      have hst := isQueryBounded_step_ucTypedPushSystem hπ hA hZ x hx
      exact (isQueryBounded_bind_of_mem_support hst.1 fun y hy =>
        ih y (hst.2 y hy)).mono (by rw [Nat.succ_mul, Nat.add_comm])
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  exact isQueryBounded_bind_of_mem_support hinit fun st₀ hst₀ =>
    hiter fuel (SchedulerState.initial z, st₀)
      ⟨fun _ h => by
        cases h
        rfl, hinit_reach st₀ hst₀⟩

end Budgets

section ClosenessAndGames

/-- Concrete `Game` adapter for `ucTypedPushSystem π A` indexed by `UC.UCTest`, allowing the
scheduler fuel schedule to depend on both `κ` and the distinguisher bundle `test`. -/
@[expose] noncomputable def pullBridgeGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → UC.UCTest n In Out AdvQ AdvR → ℕ)
    (test : UC.UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (exec (ucTypedPushSystem π A test.corrupted test.env κ) test.aux (fuel κ test)).eval

/-- Concrete timeout-indicator game for `ucTypedPushSystem π A`: outputs `true` exactly when the
`fuel κ test`-step typed-push run has not yet decided (`none`). -/
@[expose] noncomputable def pullBridgeTimeoutGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → UC.UCTest n In Out AdvQ AdvR → ℕ)
    (test : UC.UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  ((fun r : Option Bool => r.isNone) <$>
    run (ucTypedPushSystem π A test.corrupted test.env κ) test.aux (fuel κ test)).eval

private theorem eval_exec_true_eq_run_some_true {Node : Type} [DecidableEq Node] [FinEnum Node]
    {envSig : PortSig} {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) :
    (exec S aux fuel).eval true = (run S aux fuel).eval (some true) := by
  rw [eval_exec, PMF.map_apply, tsum_eq_single (some true)]
  · simp
  · intro r hr
    cases r with
    | none => simp
    | some b => cases b <;> simp_all

private theorem eval_timeout_true_eq_run_none {Node : Type} [DecidableEq Node] [FinEnum Node]
    {envSig : PortSig} {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) :
    (((fun r : Option Bool => r.isNone) <$> run S aux fuel).eval) true =
      (run S aux fuel).eval none := by
  rw [ProbComp.eval_map, PMF.map_apply, tsum_eq_single none]
  · simp
  · intro r hr
    cases r with
    | none => exact absurd rfl hr
    | some _ => simp

/-- Once `fuel` meets `ucPullBridgeFuel bZ tA`, the timeout probability of `ucTypedPushSystem`
is exactly zero. -/
theorem eval_run_ucTypedPushSystem_none_eq_zero {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval none = 0 := by
  rw [eval_run_ucTypedPushSystem π A C Z κ z hZ hA hfuel, PMF.map_apply]
  simp

/-- **Arbitrary-fuel statistical distance bound across the pull-to-push bridge:** for ANY
`fuel : ℕ` (below or above `ucPullBridgeFuel bZ tA`), the Boolean execution distribution of
`ucTypedPushSystem` is `CloseTo` `UC.exec` within its timeout mass `(run ... fuel).eval none`. -/
theorem closeTo_exec_ucTypedPushSystem_ucExec {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA : ℕ} (fuel : ℕ)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA) :
    CloseTo
      (exec (ucTypedPushSystem π A C Z κ) z fuel).eval
      (UC.exec π A C Z κ z).eval
      ((run (ucTypedPushSystem π A C Z κ) z fuel).eval none) := by
  let S := ucTypedPushSystem π A C Z κ
  let fMax := max fuel (ucPullBridgeFuel bZ tA)
  have hmax : (exec S z fMax).eval = (UC.exec π A C Z κ z).eval :=
    eval_exec_ucTypedPushSystem π A C Z κ z hZ hA (le_max_right _ _)
  have h1 : (exec S z fuel).eval true ≤
      (UC.exec π A C Z κ z).eval true + (run S z fuel).eval none := by
    rw [← hmax, eval_exec_true_eq_run_some_true, eval_exec_true_eq_run_some_true]
    exact (eval_run_some_mono S z (le_max_left _ _) true).trans le_self_add
  have h2 : (UC.exec π A C Z κ z).eval true ≤
      (exec S z fuel).eval true + (run S z fuel).eval none := by
    rw [← hmax, eval_exec_true_eq_run_some_true, eval_exec_true_eq_run_some_true]
    exact eval_run_some_le_add_none S z (le_max_left _ _) true
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top _ none) h1 h2
  rw [Game.closeTo_iff_coe_advantage_le, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal hadv).trans
    (ENNReal.ofReal_toReal (PMF.apply_ne_top _ none)).le

/-- **Two-sided arbitrary-fuel `CloseTo` transfer:** if `UC.exec π A` and `UC.exec φ S` are
`ε`-close, then their typed-push embeddings at arbitrary fuels `fuel₁`, `fuel₂` are close within
`timeout₁ + ε + timeout₂`. -/
theorem closeTo_exec_ucTypedPushSystem_of_ucExec {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    {A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR}
    {S : UC.ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR}
    {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR}
    {κ bZ tA tS : ℕ} {z : List Bool} {ε : ℝ≥0∞}
    (hclose : CloseTo (UC.exec π A C Z κ z).eval (UC.exec φ S C Z κ z).eval ε)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ C).handle q).run s) tS)
    (fuel₁ fuel₂ : ℕ) :
    CloseTo
      (exec (ucTypedPushSystem π A C Z κ) z fuel₁).eval
      (exec (ucTypedPushSystem φ S C Z κ) z fuel₂).eval
      ((run (ucTypedPushSystem π A C Z κ) z fuel₁).eval none + ε +
        (run (ucTypedPushSystem φ S C Z κ) z fuel₂).eval none) :=
  ((closeTo_exec_ucTypedPushSystem_ucExec π A C Z κ z fuel₁ hZ hA).trans hclose).trans
    (closeTo_exec_ucTypedPushSystem_ucExec φ S C Z κ z fuel₂ hZ hS).symm

/-- **Partial-fuel `{Resource : Type*}`-general pull-to-push transfer:** for arbitrary fuel
schedules `fuel`, `pullBridgeGame π A fuel` is indistinguishable from `UC.ucGame π A` within any
`Game.SuccWithin` bound `tail` on `pullBridgeTimeoutGame π A fuel`, assuming only external-query
bounds on `test.env` and `A`. -/
theorem pullBridgeGame_indistinguishableWithin_ucGame_of_timeout {n : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → UC.UCTest n In Out AdvQ AdvR → ℕ)
    {Within : ℕ → Resource → UC.UCTest n In Out AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {tA : ℕ → ℕ} {tail : ℕ → Resource → ℝ≥0}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hA : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hTail : Game.SuccWithin (pullBridgeTimeoutGame π A fuel) Within tail) :
    Game.IndistinguishableWithin (pullBridgeGame π A fuel) (UC.ucGame π A) Within tail := by
  intro κ r test hw
  have hcl := closeTo_exec_ucTypedPushSystem_ucExec π A test.corrupted test.env κ test.aux
    (fuel κ test) (hZ κ r test hw) (hA κ test.corrupted)
  have ht : (run (ucTypedPushSystem π A test.corrupted test.env κ) test.aux (fuel κ test)).eval
      none ≤ (tail κ r : ℝ≥0∞) := by
    have hsucc := hTail κ r test hw
    rw [Game.succProbability, pullBridgeTimeoutGame, eval_timeout_true_eq_run_none] at hsucc
    rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top _ none)]
    exact ENNReal.coe_le_coe.mpr hsucc
  exact Game.closeTo_iff_advantage_le.mp (hcl.mono ht)

/-- **Two-sided partial-fuel `{Resource : Type*}`-general transfer:** combines a pull-model
`Game.IndistinguishableWithin` bound `ε` with timeout bounds `tail₁` and `tail₂` on arbitrary
fuel schedules `fuel₁` and `fuel₂`. -/
theorem pullBridgeGame_indistinguishableWithin_of_timeout {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {Resource : Type*}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    {A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR}
    {S : UC.ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR}
    {Within : ℕ → Resource → UC.UCTest n In Out AdvQ AdvR → Prop}
    {ε tail₁ tail₂ : ℕ → Resource → ℝ≥0}
    (hEm : Game.IndistinguishableWithin (UC.ucGame π A) (UC.ucGame φ S) Within ε)
    {fuel₁ fuel₂ : ℕ → UC.UCTest n In Out AdvQ AdvR → ℕ}
    {bZ : ℕ → Resource → ℕ} {tA tS : ℕ → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hA : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hS : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((S κ C).handle q).run s) (tS κ))
    (hTail₁ : Game.SuccWithin (pullBridgeTimeoutGame π A fuel₁) Within tail₁)
    (hTail₂ : Game.SuccWithin (pullBridgeTimeoutGame φ S fuel₂) Within tail₂) :
    Game.IndistinguishableWithin (pullBridgeGame π A fuel₁) (pullBridgeGame φ S fuel₂)
      Within (fun κ r => tail₁ κ r + ε κ r + tail₂ κ r) :=
  ((pullBridgeGame_indistinguishableWithin_ucGame_of_timeout π A fuel₁ hZ hA hTail₁).trans
    hEm).trans
    (pullBridgeGame_indistinguishableWithin_ucGame_of_timeout φ S fuel₂ hZ hS hTail₂).symm

/-- **Exact external-query `{Resource : Type*}`-general transfer:** when `fuel₁` and `fuel₂` meet
`ucPullBridgeFuel (bZ κ r) (tA κ)` and `ucPullBridgeFuel (bZ κ r) (tS κ)` for external-query
bounds `bZ`, `tA`, `tS` (ignoring private environment coins), `pullBridgeGame` preserves `ε`
exactly with zero timeout loss. -/
theorem pullBridgeGame_indistinguishableWithin_of_extQueries {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {Resource : Type*}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    {A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR}
    {S : UC.ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR}
    {Within : ℕ → Resource → UC.UCTest n In Out AdvQ AdvR → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hEm : Game.IndistinguishableWithin (UC.ucGame π A) (UC.ucGame φ S) Within ε)
    {fuel₁ fuel₂ : ℕ → UC.UCTest n In Out AdvQ AdvR → ℕ}
    {bZ : ℕ → Resource → ℕ} {tA tS : ℕ → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hA : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hS : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((S κ C).handle q).run s) (tS κ))
    (hfuel₁ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuel₁ κ test)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tS κ) ≤ fuel₂ κ test) :
    Game.IndistinguishableWithin (pullBridgeGame π A fuel₁)
      (pullBridgeGame φ S fuel₂) Within ε := by
  have hT1 : Game.SuccWithin (pullBridgeTimeoutGame π A fuel₁) Within (fun _ _ => 0) :=
    fun κ r test hw => by
      rw [Game.succProbability, pullBridgeTimeoutGame, eval_timeout_true_eq_run_none,
        eval_run_ucTypedPushSystem_none_eq_zero π A test.corrupted test.env κ test.aux
          (hZ κ r test hw) (hA κ test.corrupted) (hfuel₁ κ r test hw)]
      simp
  have hT2 : Game.SuccWithin (pullBridgeTimeoutGame φ S fuel₂) Within (fun _ _ => 0) :=
    fun κ r test hw => by
      rw [Game.succProbability, pullBridgeTimeoutGame, eval_timeout_true_eq_run_none,
        eval_run_ucTypedPushSystem_none_eq_zero φ S test.corrupted test.env κ test.aux
          (hZ κ r test hw) (hS κ test.corrupted) (hfuel₂ κ r test hw)]
      simp
  simpa only [zero_add, add_zero] using
    pullBridgeGame_indistinguishableWithin_of_timeout hEm hZ hA hS hT1 hT2

/-- **Concrete single-session `UC.compose` transfer across the typed-push pull bridge:**
replacing subroutine `π` by `φ` inside a `qρ`-bounded hybrid protocol `ρ` lifts any concrete
dummy-adversary realization `S_D` (per-activation budget `qD`) to `pullBridgeGame` over arbitrary
`{Resource : Type*}` and `Within`, with exact real fuel `ucPullBridgeFuel (bZ κ r) 1`, ideal fuel
`ucPullBridgeFuel (bZ κ r) (qD κ + 1)`, and absorbed error `ε κ (ucAbsorbBound (bZ κ r) (qρ κ))`.
-/
theorem pullBridgeGame_compose_dummy_indistinguishableWithin {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type} {Resource : Type*}
    {ρ : UC.HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : UC.Protocol n SubIn SubOut NQ₁ NR₁} {φ : UC.Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : UC.Adversary n (UC.RoutedNetQ n SubIn NQ₁) (UC.RoutedNetR SubOut NR₁)
      (UC.RoutedNetQ n SubIn NQ₂) (UC.RoutedNetR SubOut NR₂)}
    {qρ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (UC.ucDummyGame π) (UC.ucGame φ S_D) UC.ucWithinCalls ε)
    {Within : ℕ → Resource → UC.UCTest n In Out
      (UC.RoutedNetQ n In (NetQ ⊕ UC.RoutedNetQ n SubIn NQ₁))
      (UC.RoutedNetR Out (NetR ⊕ UC.RoutedNetR SubOut NR₁)) → Prop}
    {bZ : ℕ → Resource → ℕ}
    {fuel₁ fuel₂ : ℕ → UC.UCTest n In Out
      (UC.RoutedNetQ n In (NetQ ⊕ UC.RoutedNetQ n SubIn NQ₁))
      (UC.RoutedNetR Out (NetR ⊕ UC.RoutedNetR SubOut NR₁)) → ℕ}
    (hZ : ∀ κ r test, Within κ r test → UC.ucWithinCalls κ (bZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ test)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (qD κ + 1) ≤ fuel₂ κ test) :
    Game.IndistinguishableWithin
      (pullBridgeGame (UC.compose ρ π) (UC.dummyAdversary n _ _) fuel₁)
      (pullBridgeGame (UC.compose ρ φ) (UC.hybridSim S_D) fuel₂)
      Within (fun κ r => ε κ (UC.ucAbsorbBound (bZ κ r) (qρ κ))) := by
  have hcomp := (UC.compose_dummy_indistinguishableWithin hρ hReal).of_within bZ hZ
  refine pullBridgeGame_indistinguishableWithin_of_extQueries hcomp
    (fun κ r test hw => (hZ κ r test hw).of_le fun q => by cases q <;> simp)
    (fun κ C q s => ((Machine.isBounded_id _).2 q s).of_le fun q' => by cases q' <;> simp)
    (fun κ C q s => ((UC.hybridSim_isBounded_at (hSD κ) C).2 q s).of_le fun q' => by
      cases q' <;> simp)
    hfuel₁ hfuel₂

end ClosenessAndGames

section Sharpness

private def repeatThen {ι : Type} {spec : ι → Type} {α : Type} (q : ι) (a : α) :
    ℕ → ProbOracleComp spec α
  | 0 => pure a
  | k + 1 => ProbOracleComp.query q >>= fun _ => repeatThen q a k

private theorem repeatThen_isQueryBounded {ι : Type} {spec : ι → Type} {α : Type} (q : ι) (a : α)
    (k : ℕ) : OracleComp.IsQueryBounded (repeatThen (spec := spec) q a k) k := by
  induction k with
  | zero => exact OracleComp.IsCostBounded.pure a 0
  | succ k ih =>
    change OracleComp.IsQueryBounded
      (OracleComp.query (spec := probOracleSpec spec) (.inr q) >>= fun _ =>
        repeatThen (spec := spec) q a k) (k + 1)
    exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec spec) (.inr q) :
      OracleComp.IsQueryBounded _ 1).bind fun _ => ih).mono (by omega)

/-- One-party stateless protocol returning `some true` on party queries and negating network
bits. -/
@[expose] def bridgeEchoProto : UC.Protocol 1 Unit Bool Bool Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl (_, ()) => pure (some true)
        | .inr b => pure (!b) }

/-- Adversary making `tA` sequential `.inr false` network queries per activation and replying
`true`. -/
def bridgeNetLoopAdv (tA : ℕ) : UC.ExecAdversary 1 Unit Bool Bool Bool Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun () () =>
        repeatThen (spec := UC.netSpec (UC.RoutedNetQ 1 Unit Bool) (UC.RoutedNetR Bool Bool))
          (.inr false) (true, ()) tA }

/-- `bridgeNetLoopAdv tA` makes at most `tA` calls per activation and `0` at initialization. -/
theorem bridgeNetLoopAdv_isBounded (tA κ : ℕ) (C : Finset (Fin 1)) :
    (bridgeNetLoopAdv tA κ C).IsBounded tA :=
  ⟨OracleComp.IsCostBounded.pure () tA, fun () () =>
    repeatThen_isQueryBounded (spec := UC.netSpec (UC.RoutedNetQ 1 Unit Bool)
      (UC.RoutedNetR Bool Bool)) (.inr false) (true, ()) tA⟩

/-- Environment making `bZ` sequential `.inr ()` adversary queries and outputting `true`. -/
def bridgeAdvLoopEnv (bZ : ℕ) : UC.Environment 1 Unit Bool Unit Bool :=
  fun _ _ => repeatThen (spec := UC.execSpec 1 Unit Bool Unit Bool) (.inr ()) true bZ

/-- `bridgeAdvLoopEnv bZ` satisfies `UC.ucWithinCalls κ bZ` for every `C`, `z`, and `κ`. -/
theorem bridgeAdvLoopEnv_withinCalls (bZ : ℕ) (C : Finset (Fin 1)) (z : List Bool) (κ : ℕ) :
    UC.ucWithinCalls κ bZ ⟨C, bridgeAdvLoopEnv bZ, z⟩ :=
  repeatThen_isQueryBounded (spec := UC.execSpec 1 Unit Bool Unit Bool) (.inr ()) true bZ

/-- Probabilistic branching environment sampling `b ← ProbComp.bernoulliRat p`: on `true` it runs
`bridgeAdvLoopEnv bZ` (requiring `ucPullBridgeFuel bZ tA` scheduler steps), and on `false` it
decides `false` in `1` step. -/
def bridgeBranchCoinEnv (bZ : ℕ) (p : ℚ) : UC.Environment 1 Unit Bool Unit Bool :=
  fun κ z =>
    ProbOracleComp.sample (ProbComp.bernoulliRat p) >>= fun b =>
      if b then bridgeAdvLoopEnv bZ κ z else pure false

/-- `bridgeBranchCoinEnv bZ p` makes at most `bZ` external queries regardless of the private
rational coin flip `ProbComp.bernoulliRat p`. -/
theorem bridgeBranchCoinEnv_extQueryBounded (bZ : ℕ) (p : ℚ) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (bridgeBranchCoinEnv bZ p κ z) bZ := by
  have h1 := ProbOracleComp.IsQueryBounded.sample
    (spec := UC.execSpec 1 Unit Bool Unit Bool) (ProbComp.bernoulliRat p)
  refine (h1.bind fun b => ?_).mono (Nat.zero_add bZ).le
  cases b
  · exact OracleComp.IsCostBounded.pure false bZ
  · exact (repeatThen_isQueryBounded (spec := UC.execSpec 1 Unit Bool Unit Bool)
      (.inr ()) true bZ).of_le fun q => by cases q <;> simp

private abbrev BridgeSys (tA : ℕ) (C : Finset (Fin 1))
    (Z : UC.Environment 1 Unit Bool Unit Bool) (κ : ℕ) :=
  ucTypedPushSystem bridgeEchoProto (bridgeNetLoopAdv tA) C Z κ

private def bridgeState {tA : ℕ} {C : Finset (Fin 1)}
    {Z : UC.Environment 1 Unit Bool Unit Bool} {κ : ℕ}
    (sE : Option (UCEnvCont 1 Unit Bool Unit Bool))
    (sA : UCAdvState 1 Unit Bool Bool Bool Bool Unit) : SystemState (BridgeSys tA C Z κ) where
  env := sE
  node
    | .adv => sA
    | .proto => ()

private theorem bridgeState_updateAdv {tA : ℕ} {C : Finset (Fin 1)}
    {Z : UC.Environment 1 Unit Bool Unit Bool} {κ : ℕ}
    (sE : Option (UCEnvCont 1 Unit Bool Unit Bool))
    (sA sA' : UCAdvState 1 Unit Bool Bool Bool Bool Unit) :
    (bridgeState (tA := tA) (C := C) (Z := Z) (κ := κ) sE sA).updateNode .adv sA' =
      bridgeState sE sA' := by
  refine congrArg (SystemState.mk (S := BridgeSys tA C Z κ) sE) (funext fun j => ?_)
  cases j <;> rfl

private theorem bridgeState_updateProto {tA : ℕ} {C : Finset (Fin 1)}
    {Z : UC.Environment 1 Unit Bool Unit Bool} {κ : ℕ}
    (sE : Option (UCEnvCont 1 Unit Bool Unit Bool))
    (sA : UCAdvState 1 Unit Bool Bool Bool Bool Unit) :
    (bridgeState (tA := tA) (C := C) (Z := Z) (κ := κ) sE sA).updateNode .proto () =
      bridgeState sE sA := by
  refine congrArg (SystemState.mk (S := BridgeSys tA C Z κ) sE) (funext fun j => ?_)
  cases j <;> rfl

private theorem bridgeEchoProto_handle_net {tA : ℕ} {C : Finset (Fin 1)}
    {Z : UC.Environment 1 Unit Bool Unit Bool} {κ : ℕ} :
    ((BridgeSys tA C Z κ).comp .proto).handle ⟨.netQuery, .inr false⟩ () =
      pure (.emit .netReply (.inr true), ()) := by
  change (Machine.closeProgram
    (((UC.corruptRouter C (bridgeEchoProto κ C)).handle (.inr (.inr false))).run ()) >>=
      fun y => pure (PushOutcome.emit (sig := ucProtoSig 1 Unit Bool Bool Bool)
        PushProtoOut.netReply y.1, y.2)) = _
  rw [UC.corruptRouter_handle_inr_inr]
  rfl

private theorem runFrom_bridgeNet_lt {tA : ℕ} {C : Finset (Fin 1)}
    {Z : UC.Environment 1 Unit Bool Unit Bool} {κ : ℕ}
    (k : ℕ) (sE : Option (UCEnvCont 1 Unit Bool Unit Bool))
    (ts : SchedulerState (ucEnvSig 1 Unit Bool Unit Bool)
      (ucNodeSig 1 Unit Bool Bool Bool Unit Bool))
    (inp : PortInput (ucAdvSig 1 Unit Bool Bool Bool Unit Bool))
    (sA : UCAdvState 1 Unit Bool Bool Bool Bool Unit)
    (ht : ts.token = .node .adv inp)
    (hhandle : ((BridgeSys tA C Z κ).comp .adv).handle inp sA =
      pure (ucAdvAction (match k with
        | 0 => .done (true, ())
        | k' + 1 => .wait (.inr false)
            (fun _ => repeatThen (.inr false) (true, ()) k'))))
    (ho : ts.output = none) (hh : ts.halted = ∅)
    {f : ℕ} (hf : f < 2 * k + 1) :
    ((fun x => x.1.output) <$> runFrom (BridgeSys tA C Z κ) f ts (bridgeState sE sA)) =
      pure none := by
  induction k generalizing f ts inp sA with
  | zero =>
    have hf0 : f = 0 := by omega
    subst hf0
    simp [runFrom, OracleComp.iterate_zero, ho]
  | succ k ih =>
    cases f with
    | zero => simp [runFrom, OracleComp.iterate_zero, ho]
    | succ f₁ =>
      rw [runFrom_succ_node_of_pure (BridgeSys tA C Z κ) f₁ ho ht (by simp [hh]) hhandle,
        bridgeState_updateAdv]
      cases f₁ with
      | zero => simp [runFrom, OracleComp.iterate_zero, SchedulerState.stepNode, ho]
      | succ f₂ =>
        rw [runFrom_succ_node_of_pure (BridgeSys tA C Z κ) f₂
          (by simp [SchedulerState.stepNode, ho])
          (by simp [BridgeSys, ucTypedPushSystem, execSystem, SchedulerState.stepNode,
            pushWiring, ActiveToken.ofDest])
          (by simp [SchedulerState.stepNode, hh]) bridgeEchoProto_handle_net,
          bridgeState_updateProto]
        exact ih _ ⟨.netReply, .inr true⟩ (.waiting fun _ => repeatThen (.inr false) (true, ()) k)
          (by simp [BridgeSys, ucTypedPushSystem, execSystem, SchedulerState.stepNode,
            pushWiring, ActiveToken.ofDest])
          (by cases k <;> rfl) (by simp [SchedulerState.stepNode, ho])
          (by simp [SchedulerState.stepNode, hh]) (by omega)

private theorem runFrom_bridgeNet_add {tA : ℕ} {C : Finset (Fin 1)}
    {Z : UC.Environment 1 Unit Bool Unit Bool} {κ : ℕ}
    (k f : ℕ) (sE : Option (UCEnvCont 1 Unit Bool Unit Bool))
    (ts : SchedulerState (ucEnvSig 1 Unit Bool Unit Bool)
      (ucNodeSig 1 Unit Bool Bool Bool Unit Bool))
    (inp : PortInput (ucAdvSig 1 Unit Bool Bool Bool Unit Bool))
    (sA : UCAdvState 1 Unit Bool Bool Bool Bool Unit)
    (ht : ts.token = .node .adv inp)
    (hhandle : ((BridgeSys tA C Z κ).comp .adv).handle inp sA =
      pure (ucAdvAction (match k with
        | 0 => .done (true, ())
        | k' + 1 => .wait (.inr false)
            (fun _ => repeatThen (.inr false) (true, ()) k'))))
    (ho : ts.output = none) (hh : ts.halted = ∅) :
    ∃ ts' : SchedulerState (ucEnvSig 1 Unit Bool Unit Bool)
        (ucNodeSig 1 Unit Bool Bool Bool Unit Bool),
      ts'.token = .env (.deliver ⟨.advReply, true⟩) ∧ ts'.output = none ∧ ts'.halted = ∅ ∧
      runFrom (BridgeSys tA C Z κ) (2 * k + 1 + f) ts (bridgeState sE sA) =
        runFrom (BridgeSys tA C Z κ) f ts' (bridgeState sE (.idle ())) := by
  induction k generalizing ts inp sA with
  | zero =>
    refine ⟨ts.stepNode (ucWiring 1 Unit Bool Bool Bool Unit Bool) .adv (.emit .advReply true),
      by simp [SchedulerState.stepNode, ucWiring, pushWiring, ActiveToken.ofDest],
      by simp [SchedulerState.stepNode, ho], by simp [SchedulerState.stepNode, hh], ?_⟩
    rw [show 2 * 0 + 1 + f = f + 1 by omega,
      runFrom_succ_node_of_pure (BridgeSys tA C Z κ) f ho ht (by simp [hh]) hhandle,
      bridgeState_updateAdv]
    rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 + f = (2 * k + 1 + f) + 1 + 1 by omega,
      runFrom_succ_node_of_pure (BridgeSys tA C Z κ) ((2 * k + 1 + f) + 1) ho ht (by simp [hh])
        hhandle, bridgeState_updateAdv,
      runFrom_succ_node_of_pure (BridgeSys tA C Z κ) (2 * k + 1 + f)
        (by simp [SchedulerState.stepNode, ho])
        (by simp [BridgeSys, ucTypedPushSystem, execSystem, SchedulerState.stepNode,
          pushWiring, ActiveToken.ofDest])
        (by simp [SchedulerState.stepNode, hh]) bridgeEchoProto_handle_net,
      bridgeState_updateProto]
    exact ih _ ⟨.netReply, .inr true⟩ (.waiting fun _ => repeatThen (.inr false) (true, ()) k)
      (by simp [BridgeSys, ucTypedPushSystem, execSystem, SchedulerState.stepNode,
        pushWiring, ActiveToken.ofDest])
      (by cases k <;> rfl) (by simp [SchedulerState.stepNode, ho])
      (by simp [SchedulerState.stepNode, hh])

private theorem runFrom_bridgeEnv_after_advQuery {tA : ℕ} {C : Finset (Fin 1)}
    {Z : UC.Environment 1 Unit Bool Unit Bool} {κ : ℕ}
    (bZ : ℕ) (ts : SchedulerState (ucEnvSig 1 Unit Bool Unit Bool)
      (ucNodeSig 1 Unit Bool Bool Bool Unit Bool))
    (ht : ts.token = .node .adv ⟨.advQuery, ()⟩) (ho : ts.output = none) (hh : ts.halted = ∅)
    {f : ℕ} (hf : f < 2 * (bZ + 1) * (tA + 1)) :
    ((fun x => x.1.output) <$> runFrom (BridgeSys tA C Z κ) f ts
      (bridgeState (some ⟨.inr (), fun _ => repeatThen (.inr ()) true bZ⟩) (.idle ()))) =
      pure none := by
  induction bZ generalizing f ts with
  | zero =>
    by_cases hsmall : f < 2 * tA + 1
    · exact runFrom_bridgeNet_lt tA _ ts ⟨.advQuery, ()⟩ (.idle ()) ht (by cases tA <;> rfl)
        ho hh hsmall
    · have hf_eq : f = 2 * tA + 1 + 0 := by nlinarith
      rw [hf_eq]
      obtain ⟨ts', _, ho', _, hstep⟩ := runFrom_bridgeNet_add (tA := tA) (C := C) (Z := Z)
        (κ := κ) tA 0 (some ⟨.inr (), fun _ => repeatThen (.inr ()) true 0⟩)
        ts ⟨.advQuery, ()⟩ (.idle ()) ht (by cases tA <;> rfl) ho hh
      rw [hstep]
      simp [runFrom, OracleComp.iterate_zero, ho']
  | succ bZ ih =>
    by_cases hsmall : f < 2 * tA + 1
    · exact runFrom_bridgeNet_lt tA _ ts ⟨.advQuery, ()⟩ (.idle ()) ht (by cases tA <;> rfl)
        ho hh hsmall
    · obtain ⟨f₂, hf₂⟩ : ∃ f₂, f = 2 * tA + 1 + f₂ := ⟨f - (2 * tA + 1), by omega⟩
      rw [hf₂]
      obtain ⟨ts', ht', ho', hh', hstep⟩ := runFrom_bridgeNet_add (tA := tA) (C := C) (Z := Z)
        (κ := κ) tA f₂ (some ⟨.inr (), fun _ => repeatThen (.inr ()) true (bZ + 1)⟩)
        ts ⟨.advQuery, ()⟩ (.idle ()) ht (by cases tA <;> rfl) ho hh
      rw [hstep]
      cases f₂ with
      | zero => simp [runFrom, OracleComp.iterate_zero, ho']
      | succ f₃ =>
        rw [runFrom_succ_env_of_pure (BridgeSys tA C Z κ) f₃ ho' ht' rfl]
        exact ih _ (by simp [BridgeSys, ucTypedPushSystem, execSystem, SchedulerState.stepEnv,
          pushWiring, ActiveToken.ofDest])
          (by simp [SchedulerState.stepEnv, ho']) (by simp [SchedulerState.stepEnv, hh'])
          (by nlinarith)

private theorem eval_init_bridgeSys (tA : ℕ) (C : Finset (Fin 1))
    (Z : UC.Environment 1 Unit Bool Unit Bool) (κ : ℕ) :
    (initSystem (BridgeSys tA C Z κ)).eval = PMF.pure (bridgeState none (.idle ())) := by
  rw [eval_initSystem]
  dsimp only [FinEnum.card, FinEnum.equiv, BridgeSys, ucTypedPushSystem, execSystem, ucEnvComp]
  rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
  dsimp only [pushRoleEquivFin2, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Fin.succ]
  simp only [ucAdvComp, ucProtoComp, bridgeNetLoopAdv, bridgeEchoProto, pmf_norm]
  congr 1
  refine congrArg (SystemState.mk (S := BridgeSys tA C Z κ) none) (funext fun j => ?_)
  cases j <;> rfl

/-- **Parametric off-by-one timeout witness:** for EVERY `bZ tA : ℕ`, EVERY `C : Finset (Fin 1)`,
and EVERY `fuel < ucPullBridgeFuel bZ tA`, the typed-push run of
`(bridgeEchoProto, bridgeNetLoopAdv tA, bridgeAdvLoopEnv bZ)` times out with probability `1`. -/
theorem eval_run_bridgeLoop_lt {bZ tA fuel : ℕ} (hfuel : fuel < ucPullBridgeFuel bZ tA)
    (C : Finset (Fin 1)) (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem bridgeEchoProto (bridgeNetLoopAdv tA) C (bridgeAdvLoopEnv bZ) κ) z
      fuel).eval = PMF.pure none := by
  rw [eval_run, eval_init_bridgeSys, PMF.pure_bind, ← ProbComp.eval_map]
  cases fuel with
  | zero => simp [runFrom, OracleComp.iterate_zero, SchedulerState.initial, ProbComp.eval_pure]
  | succ f₁ =>
    cases bZ with
    | zero =>
      unfold ucPullBridgeFuel at hfuel
      omega
    | succ bZ =>
      rw [runFrom_succ_env_of_pure (BridgeSys tA C (bridgeAdvLoopEnv (bZ + 1)) κ) f₁ rfl rfl rfl]
      have h := runFrom_bridgeEnv_after_advQuery (tA := tA) (C := C)
        (Z := bridgeAdvLoopEnv (bZ + 1)) (κ := κ) (f := f₁) bZ
        ((SchedulerState.initial z).stepEnv (ucWiring 1 Unit Bool Bool Bool Unit Bool)
          (.emit .advQuery ()))
        (by simp [SchedulerState.stepEnv, ucWiring, pushWiring, ActiveToken.ofDest]) rfl rfl
        (by
          unfold ucPullBridgeFuel at hfuel
          nlinarith)
      erw [h, ProbComp.eval_pure]

private theorem runFrom_bridgeEnv_pull (bZ tA : ℕ) (C : Finset (Fin 1)) (κ : ℕ) :
    (UC.execMachine bridgeEchoProto (bridgeNetLoopAdv tA) κ C).runFrom
        (repeatThen (spec := UC.execSpec 1 Unit Bool Unit Bool) (.inr ()) true bZ) ((), ()) =
      pure (true, ((), ())) := by
  have hnet : ∀ k, (UC.corruptRouter C (bridgeEchoProto κ C)).runFrom
      (UC.liftNet (repeatThen (spec := UC.netSpec (UC.RoutedNetQ 1 Unit Bool)
        (UC.RoutedNetR Bool Bool)) (.inr false) (true, ()) k)) () = pure ((true, ()), ()) := by
    intro k
    induction k with
    | zero =>
      erw [repeatThen, UC.liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure]
      rfl
    | succ k ih =>
      simp only [repeatThen, UC.liftNet, Machine.liftRightProgram_bind,
        Machine.liftRightProgram_query]
      erw [Machine.runFrom_bind, Machine.runFrom_query, UC.corruptRouter_handle_inr_inr,
        StateT.run_map]
      change (pure (Sum.inr true, ()) >>= fun _ => _) = _
      rw [pure_bind]
      exact ih
  induction bZ with
  | zero =>
    erw [repeatThen, Machine.runFrom_pure]
    rfl
  | succ bZ ih =>
    simp only [repeatThen]
    erw [Machine.runFrom_bind, Machine.runFrom_query, UC.execMachine_handle_inr]
    change (Equiv.prodAssoc _ _ _ <$>
      (UC.corruptRouter C (bridgeEchoProto κ C)).runFrom
        (UC.liftNet (repeatThen (.inr false) (true, ()) tA)) () >>= fun _ => _) = _
    erw [hnet tA, map_pure, pure_bind]
    exact ih

/-- **Parametric exact `= 1` fuel-boundary separation:** for EVERY `bZ tA : ℕ`, EVERY
`C : Finset (Fin 1)`, and EVERY `fuel < ucPullBridgeFuel bZ tA`, the distinguishing advantage
between `pullBridgeGame` at `fuel` and `UC.ucGame` on `(bridgeEchoProto, bridgeNetLoopAdv tA,
bridgeAdvLoopEnv bZ)` is exactly `1`. Composes directly with
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_pullBridge_loop_eq_one {bZ tA fuel : ℕ} (hfuel : fuel < ucPullBridgeFuel bZ tA)
    (C : Finset (Fin 1)) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (pullBridgeGame bridgeEchoProto (bridgeNetLoopAdv tA) (fun _ _ => fuel)
        ⟨C, bridgeAdvLoopEnv bZ, z⟩ κ)
      (UC.ucGame bridgeEchoProto (bridgeNetLoopAdv tA) ⟨C, bridgeAdvLoopEnv bZ, z⟩ κ) = 1 := by
  have h1 : pullBridgeGame bridgeEchoProto (bridgeNetLoopAdv tA) (fun _ _ => fuel)
      ⟨C, bridgeAdvLoopEnv bZ, z⟩ κ = PMF.pure false := by
    rw [pullBridgeGame, eval_exec, eval_run_bridgeLoop_lt hfuel C κ z, PMF.pure_map]
    rfl
  have h2 : UC.ucGame bridgeEchoProto (bridgeNetLoopAdv tA) ⟨C, bridgeAdvLoopEnv bZ, z⟩ κ =
      PMF.pure true := by
    rw [UC.ucGame, UC.eval_exec_eq_bind_closeProgram]
    simp only [bridgeNetLoopAdv, bridgeEchoProto, ProbComp.eval_pure, PMF.pure_bind,
      bridgeAdvLoopEnv]
    erw [runFrom_bridgeEnv_pull, Machine.closeProgram_pure, ProbComp.eval_pure]
  rw [h1, h2, Game.advantage_pure_false_left, Game.succProbability, PMF.pure_apply_self]
  rfl

private theorem advance_sample_bind_local {ι : Type} {spec : ι → Type} {α β : Type}
    (coin : ProbComp β) (cont : β → ProbOracleComp spec α) :
    UC.advance (ProbOracleComp.sample coin >>= cont) = coin >>= fun b => UC.advance (cont b) := by
  induction coin using OracleComp.induction with
  | pure b => rfl
  | query_bind k f ih =>
    change UC.advance (PFunctor.FreeM.bind (OracleComp.query (.inl k))
        fun a => ProbOracleComp.sample (f a) >>= cont) = _
    rw [UC.advance_sample]
    exact bind_congr fun a => ih a

private theorem eval_run_bridgeBranchCoin_lt {bZ tA fuel : ℕ} (h1 : 1 ≤ fuel)
    (h2 : fuel < ucPullBridgeFuel bZ tA) (p : ℚ) (C : Finset (Fin 1)) (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem bridgeEchoProto (bridgeNetLoopAdv tA) C (bridgeBranchCoinEnv bZ p) κ)
        z fuel).eval =
      (ProbComp.bernoulliRat p).eval.map (fun b => if b then none else some false) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  have hbZ_pos : 1 ≤ bZ := by
    by_contra h0
    have hbZ0 : bZ = 0 := by omega
    subst hbZ0
    simp only [ucPullBridgeFuel, mul_zero, zero_mul, zero_add] at h2
    omega
  obtain ⟨b', rfl⟩ : ∃ b', bZ = b' + 1 := ⟨bZ - 1, by omega⟩
  rw [eval_run, eval_init_bridgeSys, PMF.pure_bind, ← ProbComp.eval_map,
    runFrom_succ_env (BridgeSys tA C (bridgeBranchCoinEnv (b' + 1) p) κ) f' rfl rfl]
  dsimp only [bridgeState]
  have hstep : (BridgeSys tA C (bridgeBranchCoinEnv (b' + 1) p) κ).env.handle (.start z) none =
      ProbComp.bernoulliRat p >>= fun b =>
        pure (ucEnvAction (if b then .wait (.inr ()) (fun _ => repeatThen (.inr ()) true b')
          else .done false)) := by
    change ucEnvAction <$> UC.advance (ProbOracleComp.sample (ProbComp.bernoulliRat p) >>=
        fun b => if b then bridgeAdvLoopEnv (b' + 1) κ z else pure false) = _
    rw [advance_sample_bind_local, map_bind]
    exact bind_congr fun b => by cases b <;> rfl
  change ((fun x => x.1.output) <$>
    ((BridgeSys tA C (bridgeBranchCoinEnv (b' + 1) p) κ).env.handle (.start z) none >>=
      fun x => runFrom (BridgeSys tA C (bridgeBranchCoinEnv (b' + 1) p) κ) f'
        ((SchedulerState.initial z).stepEnv _ x.1) (bridgeState x.2 (.idle ())))).eval = _
  erw [hstep, bind_assoc, map_bind, ProbComp.eval_bind]
  rw [PMF.map]
  refine congrArg ((ProbComp.bernoulliRat p).eval.bind) (funext fun b => ?_)
  erw [pure_bind]
  dsimp only [Function.comp_apply]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ucEnvAction]
    rw [runFrom_of_output_isSome _ f' (by simp [SchedulerState.stepEnv])]
    simp [SchedulerState.stepEnv, ProbComp.eval_pure]
  | true =>
    simp only [↓reduceIte, ucEnvAction]
    have h := runFrom_bridgeEnv_after_advQuery (tA := tA) (C := C)
      (Z := bridgeBranchCoinEnv (b' + 1) p) (κ := κ) (f := f') b'
      ((SchedulerState.initial z).stepEnv (ucWiring 1 Unit Bool Bool Bool Unit Bool)
        (.emit .advQuery ()))
      (by simp [SchedulerState.stepEnv, ucWiring, pushWiring, ActiveToken.ofDest]) rfl rfl
      (by
        unfold ucPullBridgeFuel at h2
        nlinarith)
    erw [h, ProbComp.eval_pure]

/-- **Exact fractional timeout probability:** for every `1 ≤ fuel < ucPullBridgeFuel bZ tA`,
`0 ≤ p ≤ 1`, and `C : Finset (Fin 1)`, the timeout probability of `pullBridgeTimeoutGame` on
`bridgeBranchCoinEnv bZ p` is exactly `Real.toNNReal (p : ℝ)`. -/
theorem succProbability_pullBridgeTimeout_branchCoin {bZ tA fuel : ℕ} (h1 : 1 ≤ fuel)
    (h2 : fuel < ucPullBridgeFuel bZ tA) {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (C : Finset (Fin 1)) (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (pullBridgeTimeoutGame bridgeEchoProto (bridgeNetLoopAdv tA) (fun _ _ => fuel)
        ⟨C, bridgeBranchCoinEnv bZ p, z⟩ κ) = Real.toNNReal (p : ℝ) := by
  apply NNReal.eq
  rw [Game.coe_succProbability, pullBridgeTimeoutGame, eval_timeout_true_eq_run_none,
    eval_run_bridgeBranchCoin_lt h1 h2 p C κ z, PMF.map_apply, tsum_eq_single true]
  · simp [ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc hp0 hp1,
      Real.coe_toNNReal (p : ℝ) (Rat.cast_nonneg.mpr hp0)]
  · intro b hb
    cases b <;> simp_all

/-- **Exact interior fractional sharpness (`advantage = timeout = p`):** for every
`1 ≤ fuel < ucPullBridgeFuel bZ tA`, `0 ≤ p ≤ 1`, and `C : Finset (Fin 1)`, the distinguishing
advantage between `pullBridgeGame` at `fuel` and `UC.ucGame` on `bridgeBranchCoinEnv bZ p` equals
`Real.toNNReal (p : ℝ)`, matching `closeTo_exec_ucTypedPushSystem_ucExec` and
`pullBridgeGame_indistinguishableWithin_ucGame_of_timeout` with equality. -/
theorem advantage_pullBridge_branchCoin_eq {bZ tA fuel : ℕ} (h1 : 1 ≤ fuel)
    (h2 : fuel < ucPullBridgeFuel bZ tA) {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (C : Finset (Fin 1)) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (pullBridgeGame bridgeEchoProto (bridgeNetLoopAdv tA) (fun _ _ => fuel)
        ⟨C, bridgeBranchCoinEnv bZ p, z⟩ κ)
      (UC.ucGame bridgeEchoProto (bridgeNetLoopAdv tA) ⟨C, bridgeBranchCoinEnv bZ p, z⟩ κ) =
        Real.toNNReal (p : ℝ) := by
  have hpush : pullBridgeGame bridgeEchoProto (bridgeNetLoopAdv tA) (fun _ _ => fuel)
      ⟨C, bridgeBranchCoinEnv bZ p, z⟩ κ = PMF.pure false := by
    rw [pullBridgeGame, eval_exec, eval_run_bridgeBranchCoin_lt h1 h2 p C κ z, PMF.map_comp]
    have hconst : (fun b : Bool => (if b then none else some false).getD false) =
        Function.const Bool false :=
      funext fun b => by cases b <;> rfl
    change (ProbComp.bernoulliRat p).eval.map
      (fun b => (if b then none else some false).getD false) = _
    rw [hconst, PMF.map_const]
  have hpull : UC.ucGame bridgeEchoProto (bridgeNetLoopAdv tA) ⟨C, bridgeBranchCoinEnv bZ p, z⟩ κ =
      (ProbComp.bernoulliRat p).eval := by
    rw [UC.ucGame, UC.eval_exec_eq_bind_closeProgram]
    simp only [bridgeNetLoopAdv, bridgeEchoProto, ProbComp.eval_pure, PMF.pure_bind,
      bridgeBranchCoinEnv]
    erw [Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeProgram_bind,
      Machine.closeProgram_map, Machine.closeProgram_sample, map_bind, ProbComp.eval_bind,
      ProbComp.eval_map, PMF.bind_map]
    refine Eq.trans (congrArg ((ProbComp.bernoulliRat p).eval.bind) (funext fun b => ?_))
      (PMF.bind_pure _)
    cases b with
    | false =>
      dsimp only [Function.comp_apply, ite_false]
      erw [Machine.runFrom_pure, Machine.closeProgram_pure, map_pure, ProbComp.eval_pure]
    | true =>
      dsimp only [Function.comp_apply, ite_true]
      erw [bridgeAdvLoopEnv, runFrom_bridgeEnv_pull, Machine.closeProgram_pure,
        map_pure, ProbComp.eval_pure]
  apply NNReal.eq
  rw [hpush, hpull, Game.advantage_pure_false_left, Game.coe_succProbability,
    ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc hp0 hp1,
    Real.coe_toNNReal (p : ℝ) (Rat.cast_nonneg.mpr hp0)]

end Sharpness

end Cslib.Crypto.Protocols.UC.TypedPush
