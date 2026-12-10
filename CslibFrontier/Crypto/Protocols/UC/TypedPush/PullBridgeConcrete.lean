/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridge
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Concrete Sampling Budgets and Completion for `UC.TypedPush.PullBridge`

This module equips the statically typed pull-to-push bridge
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`) with its first concrete
non-asymptotic layer: reachable-run sampling-call budgets (`isQueryBounded_run_ucTypedPushSystem`)
and exact zero-timeout completion at the scheduler fuel threshold
(`ucPullBridgeFuel`, `eval_run_ucTypedPushSystem_none_eq_zero`) (toward `#11047`; original library
infrastructure, no cited theorem).

Timeout-game transfers, single-session composition, and fuel/fractional sharpness separations are
deferred to follow-up layers under `#11047` so game and timeout constructors can be reconciled with
`#13235` under one shared interface.

## Model and scope

* **Exact fuel threshold (`ucPullBridgeFuel`):** `ucPullBridgeFuel bZ tA := 2 * bZ * (tA + 1) + 1`
  tracks the scheduler step budget of `eval_run_ucTypedPushSystem` for an environment making at
  most `bZ` external queries and an adversary making at most `tA` external queries per activation.
  Private environment coins consume zero scheduler fuel (`ProbOracleComp.IsQueryBounded`).
* **Reachable-run sampling budgets:** `ucEnvComp` and `ucAdvComp` store arbitrary continuations in
  their state types, so `TypedPush.isQueryBounded_run` cannot apply directly. Instead, via
  `UC.isCostBounded_advance`, `UC.mem_support_advance_wait_isCostBounded`
  (`CslibFrontier/Crypto/Protocols/UC/PullAdvance.lean`), and
  `OracleComp.IsCostBounded.bind_on_support`
  (`CslibFrontier/Languages/Probabilistic/QueryCount/Support.lean`), `isBounded_ucProtoComp`
  preserves protocol sampling budgets with zero overhead, `isQueryBounded_ucEnvComp_handle` and
  `isQueryBounded_ucAdvComp_handle` bound one step and preserve continuation budgets, and
  `isQueryBounded_run_ucTypedPushSystem` bounds the total sampling calls of any `fuel`-step run.
* **Completion at sufficient fuel:** `eval_run_ucTypedPushSystem_none_eq_zero` certifies zero
  timeout probability `(run (ucTypedPushSystem π A C Z κ) z fuel).eval none = 0` once
  `ucPullBridgeFuel bZ tA ≤ fuel`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.ucPullBridgeFuel`: exact pull-to-push scheduler fuel
  schedule `2 * bZ * (tA + 1) + 1`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.isBounded_ucProtoComp`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_ucEnvComp_handle`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_ucAdvComp_handle`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_step_ucTypedPushSystem`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_ucTypedPushSystem`: component-level and
  single-step preservation, plus reachable-run sampling budget for `ucTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPushSystem_none_eq_zero`: zero timeout
  probability once `fuel` meets `ucPullBridgeFuel bZ tA`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

section Budgets

/-- Exact scheduler step fuel `2 * bZ * (tA + 1) + 1` required by `eval_run_ucTypedPushSystem`
when the environment makes at most `bZ` external queries and each adversary activation makes at
most `tA` external queries. -/
@[expose] def ucPullBridgeFuel (bZ tA : ℕ) : ℕ :=
  2 * bZ * (tA + 1) + 1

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
    refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance hp),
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
        exact fun r => ((UC.mem_support_advance_wait_isCostBounded hp hcs).2 r).mono
          (Nat.sub_le _ 1)
      · simp only [ucEnvAction, Option.some.injEq, Sigma.mk.injEq] at hcont
        rcases hcont with ⟨rfl, hk⟩
        cases eq_of_heq hk
        exact fun r => ((UC.mem_support_advance_wait_isCostBounded hp hcs).2 r).mono
          (Nat.sub_le _ 1)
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
    refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance hsub),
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
      exact fun rr => ((UC.mem_support_advance_wait_isCostBounded hsub hcs).2 rr).mono
        (Nat.sub_le _ 1)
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
      exact (hst.1.bind_on_support fun y hy =>
        ih y (hst.2 y (by rwa [ProbComp.support_eval]))).mono (by rw [Nat.succ_mul, Nat.add_comm])
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  exact hinit.bind_on_support fun st₀ hst₀ =>
    hiter fuel (SchedulerState.initial z, st₀)
      ⟨fun _ h => by
        cases h
        rfl, hinit_reach st₀ (by rwa [ProbComp.support_eval])⟩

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

end Budgets

end Cslib.Crypto.Protocols.UC.TypedPush
