/-
Copyright (c) 2026 Peter Rindal, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.TypedPush.BurstExit
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Link
import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Tests for Statically Typed Local-Port Push Execution (`UC.TypedPush`)

End-to-end witness suite exercising `Cslib.Crypto.Protocols.UC.TypedPush`:

* **5-component swappable-network test (`#8720`)**: `Z`, `Alice`, `Bob`, `A`, and swappable network
  `N` (`netComp .fifo` vs. `netComp .adversarySelects` via `TypedSystem.replaceNode`), written
  solely against local `PortSig`s with zero global `Msg` or `Fin m` addresses. Verifies both exact
  fuel-11 traces and output bits (`false` vs. `true`), decision stability for all `fuel ≥ 11`, and
  separation on both `run` (`some false ≠ some true`) and `exec` (`false ≠ true`).
* **Multi-step delivery isolation**: for *any* `Z : EnvComponent envSig`, uses
  `TraceEntry.wiredTo_of_toToken_eq` and `support_runFull_wiredTo_of_token` to prove exclusion of
  `Z` from delivering to `(.net, .release)`, `Z`-delivery isolation for `alice`/`adversary`, and no
  direct `alice → bob` delivery, plus a checked drop-branch trace (`net_drop_absent_packet_yields`)
  exercising `netComp`'s `.yield` fallback on releasing an absent packet.
* **Single-component state re-encoding**: verifies `StateSim.replaceNode`,
  `eval_runTrace_eq_of_stateSim`, and `eval_exec_eq_of_stateSim` under a list-encoded `Bob`.
* **Model boundaries**: probabilistic coin-flipping component with non-zero sampling budget
  `t = 1` (`isQueryBounded_run`), non-terminating two-component loop yielding `run = none` and
  `exec = false` at every `fuel`, and a self-wired multi-writer component exercising a reachable
  halted-target skip (`runFrom_succ_node_of_mem_halted`) and non-vacuous monotonicity
  (`support_runFrom_monotonicity`) from non-empty `halted`, `trace`, and `wireLog`.
* **Subsystem reactive burst-exit (`TypedPush.BurstExit`)**: two-node `outer → inner` subsystem
  exercising `subExitsWithin_of_subReactiveWiring` at exact `reactiveBurstFuel = 5`, tightness
  (`¬ SubExitsWithin ... 4 ...` and `¬ SubExitsWithin ... 0 ...`) via external elimination of
  opaque `SubExitsWithin` (`subExitsWithin_zero`, `subExitsWithin_succ_of_not_mem_halted`), and
  `.halt`/`.yield` exits via `subExitsWithin_succ_of_mem_halted`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCTypedPush

open Cslib
open Cslib.Crypto.Protocols.UC.TypedPush

/-! ### 5-component local port signatures and static wiring (`#8720`) -/

private inductive Item where | x | y deriving DecidableEq, BEq
private inductive Policy where | fifo | adversarySelects deriving DecidableEq
private inductive Role where | alice | bob | adversary | net deriving DecidableEq

private instance : FinEnum Role :=
  FinEnum.ofList [.alice, .bob, .adversary, .net] (by rintro (_ | _ | _ | _) <;> decide)

private inductive EnvIn where | report
private inductive EnvOut where | startAlice | pollBob
private inductive AliceIn where | start | ready
private inductive AliceOut where | submit
private inductive BobIn where | deliver | poll
private inductive BobOut where | report
private inductive AdvIn where | pending
private inductive AdvOut where | release
private inductive NetIn where | submit | release
private inductive NetOut where | ready | pending | deliver

private abbrev envSig : PortSig :=
  ⟨EnvIn, fun | .report => Option Item, EnvOut, fun | .startAlice => Unit | .pollBob => Unit⟩
private abbrev aliceSig : PortSig := ⟨AliceIn, fun _ => Unit, AliceOut, fun _ => Item⟩
private abbrev bobSig : PortSig :=
  ⟨BobIn, fun | .deliver => Item | .poll => Unit, BobOut, fun _ => Option Item⟩
private abbrev advSig : PortSig := ⟨AdvIn, fun _ => Item × Item, AdvOut, fun _ => Item⟩
private abbrev netSig : PortSig :=
  ⟨NetIn, fun _ => Item, NetOut, fun | .ready => Unit | .pending => Item × Item | .deliver => Item⟩

private abbrev roleSig : Role → PortSig
  | .alice => aliceSig | .bob => bobSig | .adversary => advSig | .net => netSig

private def netWiring : Wiring envSig roleSig where
  fromEnv
    | .startAlice => .toNode .alice .start
    | .pollBob => .toNode .bob .poll
  fromNode
    | .alice, .submit => .toNode .net .submit
    | .bob, .report => .toEnv .report
    | .adversary, .release => .toNode .net .release
    | .net, .ready => .toNode .alice .ready
    | .net, .pending => .toNode .adversary .pending
    | .net, .deliver => .toNode .bob .deliver

/-! ### The 5 components (purely local typed ports, zero `Fin m` addresses) -/

private def envZ : EnvComponent envSig :=
  EnvComponent.stateless fun
    | .start _ => .emit .startAlice ()
    | .resume => .emit .pollBob ()
    | .deliver ⟨.report, v⟩ => .decide (decide (v = some .y))

private def aliceComp : PushComponent aliceSig :=
  PushComponent.stateless fun
    | ⟨.start, _⟩ => .emit .submit .x
    | ⟨.ready, _⟩ => .emit .submit .y

private def bobComp : PushComponent bobSig :=
  PushComponent.ofPure (Option Item) none fun input first =>
    match input with
    | ⟨.deliver, v⟩ => (.yield, match first with | none => some v | some u => some u)
    | ⟨.poll, _⟩ => (.emit .report first, first)

private def advComp : PushComponent advSig :=
  PushComponent.stateless fun | ⟨.pending, (_, second)⟩ => .emit .release second

private def netComp (policy : Policy) : PushComponent netSig :=
  PushComponent.ofPure (List Item) [] fun input queue =>
    match input with
    | ⟨.submit, v⟩ =>
      match queue with
      | [] => (.emit .ready (), [v])
      | first :: rest =>
        match policy with
        | .fifo => (.emit .deliver first, rest ++ [v])
        | .adversarySelects => (.emit .pending (first, v), queue ++ [v])
    | ⟨.release, v⟩ =>
      if queue.contains v then (.emit .deliver v, queue.erase v) else (.yield, queue)

private def fifoSystem : TypedSystem envSig roleSig where
  env := envZ
  comp
    | .alice => aliceComp | .bob => bobComp | .adversary => advComp | .net => netComp .fifo
  wiring := netWiring

private def advSystem : TypedSystem envSig roleSig :=
  fifoSystem.replaceNode .net (netComp .adversarySelects)

private def mkState (S : TypedSystem envSig roleSig)
    (e : S.env.State) (a : (S.comp .alice).State) (b : (S.comp .bob).State)
    (adv : (S.comp .adversary).State) (n : (S.comp .net).State) : SystemState S where
  env := e
  node | .alice => a | .bob => b | .adversary => adv | .net => n

/-! ### Exact fuel-11 traces, outputs, and decision stability (`.fifo` vs `.adversarySelects`) -/

private def fifoExpectedTrace : List (Option Role) :=
  [none, some .alice, some .net, some .alice, some .net, some .bob, none, some .bob, none]

private def advExpectedTrace : List (Option Role) :=
  [none, some .alice, some .net, some .alice, some .net, some .adversary, some .net,
    some .bob, none, some .bob, none]

private theorem eval_of_runFrom_pure {S : TypedSystem envSig roleSig}
    (aux : List Bool) (fuel : ℕ) (st0 : SystemState S) (tsF : SchedulerState envSig roleSig)
    (b : Bool) (hEnv : S.env.init = pure st0.env)
    (hNode : ∀ i, (S.comp i).init = pure (st0.node i))
    (hRun : ∃ stF, runFrom S fuel (SchedulerState.initial aux) st0 = pure (tsF, stF))
    (hOut : tsF.output = some b) :
    (runTrace S aux fuel).eval = PMF.pure (tsF.trace, some b) ∧
      (run S aux fuel).eval = PMF.pure (some b) ∧
      (exec S aux fuel).eval = PMF.pure b ∧
      ∀ f ≥ fuel,
        (run S aux f).eval = PMF.pure (some b) ∧ (exec S aux f).eval = PMF.pure b := by
  obtain ⟨stF, hF⟩ := hRun
  have hTrace : (runTrace S aux fuel).eval = PMF.pure (tsF.trace, some b) := by
    rw [runTrace, ProbComp.eval_map, eval_runFull_of_pure_init S aux fuel st0 hEnv hNode, hF,
      ProbComp.eval_pure, PMF.pure_map, hOut]
  have hRunF : (run S aux fuel).eval = PMF.pure (some b) := by
    rw [run, ProbComp.eval_map, eval_runFull_of_pure_init S aux fuel st0 hEnv hNode, hF,
      ProbComp.eval_pure, PMF.pure_map, hOut]
  have hExecF : (exec S aux fuel).eval = PMF.pure b := by
    rw [exec, run, ProbComp.eval_map, ProbComp.eval_map,
      eval_runFull_of_pure_init S aux fuel st0 hEnv hNode, hF, ProbComp.eval_pure, PMF.pure_map,
      PMF.pure_map, hOut]
    rfl
  have hNone : (run S aux fuel).eval none = 0 := by
    simp only [hRunF, PMF.pure_apply, reduceCtorEq, ↓reduceIte]
  exact ⟨hTrace, hRunF, hExecF, fun f hf =>
    ⟨(eval_run_eq_of_none_eq_zero S aux hNone hf).trans hRunF,
      (eval_exec_eq_of_none_eq_zero S aux hNone hf).trans hExecF⟩⟩

private theorem fifo_trace_and_exec (aux : List Bool) :
    (runTrace fifoSystem aux 11).eval = PMF.pure (fifoExpectedTrace, some false) ∧
      (run fifoSystem aux 11).eval = PMF.pure (some false) ∧
      (exec fifoSystem aux 11).eval = PMF.pure false ∧
      ∀ f ≥ 11,
        (run fifoSystem aux f).eval = PMF.pure (some false) ∧
          (exec fifoSystem aux f).eval = PMF.pure false := by
  let st0 : SystemState fifoSystem := mkState fifoSystem () () none () []
  let tsF : SchedulerState envSig roleSig :=
    { token := .env (.deliver ⟨.report, some .x⟩), halted := ∅, trace := fifoExpectedTrace,
      wireLog := [.fromEnv .startAlice (), .fromNode .alice .submit .x, .fromNode .net .ready (),
        .fromNode .alice .submit .y, .fromNode .net .deliver .x, .fromEnv .pollBob (),
        .fromNode .bob .report (some .x)],
      output := some false }
  exact eval_of_runFrom_pure aux 11 st0 tsF false rfl (fun i => by cases i <;> rfl)
    ⟨_, by
      rw [runFrom_succ_env_of_pure _ _ rfl rfl rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_env_of_pure _ _ rfl rfl rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_env_of_pure _ _ rfl rfl rfl, runFrom_of_output_isSome _ _ rfl]
      rfl⟩ rfl

private theorem advSelects_trace_and_exec (aux : List Bool) :
    (runTrace advSystem aux 11).eval = PMF.pure (advExpectedTrace, some true) ∧
      (run advSystem aux 11).eval = PMF.pure (some true) ∧
      (exec advSystem aux 11).eval = PMF.pure true ∧
      (∀ f ≥ 11,
        (run advSystem aux f).eval = PMF.pure (some true) ∧
          (exec advSystem aux f).eval = PMF.pure true) ∧
      (run fifoSystem aux 11).eval ≠ (run advSystem aux 11).eval ∧
      (exec fifoSystem aux 11).eval ≠ (exec advSystem aux 11).eval := by
  let st0 : SystemState advSystem := mkState advSystem () () none () []
  let tsF : SchedulerState envSig roleSig :=
    { token := .env (.deliver ⟨.report, some .y⟩), halted := ∅, trace := advExpectedTrace,
      wireLog := [.fromEnv .startAlice (), .fromNode .alice .submit .x, .fromNode .net .ready (),
        .fromNode .alice .submit .y, .fromNode .net .pending (.x, .y),
        .fromNode .adversary .release .y, .fromNode .net .deliver .y, .fromEnv .pollBob (),
        .fromNode .bob .report (some .y)],
      output := some true }
  have hAdv := eval_of_runFrom_pure aux 11 st0 tsF true rfl (fun i => by cases i <;> rfl)
    ⟨_, by
      rw [runFrom_succ_env_of_pure _ _ rfl rfl rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_env_of_pure _ _ rfl rfl rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_env_of_pure _ _ rfl rfl rfl, runFrom_zero]
      rfl⟩ rfl
  obtain ⟨hTr, hRn, hEx, hStab⟩ := hAdv
  obtain ⟨_, hFifoRn, hFifoEx, _⟩ := fifo_trace_and_exec aux
  refine ⟨hTr, hRn, hEx, hStab, fun heq => ?_, fun heq => ?_⟩
  · rw [hFifoRn, hRn] at heq
    have h := congrArg (fun p : PMF (Option Bool) => p (some true)) heq
    simp [PMF.pure_apply] at h
  · rw [hFifoEx, hEx] at heq
    have h := congrArg (fun p : PMF Bool => p true) heq
    simp [PMF.pure_apply] at h

/-! ### Multi-step delivery isolation for arbitrary environments -/

private def withEnv (Z : EnvComponent envSig) (policy : Policy) : TypedSystem envSig roleSig where
  env := Z
  comp := (fifoSystem.replaceNode .net (netComp policy)).comp
  wiring := netWiring

private theorem delivery_isolation (Z : EnvComponent envSig) (policy : Policy)
    (aux : List Bool) (fuel : ℕ)
    (ts : SchedulerState envSig roleSig) (st : SystemState (withEnv Z policy))
    (hmem : (ts, st) ∈ (runFull (withEnv Z policy) aux fuel).eval.support) :
    (∀ (ts₀ : SchedulerState envSig roleSig) (p : envSig.OutPort) (msg : envSig.outMsg p)
        (v : Item),
        (ts₀.stepEnv netWiring (.emit p msg)).token ≠ .node .net ⟨.release, v⟩) ∧
      (∀ v : Item, ts.token = .node .net ⟨.release, v⟩ →
        ∃ e, ts.wireLog.getLast? = some e ∧ ts.token = e.toToken netWiring ∧
          e.WiredTo netWiring (.node .net ⟨.release, v⟩) ∧ e.sender ≠ none) ∧
      (∀ x : PortInput envSig, ts.token = .env (.deliver x) →
        ∃ e, ts.wireLog.getLast? = some e ∧ ts.token = e.toToken netWiring ∧
          e.WiredTo netWiring (.env (.deliver x)) ∧
          e.sender ≠ some .alice ∧ e.sender ≠ some .adversary) ∧
      (∀ inp : PortInput bobSig, ts.token = .node .bob inp →
        ∃ e, ts.wireLog.getLast? = some e ∧ ts.token = e.toToken netWiring ∧
          e.WiredTo netWiring (.node .bob inp) ∧ e.sender ≠ some .alice) := by
  have hNoRel : ∀ p : envSig.OutPort, ¬ (netWiring.fromEnv p).HitsNodePort .net NetIn.release := by
    intro p; cases p <;> rintro ⟨h, _⟩ <;> cases h
  refine ⟨fun _ p msg v htok =>
      hNoRel p (TraceEntry.wiredTo_of_toToken_eq netWiring (e := .fromEnv p msg) htok),
    fun v htok => ?_, fun x htok => ?_, fun inp htok => ?_⟩
  · obtain ⟨e, hlast, hetok, hwired⟩ := support_runFull_wiredTo_of_token (withEnv Z policy) aux fuel
      hmem (by rw [htok]; intro h; cases h) (by rw [htok]; intro h; cases h)
    rw [htok] at hwired
    refine ⟨e, hlast, hetok, hwired, ?_⟩
    cases e with
    | fromEnv p _ => exact absurd hwired (hNoRel p)
    | fromNode _ _ _ => simp only [TraceEntry.sender, ne_eq, reduceCtorEq, not_false_eq_true]
  · obtain ⟨e, hlast, hetok, hwired⟩ := support_runFull_wiredTo_of_token (withEnv Z policy) aux fuel
      hmem (by rw [htok]; intro h; cases h) (by rw [htok]; intro h; cases h)
    rw [htok] at hwired
    refine ⟨e, hlast, hetok, hwired, ?_, ?_⟩
    · intro hs
      cases e with
      | fromEnv _ _ => cases hs
      | fromNode src p _ =>
        simp only [TraceEntry.sender, Option.some.injEq] at hs
        subst hs; rcases x with ⟨q, m⟩; cases p; exact hwired
    · intro hs
      cases e with
      | fromEnv _ _ => cases hs
      | fromNode src p _ =>
        simp only [TraceEntry.sender, Option.some.injEq] at hs
        subst hs; rcases x with ⟨q, m⟩; cases p; exact hwired
  · obtain ⟨e, hlast, hetok, hwired⟩ := support_runFull_wiredTo_of_token (withEnv Z policy) aux fuel
      hmem (by rw [htok]; intro h; cases h) (by rw [htok]; intro h; cases h)
    rw [htok] at hwired
    refine ⟨e, hlast, hetok, hwired, ?_⟩
    intro hs
    cases e with
    | fromEnv _ _ => cases hs
    | fromNode src p _ =>
      simp only [TraceEntry.sender, Option.some.injEq] at hs
      subst hs; rcases inp with ⟨q, m⟩; cases p
      rcases hwired with ⟨h, _⟩; cases h

/-- Concrete positive and negative witnesses for delivery isolation:
1. After 6 steps of `advSystem`, `ts6` is reachable with `token = .node .net ⟨.release, .y⟩`, and
   `support_runFull_wiredTo_of_token` identifies `.fromNode .adversary .release .y` as wired to
   that token (`sender ≠ none`).
2. The ill-wired state `tsStar` (environment holding `.deliver ⟨.report, some .y⟩` directly after
   Alice emitted `.submit .y`) is excluded from `(runFull (withEnv Z policy) aux fuel).eval.support`
   for every `Z`, `policy`, `aux`, `fuel`, and `st`. -/
private theorem delivery_isolation_witnesses (aux : List Bool) :
    (∃ ts6 st6, (ts6, st6) ∈ (runFull advSystem aux 6).eval.support ∧
      ts6.token = .node .net ⟨.release, .y⟩ ∧
      ts6.wireLog.getLast? = some (.fromNode .adversary .release .y)) ∧
    ∀ (Z : EnvComponent envSig) (policy : Policy) (fuel : ℕ) (st : SystemState (withEnv Z policy)),
      ({ token := .env (.deliver ⟨.report, some .y⟩), halted := ∅, trace := [some .alice],
         wireLog := [.fromNode .alice .submit .y], output := none }, st) ∉
        (runFull (withEnv Z policy) aux fuel).eval.support := by
  let st0 : SystemState advSystem := mkState advSystem () () none () []
  let ts6 : SchedulerState envSig roleSig :=
    { token := .node .net ⟨.release, .y⟩, halted := ∅,
      trace := [none, some .alice, some .net, some .alice, some .net, some .adversary],
      wireLog := [.fromEnv .startAlice (), .fromNode .alice .submit .x, .fromNode .net .ready (),
        .fromNode .alice .submit .y, .fromNode .net .pending (.x, .y),
        .fromNode .adversary .release .y],
      output := none }
  have hRun6 : ∃ st6, runFrom advSystem 6 (SchedulerState.initial aux) st0 = pure (ts6, st6) :=
    ⟨_, by
      rw [runFrom_succ_env_of_pure _ _ rfl rfl rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl, runFrom_zero]
      rfl⟩
  obtain ⟨st6, h6⟩ := hRun6
  have hMem6 : (ts6, st6) ∈ (runFull advSystem aux 6).eval.support := by
    rw [eval_runFull_of_pure_init advSystem aux 6 st0 rfl (fun i => by cases i <;> rfl), h6,
      ProbComp.eval_pure, PMF.mem_support_pure_iff]
  refine ⟨⟨ts6, st6, hMem6, rfl, rfl⟩, fun Z policy fuel st hmem => ?_⟩
  obtain ⟨e, hlast, _, hwired⟩ :=
    support_runFull_wiredTo_of_token (withEnv Z policy) aux fuel hmem
      (by intro h; cases h) (by intro h; cases h)
  simp only [List.getLast?_singleton, Option.some.injEq] at hlast
  subst hlast
  exact hwired

private def dropSystem : TypedSystem envSig roleSig where
  env := envZ
  comp
    | .alice => PushComponent.stateless fun _ => .emit .submit .x
    | .bob => bobComp
    | .adversary => PushComponent.stateless fun _ => .emit .release .y
    | .net => netComp .adversarySelects
  wiring := netWiring

private def dropExpectedTrace : List (Option Role) :=
  [none, some .alice, some .net, some .alice, some .net, some .adversary, some .net,
    none, some .bob, none]

private theorem net_drop_absent_packet_yields (aux : List Bool) :
    (runTrace dropSystem aux 10).eval = PMF.pure (dropExpectedTrace, some false) ∧
      (run dropSystem aux 10).eval = PMF.pure (some false) ∧
      (exec dropSystem aux 10).eval = PMF.pure false := by
  let st0 : SystemState dropSystem := mkState dropSystem () () none () []
  let tsF : SchedulerState envSig roleSig :=
    { token := .env (.deliver ⟨.report, none⟩), halted := ∅, trace := dropExpectedTrace,
      wireLog := [.fromEnv .startAlice (), .fromNode .alice .submit .x, .fromNode .net .ready (),
        .fromNode .alice .submit .x, .fromNode .net .pending (.x, .x),
        .fromNode .adversary .release .y, .fromEnv .pollBob (), .fromNode .bob .report none],
      output := some false }
  have hRun : ∃ stF, runFrom dropSystem 10 (SchedulerState.initial aux) st0 = pure (tsF, stF) :=
    ⟨_, by
      rw [runFrom_succ_env_of_pure _ _ rfl rfl rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_env_of_pure _ _ rfl rfl rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_env_of_pure _ _ rfl rfl rfl, runFrom_zero]
      rfl⟩
  obtain ⟨hTr, hRn, hEx, _⟩ :=
    eval_of_runFrom_pure aux 10 st0 tsF false rfl (fun i => by cases i <;> rfl) hRun rfl
  exact ⟨hTr, hRn, hEx⟩

/-! ### Single-component state re-encoding and zero-fuel budget transfer -/

private def bobListComp : PushComponent bobSig :=
  PushComponent.ofPure (List Item) [] fun input items =>
    match input with
    | ⟨.deliver, v⟩ => (.yield, match items with | [] => [v] | _ => items)
    | ⟨.poll, _⟩ => (.emit .report items.head?, items)

private def optToList : Option Item → List Item
  | none => []
  | some v => [v]

private theorem bob_reencode_simulation_congruence (aux : List Bool) (fuel : ℕ) :
    let S₂ := fifoSystem.replaceNode .bob bobListComp
    (runTrace S₂ aux fuel).eval = (runTrace fifoSystem aux fuel).eval ∧
      (exec S₂ aux fuel).eval = (exec fifoSystem aux fuel).eval := by
  let sim := StateSim.replaceNode fifoSystem .bob bobListComp optToList
    (by
      dsimp only [fifoSystem, bobComp, bobListComp, PushComponent.ofPure]
      rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
      rfl)
    (fun ⟨p, _⟩ s => by
      cases p <;> cases s <;>
        simp only [bobListComp, fifoSystem, bobComp, PushComponent.ofPure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq, optToList, List.head?])
  exact ⟨eval_runTrace_eq_of_stateSim sim aux fuel, eval_exec_eq_of_stateSim sim aux fuel⟩

private theorem adv_zero_budget (aux : List Bool) (fuel : ℕ) :
    (run advSystem aux fuel).IsQueryBounded 0 := by
  have hEnv : advSystem.env.IsBounded 0 := EnvComponent.isBounded_ofPure _ _ _
  have hFifo : ∀ i : Role, (fifoSystem.comp i).IsBounded 0 := fun i => by
    cases i <;> exact PushComponent.isBounded_ofPure _ _ _
  have hAdv : ∀ i : Role, (advSystem.comp i).IsBounded 0 := fun i => by
    by_cases h : i = .net
    · subst h
      rw [advSystem, TypedSystem.replaceNode_self]
      exact PushComponent.isBounded_ofPure _ _ _
    · rw [advSystem, TypedSystem.replaceNode_ne _ h]; exact hFifo i
  simpa using isQueryBounded_run advSystem aux fuel hEnv hAdv

/-! ### Probabilistic sampling (`t = 1`), non-termination, self-wiring, and reachable halt -/

private inductive CoinRole where | coin deriving DecidableEq
private instance : FinEnum CoinRole := FinEnum.ofList [.coin] (by rintro ⟨⟩; decide)

private def coinEnvSig : PortSig := ⟨Unit, fun _ => Bool, Unit, fun _ => Unit⟩
private def coinNodeSig : PortSig := ⟨Unit, fun _ => Unit, Unit, fun _ => Bool⟩

private def coinWiring : Wiring coinEnvSig (fun _ : CoinRole => coinNodeSig) where
  fromEnv _ := .toNode .coin ()
  fromNode _ _ := .toEnv ()

private def coinEnv : EnvComponent coinEnvSig :=
  EnvComponent.stateless fun
    | .start _ => .emit () ()
    | .resume => .decide false
    | .deliver ⟨(), b⟩ => .decide b

private def coinComp : PushComponent coinNodeSig where
  State := Unit
  init := pure ()
  handle _ s := do
    let c ← ProbComp.unifFin 1
    return (.emit () (decide (c = 1)), s)

private def coinSystem : TypedSystem coinEnvSig (fun _ : CoinRole => coinNodeSig) where
  env := coinEnv
  comp _ := coinComp
  wiring := coinWiring

private theorem coin_system_exec_and_budget (aux : List Bool) (fuel : ℕ) :
    (exec coinSystem aux 3).eval =
        (Probability.PMF.uniformOfFintype (Fin 2)).map (fun c => decide (c = 1)) ∧
      (run coinSystem aux fuel).IsQueryBounded (1 + FinEnum.card CoinRole * 1 + fuel * 1) := by
  let st0 : SystemState coinSystem := ⟨(), fun _ => ()⟩
  let stF : SystemState coinSystem :=
    { ({ st0 with env := () }.updateNode .coin ()) with env := () }
  have hF : runFrom coinSystem 3 (SchedulerState.initial aux) st0 =
      (ProbComp.unifFin 1 >>= fun c =>
        pure ({ token := .env (.deliver ⟨(), decide (c = 1)⟩), halted := ∅,
                trace := [none, some .coin, none],
                wireLog := [.fromEnv () (), .fromNode .coin () (decide (c = 1))],
                output := some (decide (c = 1)) }, stF)) := by
    rw [runFrom_succ_env_of_pure _ _ rfl rfl rfl,
      runFrom_succ_node _ _ rfl rfl (Finset.notMem_empty _)]
    dsimp only [coinSystem, coinComp]
    rw [bind_assoc]
    refine bind_congr fun c => ?_
    rw [pure_bind, runFrom_succ_env_of_pure _ _ rfl rfl rfl, runFrom_zero]
    rfl
  have hEnv : coinSystem.env.IsBounded 1 :=
    ⟨OracleComp.IsCostBounded.pure _ 1, fun _ _ => OracleComp.IsCostBounded.pure _ 1⟩
  have hNode : ∀ i : CoinRole, (coinSystem.comp i).IsBounded 1 := fun _ =>
    ⟨OracleComp.IsCostBounded.pure _ 1, fun _ _ => by
      dsimp only [coinSystem, coinComp]
      simpa only [Nat.add_zero] using
        (ProbComp.isQueryBounded_unifFin 1).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0⟩
  refine ⟨?_, isQueryBounded_run coinSystem aux fuel hEnv hNode⟩
  rw [exec, run, ProbComp.eval_map, ProbComp.eval_map,
    eval_runFull_of_pure_init coinSystem aux 3 st0 rfl (fun i => by cases i; rfl), hF]
  simp only [ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, Option.getD_some]
  rfl

private inductive LoopRole where | ping | pong deriving DecidableEq
private instance : FinEnum LoopRole :=
  FinEnum.ofList [.ping, .pong] (by rintro (_ | _) <;> decide)

private abbrev unitSig : PortSig := ⟨Unit, fun _ => Unit, Unit, fun _ => Unit⟩

private def loopWiring : Wiring unitSig (fun _ : LoopRole => unitSig) where
  fromEnv _ := .toNode .ping ()
  fromNode
    | .ping, _ => .toNode .pong ()
    | .pong, _ => .toNode .ping ()

private def loopSystem : TypedSystem unitSig (fun _ : LoopRole => unitSig) where
  env := EnvComponent.stateless fun _ => .emit () ()
  comp _ := PushComponent.stateless fun _ => .emit () ()
  wiring := loopWiring

private theorem nonterminating_loop_run_none (aux : List Bool) (fuel : ℕ) :
    (run loopSystem aux fuel).eval = PMF.pure none ∧
      (exec loopSystem aux fuel).eval = PMF.pure false := by
  have hLoop : ∀ n ts st, ts.output = none →
      ∃ ts' st', runFrom loopSystem n ts st = pure (ts', st') ∧ ts'.output = none := by
    intro n
    induction n with
    | zero => intro ts st ho; exact ⟨ts, st, runFrom_zero _ _ _, ho⟩
    | succ n ih =>
      intro ts st ho
      cases ht : ts.token with
      | env d =>
        rw [runFrom_succ_env_of_pure _ _ ho ht rfl]
        exact ih _ _ ho
      | node i input =>
        by_cases hh : i ∈ ts.halted
        · rw [runFrom_succ_node_of_mem_halted _ _ ho ht hh]
          exact ih _ _ ho
        · rw [runFrom_succ_node_of_pure _ _ ho ht hh rfl]
          exact ih _ _ ho
  let st0 : SystemState loopSystem := ⟨(), fun _ => ()⟩
  obtain ⟨ts', st', hRun, hOut⟩ := hLoop fuel (SchedulerState.initial aux) st0 rfl
  refine ⟨?_, ?_⟩
  · rw [run, ProbComp.eval_map,
      eval_runFull_of_pure_init loopSystem aux fuel st0 rfl (fun i => by cases i <;> rfl), hRun,
      ProbComp.eval_pure, PMF.pure_map, hOut]
  · rw [exec, run, ProbComp.eval_map, ProbComp.eval_map,
      eval_runFull_of_pure_init loopSystem aux fuel st0 rfl (fun i => by cases i <;> rfl), hRun,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_map, hOut]
    rfl

private inductive WorkerRole where | worker deriving DecidableEq
private instance : FinEnum WorkerRole := FinEnum.ofList [.worker] (by rintro ⟨⟩; decide)

private abbrev workerEnvSig : PortSig := ⟨Empty, Empty.elim, Unit, fun _ => Unit⟩

/-- Multi-writer shared input port (`Z` and `worker` both target `(.worker, ())`) and self-wire. -/
private abbrev workerWiring : Wiring workerEnvSig (fun _ : WorkerRole => unitSig) where
  fromEnv _ := .toNode .worker ()
  fromNode _ _ := .toNode .worker ()

private abbrev workerEnv : EnvComponent workerEnvSig :=
  EnvComponent.ofPure ℕ 0 fun d n =>
    match d with
    | .start _ => (.emit () (), n)
    | .resume => if n = 0 then (.emit () (), 1) else (.decide true, 2)
    | .deliver ⟨p, _⟩ => Empty.elim p

private abbrev workerComp : PushComponent unitSig :=
  PushComponent.ofPure Bool false fun _ seen =>
    if seen then (.halt, true) else (.emit () (), true)

private abbrev workerSystem : TypedSystem workerEnvSig (fun _ : WorkerRole => unitSig) where
  env := workerEnv
  comp _ := workerComp
  wiring := workerWiring

private theorem shared_port_self_wired_halted_and_monotonicity (aux : List Bool) :
    let tsMid : SchedulerState workerEnvSig (fun _ : WorkerRole => unitSig) :=
      { token := .env .resume, halted := {.worker}, trace := [none, some .worker, some .worker],
        wireLog := [.fromEnv () (), .fromNode .worker () ()], output := none }
    (exec workerSystem aux 6).eval = PMF.pure true ∧
      ∃ stMid, (tsMid, stMid) ∈ (runFull workerSystem aux 3).eval.support ∧
        ∀ ts' st', (ts', st') ∈ (runFrom workerSystem 3 tsMid stMid).eval.support →
          {.worker} ⊆ ts'.halted ∧ [none, some .worker, some .worker] <+: ts'.trace ∧
            [.fromEnv () (), .fromNode .worker () ()] <+: ts'.wireLog := by
  let st0 : SystemState workerSystem := ⟨(0 : ℕ), fun _ => false⟩
  let stMid : SystemState workerSystem :=
    ({ st0 with env := (0 : ℕ) }.updateNode .worker true).updateNode .worker true
  let tsMid : SchedulerState workerEnvSig (fun _ : WorkerRole => unitSig) :=
    { token := .env .resume, halted := {.worker}, trace := [none, some .worker, some .worker],
      wireLog := [.fromEnv () (), .fromNode .worker () ()], output := none }
  have hMidRun : runFrom workerSystem 3 (SchedulerState.initial aux) st0 = pure (tsMid, stMid) := by
    rw [runFrom_succ_env_of_pure _ _ rfl rfl rfl,
      runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl, runFrom_zero]
    rfl
  have hTail : ∃ stF, runFrom workerSystem 3 tsMid stMid =
      pure ({ token := .env .resume, halted := {.worker},
              trace := [none, some .worker, some .worker, none, none],
              wireLog := [.fromEnv () (), .fromNode .worker () (), .fromEnv () ()],
              output := some true }, stF) :=
    ⟨_, by
      rw [runFrom_succ_env_of_pure _ _ rfl rfl rfl,
        runFrom_succ_node_of_mem_halted _ _ rfl rfl (Finset.mem_singleton_self WorkerRole.worker),
        runFrom_succ_env_of_pure _ _ rfl rfl rfl, runFrom_zero]
      rfl⟩
  obtain ⟨stF, hTailRun⟩ := hTail
  have hFull6 : runFrom workerSystem 6 (SchedulerState.initial aux) st0 =
      pure ({ token := .env .resume, halted := {.worker},
              trace := [none, some .worker, some .worker, none, none],
              wireLog := [.fromEnv () (), .fromNode .worker () (), .fromEnv () ()],
              output := some true }, stF) := by
    rw [show (6 : ℕ) = 3 + 3 from rfl, runFrom_add, hMidRun, pure_bind, hTailRun]
  have hMemMid : (tsMid, stMid) ∈ (runFull workerSystem aux 3).eval.support := by
    rw [eval_runFull_of_pure_init workerSystem aux 3 st0 rfl (fun i => by cases i; rfl),
      hMidRun, ProbComp.eval_pure, PMF.mem_support_pure_iff]
  refine ⟨?_, stMid, hMemMid, fun ts' st' hmem => support_runFrom_monotonicity workerSystem 3 hmem⟩
  rw [exec, run, ProbComp.eval_map, ProbComp.eval_map,
    eval_runFull_of_pure_init workerSystem aux 6 st0 rfl (fun i => by cases i; rfl), hFull6,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
  rfl

private def fin2ToBool (c : Fin 2) : Bool := decide (c = 1)

private abbrev coinProbComp : PushComponent coinNodeSig where
  State := Fin 2
  init := ProbComp.unifFin 1
  handle _ c := pure (.emit () (fin2ToBool c), c)

private abbrev coinBoolComp : PushComponent coinNodeSig where
  State := Bool
  init := fin2ToBool <$> ProbComp.unifFin 1
  handle _ b := pure (.emit () b, b)

private abbrev coinProbSystem : TypedSystem coinEnvSig (fun _ : CoinRole => coinNodeSig) where
  env := coinEnv
  comp _ := coinProbComp
  wiring := coinWiring

private theorem probabilistic_init_and_mapState_witness (aux : List Bool)
    (st : SystemState coinProbSystem) :
    let S₂ := coinProbSystem.replaceNode .coin coinBoolComp
    let sim : StateSim coinProbSystem S₂ :=
      StateSim.replaceNode coinProbSystem .coin coinBoolComp fin2ToBool
        (ProbComp.eval_map _ _) fun _ _ => by
          rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
          rfl
    (sim.mapState st).env = st.env ∧
      cast (congrArg PushComponent.State
          (TypedSystem.replaceNode_self coinProbSystem .coin coinBoolComp))
        ((sim.mapState st).node .coin) = fin2ToBool (st.node .coin) ∧
      (runFull coinProbSystem aux 0 =
        (initSystem coinProbSystem >>= fun st₀ => pure (SchedulerState.initial aux, st₀))) ∧
      (run coinProbSystem aux 3).IsQueryBounded (1 + FinEnum.card CoinRole * 1 + 3 * 1) ∧
      (runFull S₂ aux 3).eval =
        (runFull coinProbSystem aux 3).eval.map (Prod.map id sim.mapState) := by
  intro S₂ sim
  have hEnv : coinProbSystem.env.IsBounded 1 :=
    ⟨OracleComp.IsCostBounded.pure _ 1, fun _ _ => OracleComp.IsCostBounded.pure _ 1⟩
  have hNode : ∀ i : CoinRole, (coinProbSystem.comp i).IsBounded 1 := fun _ =>
    ⟨ProbComp.isQueryBounded_unifFin 1, fun _ _ => OracleComp.IsCostBounded.pure _ 1⟩
  refine ⟨?_, ?_, ?_, isQueryBounded_run coinProbSystem aux 3 hEnv hNode,
    eval_runFull_eq_of_stateSim sim aux 3⟩
  · simp only [sim, StateSim.mapState_env, StateSim.replaceNode_mapEnv, id_eq]
    rfl
  · rw [StateSim.mapState_node]
    dsimp only [sim]
    rw [StateSim.replaceNode_mapNode_self, cast_cast, cast_eq]
  · rw [runFull_eq]
    simp only [runFrom_zero]

/-! ### Subsystem reactive burst-exit and opaque `SubExitsWithin` elimination (`BurstExit`) -/

private abbrev burstExtSig : PortSig := ⟨Unit, fun _ => Bool, Unit, fun _ => Bool⟩
private abbrev burstCallSig : PortSig := ⟨Bool, fun _ => Bool, Bool, fun _ => Bool⟩

private def burstCallSpec : CascadeSpec burstCallSig := ⟨id, id⟩

private def oneSubCallComp : PushComponent burstCallSig :=
  PushComponent.ofPure Bool false fun inp s =>
    match inp.1, s with
    | false, _ => (.emit true inp.2, false)
    | true, false => (.emit true (!inp.2), true)
    | true, true => (.emit false inp.2, false)

private theorem oneSubCallComp_cascadeBounded : oneSubCallComp.CascadeBounded burstCallSpec 1 := by
  refine ⟨fun k s => s = false → 1 ≤ k, fun _ h0 => ?_, ?_⟩
  · simp only [oneSubCallComp, PushComponent.ofPure, ProbComp.eval_pure] at h0
    have hEq := (PMF.mem_support_pure_iff _ _).mp h0
    subst hEq
    exact fun _ => le_rfl
  · intro k s inp out s' hI hmem
    simp only [oneSubCallComp, PushComponent.ofPure, ProbComp.eval_pure] at hmem
    rcases inp with ⟨p, b⟩
    cases p with
    | false =>
      rcases (PMF.mem_support_pure_iff _ _).mp hmem with ⟨rfl, rfl⟩
      simp only [burstCallSpec, id_eq, Bool.false_eq_true, ↓reduceIte]
      exact fun _ => le_rfl
    | true =>
      cases s with
      | false =>
        rcases (PMF.mem_support_pure_iff _ _).mp hmem with ⟨rfl, rfl⟩
        simp only [burstCallSpec, id_eq, ↓reduceIte]
        exact ⟨hI rfl, fun h => by cases h⟩
      | true =>
        rcases (PMF.mem_support_pure_iff _ _).mp hmem with ⟨rfl, rfl⟩
        simp only [burstCallSpec, id_eq, Bool.false_eq_true, ↓reduceIte]
        exact fun _ => le_rfl

private inductive PairRole : Type where
  | outer
  | inner
  deriving DecidableEq

private instance : Fintype PairRole :=
  ⟨{.outer, .inner}, fun x => by
    cases x
    · exact Finset.mem_insert.mpr (Or.inl rfl)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩

private def pairSubWiring : SubWiring burstExtSig (fun _ : PairRole => burstCallSig) where
  fromSub
    | .outer, true => .toNode .inner false rfl
    | .outer, false => .toEnv () rfl
    | .inner, _ => .toNode .outer true rfl

private def pairSubComp : PairRole → PushComponent burstCallSig
  | .outer => oneSubCallComp
  | .inner => PushComponent.stateless fun ⟨_, b⟩ => .emit false b

-- Tight 5-activation `subExitsWithin_of_subReactiveWiring` witness + negative external
-- elimination of opaque `SubExitsWithin` at fuel `4` (and `0`).
example (b : Bool) :
    let cs₀ : SubCompState pairSubComp := ⟨fun | .outer => false | .inner => (), ∅⟩
    (∃ Inv : SubCompState pairSubComp → Prop,
      Inv cs₀ ∧
      ∀ cs, Inv cs → SubExitsWithin pairSubComp pairSubWiring Inv 5 ⟨.outer, ⟨false, b⟩⟩ cs) ∧
    ¬ SubExitsWithin pairSubComp pairSubWiring (fun _ => True) 4 ⟨.outer, ⟨false, b⟩⟩ cs₀ ∧
    ¬ SubExitsWithin pairSubComp pairSubWiring (fun _ => True) 0 ⟨.outer, ⟨false, b⟩⟩ cs₀ := by
  intro cs₀
  let rank : PairRole → ℕ | .inner => 0 | .outer => 1
  have hW : SubReactiveWiring pairSubWiring
      (fun | .outer => burstCallSpec | .inner => leafCascadeSpec burstCallSig) rank := by
    rintro (_ | _) (_ | _)
    · exact trivial
    · exact Nat.zero_lt_one
    · exact ⟨Nat.zero_lt_one, rfl⟩
    · exact ⟨Nat.zero_lt_one, rfl⟩
  obtain ⟨Inv, hInit, hExit⟩ := subExitsWithin_of_subReactiveWiring pairSubComp pairSubWiring
    (fun | .outer => burstCallSpec | .inner => leafCascadeSpec burstCallSig) rank rank 1
    (by rintro (_ | _) <;> decide)
    (by rintro (_ | _)
        · exact oneSubCallComp_cascadeBounded
        · exact PushComponent.cascadeBounded_leaf _)
    hW
  have h1 : rankBudget rank rank 1 = 1 := by
    change ∑ i ∈ ({PairRole.outer, PairRole.inner} : Finset PairRole),
      (if rank i = 1 then rank i else 0) = 1
    rw [Finset.sum_pair (by decide)]
    rfl
  have h5 : reactiveBurstFuel rank rank 1 = 5 :=
    congrArg (fun k => (1 + 1) * (k + 1) + 1) h1
  refine ⟨⟨Inv, hInit _ ?_, fun cs hcs => h5 ▸ hExit ⟨.outer, ⟨false, b⟩⟩ cs hcs⟩, ?_, ?_⟩
  · rintro (_ | _)
    · dsimp only [pairSubComp, oneSubCallComp, PushComponent.ofPure]
      rw [ProbComp.eval_pure]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    · dsimp only [pairSubComp, PushComponent.stateless, PushComponent.ofPure]
      rw [ProbComp.eval_pure]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
  · intro h4
    have h3 := ((subExitsWithin_succ_of_not_mem_halted (Finset.notMem_empty _)).mp h4)
      (.emit true b) false (by
        simp only [pairSubComp, oneSubCallComp, PushComponent.ofPure, ProbComp.eval_pure]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl)
    have h2 := ((subExitsWithin_succ_of_not_mem_halted (Finset.notMem_empty _)).mp h3)
      (.emit false b) () (by
        simp only [pairSubComp, PushComponent.stateless, PushComponent.ofPure, ProbComp.eval_pure]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl)
    have h1' := ((subExitsWithin_succ_of_not_mem_halted (Finset.notMem_empty _)).mp h2)
      (.emit true (!b)) true (by
        simp only [pairSubComp, oneSubCallComp, PushComponent.ofPure, ProbComp.eval_pure]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl)
    have h0 := ((subExitsWithin_succ_of_not_mem_halted (Finset.notMem_empty _)).mp h1')
      (.emit false (!b)) () (by
        simp only [pairSubComp, PushComponent.stateless, PushComponent.ofPure, ProbComp.eval_pure]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl)
    exact (subExitsWithin_zero _ _ _ _ _).mp h0
  · exact (subExitsWithin_zero _ _ _ _ _).mp

-- Halted-node `.halt` transition, `.yield` early exit, and round-trip external introduction and
-- elimination via `subExitsWithin_succ_of_mem_halted` / `subExitsWithin_succ_of_not_mem_halted`.
example (b : Bool) :
    let haltSub : PairRole → PushComponent burstCallSig
      | .outer => oneSubCallComp | .inner => PushComponent.stateless fun _ => .halt
    let yieldSub : PairRole → PushComponent burstCallSig
      | .outer => PushComponent.stateless fun _ => .yield
      | .inner => PushComponent.stateless fun _ => .yield
    let cs₀ : SubCompState haltSub := ⟨fun | .outer => false | .inner => (), ∅⟩
    let csHalted : SubCompState haltSub := ⟨fun | .outer => false | .inner => (), { .inner }⟩
    let csY : SubCompState yieldSub := ⟨fun | .outer => () | .inner => (), ∅⟩
    SubExitsWithin haltSub pairSubWiring (fun cs => PairRole.inner ∈ cs.halted) 2
      ⟨.outer, ⟨false, b⟩⟩ cs₀ ∧
    (SubExitsWithin haltSub pairSubWiring (fun cs => PairRole.inner ∈ cs.halted) 1
      ⟨.inner, ⟨false, b⟩⟩ csHalted ↔ PairRole.inner ∈ csHalted.halted) ∧
    SubExitsWithin yieldSub pairSubWiring (fun cs => cs.halted = ∅) 1
      ⟨.outer, ⟨false, b⟩⟩ csY := by
  intro haltSub yieldSub cs₀ csHalted csY
  refine ⟨?_, subExitsWithin_succ_of_mem_halted (Finset.mem_singleton_self _), ?_⟩
  · refine (subExitsWithin_succ_of_not_mem_halted (Finset.notMem_empty _)).mpr fun out₁ s₁ h₁ => ?_
    simp only [haltSub, oneSubCallComp, PushComponent.ofPure, ProbComp.eval_pure] at h₁
    rcases (PMF.mem_support_pure_iff _ _).mp h₁ with ⟨rfl, rfl⟩
    refine (subExitsWithin_succ_of_not_mem_halted (Finset.notMem_empty _)).mpr fun out₂ s₂ h₂ => ?_
    simp only [haltSub, PushComponent.stateless, PushComponent.ofPure, ProbComp.eval_pure] at h₂
    rcases (PMF.mem_support_pure_iff _ _).mp h₂ with ⟨rfl, rfl⟩
    exact Finset.mem_insert_self _ _
  · refine (subExitsWithin_succ_of_not_mem_halted (Finset.notMem_empty _)).mpr fun out s h => ?_
    simp only [yieldSub, PushComponent.stateless, PushComponent.ofPure, ProbComp.eval_pure] at h
    rcases (PMF.mem_support_pure_iff _ _).mp h with ⟨rfl, rfl⟩
    rfl

end CslibFrontierTests.Crypto.UCTypedPush
