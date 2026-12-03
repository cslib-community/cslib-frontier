/-
Copyright (c) 2026 Peter Rindal, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Core
public import Mathlib.Data.FinEnum
import CslibFrontier.Languages.Probabilistic.Iteration.Absorbing
import CslibFrontier.Languages.Probabilistic.Iteration.Add
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate

/-!
# Single-Token Execution Engine and Delivery-Isolation Laws for `UC.TypedPush`

This module links a statically wired `TypedSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/Core.lean`) into a closed fuel-bounded `ProbComp`
runtime via `OracleComp.iterate` and Mathlib's `FinEnum` role enumeration, proving sampling-call
budgets, fuel monotonicity and decision stability (via
`CslibFrontier/Languages/Probabilistic/Iteration/Absorbing.lean`), append-only log monotonicity,
multi-step token-wiring reachability and delivery-isolation theorems, and invariance under
per-component state re-encoding (`StateSim`).

```
+-----------------------------------------------------------------------------+
|  TypedPush Runtime Loop (`runFull` / `runFrom`)                             |
+-----------------------------------------------------------------------------+
|  initSystem S  [ordered by `FinEnum Node`]                                  |
|    `-- (e₀ ← S.env.init; vec ← OracleComp.pi (S.comp ∘ equiv.symm).init)   |
|          |                                                                  |
|          v                                                                  |
|  runFrom S fuel (SchedulerState.initial aux) st₀  [= OracleComp.iterate]    |
|    `-- fuel steps of `step S ts st`:                                        |
|          * ts.output.isSome           --> pure (ts, st)                     |
|          * ts.token = .env d          --> S.env.handle d st.env             |
|          * ts.token = .node i input:                                        |
|              - i ∈ ts.halted          --> pure ({token := .env .resume}, st)|
|              - i ∉ ts.halted          --> (S.comp i).handle input (st.node i)|
+-----------------------------------------------------------------------------+
```

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.SystemState`, `SystemState.updateEnv`,
  `SystemState.updateNode`: combined private state of the environment and all components.
* `Cslib.Crypto.Protocols.UC.TypedPush.initSystem`, `step`, `runFrom`, `runFull`, `runTrace`,
  `run`, `exec`: single-token typed push execution engine (`runTrace` returns the internal
  activation trace and optional decision bit; `run` returns the optional decision bit; `exec`
  reads an undecided run `none` as `false`).
* `Cslib.Crypto.Protocols.UC.TypedPush.StateSim`, `StateSim.mapState`, `StateSim.replaceNode`:
  exact per-activation state re-encoding between identically wired systems, including the
  single-component constructor for `TypedSystem.replaceNode`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run`: a `fuel`-step run makes at most
  `t + FinEnum.card Node * t + fuel * t` sampling calls when every component has budget `t`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_some_mono`, `eval_run_none_antitone`,
  `eval_run_some_le_add_none`, `eval_run_eq_of_none_eq_zero`, `eval_exec_eq_of_none_eq_zero`:
  fuel monotonicity, two-fuel truncation upper bound, and decision stability once timeout mass
  vanishes (instantiating `CslibFrontier/Languages/Probabilistic/Iteration/Absorbing.lean`).
* `Cslib.Crypto.Protocols.UC.TypedPush.support_runFrom_monotonicity`: append-only growth of
  `halted`, `trace`, and `wireLog` across arbitrary `fuel` steps.
* `Cslib.Crypto.Protocols.UC.TypedPush.support_runFull_tokenWired`,
  `support_runFull_node_token_not_from_env`, `support_runFull_env_deliver_not_from_node`,
  `support_runFull_node_token_not_from_node`: multi-step token-wiring reachability invariant and
  delivery-isolation safety theorems showing that every delivered token at a reachable state
  originates from a statically wired emission in `wireLog` (never from an unwired sender or
  environment port; one-step delivery liveness is given by `stepEnv_emit`/`stepNode_emit`).
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_runFull_eq_of_stateSim`,
  `eval_runTrace_eq_of_stateSim`, `eval_exec_eq_of_stateSim`: invariance of `runFull`, `runTrace`,
  and `exec` under state re-encoding.

## Interface lemmas

Operational unfolding, pure-initialization, and budget-plumbing helpers: `step_of_output_isSome`,
`step_env`, `step_node_of_mem_halted`, `step_node_of_not_mem_halted`, `runFrom_zero`,
`runFrom_succ`, `runFrom_add`, `runFrom_of_output_isSome`, `runFrom_succ_env`,
`runFrom_succ_node`, `runFrom_succ_env_of_pure`, `runFrom_succ_node_of_pure`,
`runFrom_succ_node_of_mem_halted`, `eval_initSystem_of_pure`, `eval_runFull_of_pure_init`,
`eval_runTrace_of_pure_init`, `eval_run_of_pure_init`, `eval_exec_of_pure_init`,
`eval_run_zero`, `isBounded_comp_replaceNode`, `isQueryBounded_initSystem`, `isQueryBounded_step`,
`isQueryBounded_runFrom`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (JACM pp. 28:23–28:24) and
  §3.3.2, "Deleting ITIs" (JACM p. 28:33): single-token push activation and halted-target skipping.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability
open scoped ENNReal

/-! ### System state and single-token execution -/

section Runtime

variable {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}

/-- Combined private state of the environment and every non-environment component in `S`. -/
structure SystemState (S : TypedSystem envSig nodeSig) : Type where
  /-- Private state of the environment component. -/
  env : S.env.State
  /-- Private state of each non-environment component `i`. -/
  node : (i : Node) → (S.comp i).State

/-- Update only the environment's private state. -/
@[expose] def SystemState.updateEnv {S : TypedSystem envSig nodeSig}
    (st : SystemState S) (e' : S.env.State) : SystemState S :=
  { st with env := e' }

/-- Update only component `i`'s private state. -/
@[expose] def SystemState.updateNode [DecidableEq Node] {S : TypedSystem envSig nodeSig}
    (st : SystemState S) (i : Node) (s' : (S.comp i).State) : SystemState S :=
  { st with node := Function.update st.node i s' }

/-- Eagerly initialize the environment and all components in the order given by `FinEnum Node`. -/
noncomputable def initSystem [FinEnum Node] (S : TypedSystem envSig nodeSig) :
    ProbComp (SystemState S) :=
  let e : Node ≃ Fin (FinEnum.card Node) := FinEnum.equiv
  do
    let e₀ ← S.env.init
    let vec ← OracleComp.pi fun k : Fin (FinEnum.card Node) => (S.comp (e.symm k)).init
    return ⟨e₀, fun i =>
      cast (congrArg (fun j => (S.comp j).State) (e.symm_apply_apply i)) (vec (e i))⟩

variable [DecidableEq Node]

/-- One scheduler step of a typed push system `S`: a decided run is a no-op, a halted target skips
its handler and resumes `Z`, and otherwise the unique token holder runs one activation. -/
def step (S : TypedSystem envSig nodeSig) (ts : SchedulerState envSig nodeSig)
    (st : SystemState S) : ProbComp (SchedulerState envSig nodeSig × SystemState S) :=
  match ts.output with
  | some _ => pure (ts, st)
  | none =>
    match ts.token with
    | .env d => do
      let x ← S.env.handle d st.env
      return (ts.stepEnv S.wiring x.1, st.updateEnv x.2)
    | .node i input =>
      if i ∈ ts.halted then pure ({ ts with token := .env .resume }, st)
      else do
        let x ← (S.comp i).handle input (st.node i)
        return (ts.stepNode S.wiring i x.1, st.updateNode i x.2)

/-- Execute `fuel` scheduler steps of `S` from scheduler state `ts` and system state `st` via
`OracleComp.iterate`. -/
noncomputable def runFrom (S : TypedSystem envSig nodeSig) (fuel : ℕ)
    (ts : SchedulerState envSig nodeSig) (st : SystemState S) :
    ProbComp (SchedulerState envSig nodeSig × SystemState S) :=
  OracleComp.iterate fuel (fun x => step S x.1 x.2) (ts, st)

/-- Run `S` from freshly initialized states for `fuel` steps with auxiliary input `aux`. -/
noncomputable def runFull [FinEnum Node] (S : TypedSystem envSig nodeSig) (aux : List Bool)
    (fuel : ℕ) : ProbComp (SchedulerState envSig nodeSig × SystemState S) := do
  let st₀ ← initSystem S
  runFrom S fuel (SchedulerState.initial aux) st₀

/-- Run `S` for `fuel` steps and project the internal activation trace and optional decision bit. -/
noncomputable def runTrace [FinEnum Node] (S : TypedSystem envSig nodeSig) (aux : List Bool)
    (fuel : ℕ) : ProbComp (List (Option Node) × Option Bool) :=
  (fun x => (x.1.trace, x.1.output)) <$> runFull S aux fuel

/-- Run `S` for `fuel` steps and return the environment's optional decision bit. -/
noncomputable def run [FinEnum Node] (S : TypedSystem envSig nodeSig) (aux : List Bool)
    (fuel : ℕ) : ProbComp (Option Bool) :=
  (fun x => x.1.output) <$> runFull S aux fuel

/-- Run `S` for `fuel` steps and return the Boolean decision bit (`none` read as `false`). -/
noncomputable def exec [FinEnum Node] (S : TypedSystem envSig nodeSig) (aux : List Bool)
    (fuel : ℕ) : ProbComp Bool :=
  (fun r => r.getD false) <$> run S aux fuel

end Runtime

/-! ### Operational unfolding equations -/

section Operational

variable {Node : Type} [DecidableEq Node] {envSig : PortSig} {nodeSig : Node → PortSig}

@[simp] theorem step_of_output_isSome (S : TypedSystem envSig nodeSig)
    {ts : SchedulerState envSig nodeSig} (h : ts.output.isSome) (st : SystemState S) :
    step S ts st = pure (ts, st) := by
  obtain ⟨_, hb⟩ := Option.isSome_iff_exists.mp h
  simp only [step, hb]

@[simp] theorem step_env (S : TypedSystem envSig nodeSig) {ts : SchedulerState envSig nodeSig}
    {d : EnvDelivery envSig} (ho : ts.output = none) (ht : ts.token = .env d) (st : SystemState S) :
    step S ts st =
      (S.env.handle d st.env >>= fun x => pure (ts.stepEnv S.wiring x.1, st.updateEnv x.2)) := by
  simp only [step, ho, ht]

theorem step_node_of_mem_halted (S : TypedSystem envSig nodeSig)
    {ts : SchedulerState envSig nodeSig} {i : Node} {input : PortInput (nodeSig i)}
    (ho : ts.output = none) (ht : ts.token = .node i input) (hh : i ∈ ts.halted)
    (st : SystemState S) :
    step S ts st = pure ({ ts with token := .env .resume }, st) := by
  simp only [step, ho, ht, hh, ↓reduceIte]

theorem step_node_of_not_mem_halted (S : TypedSystem envSig nodeSig)
    {ts : SchedulerState envSig nodeSig} {i : Node} {input : PortInput (nodeSig i)}
    (ho : ts.output = none) (ht : ts.token = .node i input) (hh : i ∉ ts.halted)
    (st : SystemState S) :
    step S ts st =
      ((S.comp i).handle input (st.node i) >>= fun x =>
        pure (ts.stepNode S.wiring i x.1, st.updateNode i x.2)) := by
  simp only [step, ho, ht, hh, ↓reduceIte]

@[simp] theorem runFrom_zero (S : TypedSystem envSig nodeSig) (ts : SchedulerState envSig nodeSig)
    (st : SystemState S) : runFrom S 0 ts st = pure (ts, st) := by
  rw [runFrom, OracleComp.iterate_zero]

theorem runFrom_succ (S : TypedSystem envSig nodeSig) (fuel : ℕ)
    (ts : SchedulerState envSig nodeSig) (st : SystemState S) :
    runFrom S (fuel + 1) ts st = (step S ts st >>= fun x => runFrom S fuel x.1 x.2) :=
  OracleComp.iterate_succ_bind fuel (fun x => step S x.1 x.2) (ts, st)

/-- Splitting a `(fuel₁ + fuel₂)`-step run executes `fuel₁` steps and resumes for `fuel₂` steps. -/
theorem runFrom_add (S : TypedSystem envSig nodeSig) (fuel₁ fuel₂ : ℕ)
    (ts : SchedulerState envSig nodeSig) (st : SystemState S) :
    runFrom S (fuel₁ + fuel₂) ts st =
      (runFrom S fuel₁ ts st >>= fun x => runFrom S fuel₂ x.1 x.2) :=
  OracleComp.iterate_add fuel₁ fuel₂ (fun x => step S x.1 x.2) (ts, st)

/-- Once `ts.output.isSome`, any remaining steps are no-ops. -/
theorem runFrom_of_output_isSome (S : TypedSystem envSig nodeSig) (fuel : ℕ)
    {ts : SchedulerState envSig nodeSig} (h : ts.output.isSome) (st : SystemState S) :
    runFrom S fuel ts st = pure (ts, st) :=
  OracleComp.iterate_eq_pure fuel (fun x => step S x.1 x.2) (ts, st)
    (step_of_output_isSome S h st)

/-- General environment activation step inside `runFrom` (supports probabilistic handlers). -/
theorem runFrom_succ_env (S : TypedSystem envSig nodeSig) (fuel : ℕ)
    {ts : SchedulerState envSig nodeSig} {d : EnvDelivery envSig}
    (ho : ts.output = none) (ht : ts.token = .env d) (st : SystemState S) :
    runFrom S (fuel + 1) ts st =
      (S.env.handle d st.env >>= fun x =>
        runFrom S fuel (ts.stepEnv S.wiring x.1) (st.updateEnv x.2)) := by
  rw [runFrom_succ, step_env S ho ht, bind_assoc]
  exact bind_congr fun _ => pure_bind _ _

/-- General live-component activation step inside `runFrom` (supports probabilistic handlers). -/
theorem runFrom_succ_node (S : TypedSystem envSig nodeSig) (fuel : ℕ)
    {ts : SchedulerState envSig nodeSig} {i : Node} {input : PortInput (nodeSig i)}
    (ho : ts.output = none) (ht : ts.token = .node i input) (hh : i ∉ ts.halted)
    (st : SystemState S) :
    runFrom S (fuel + 1) ts st =
      ((S.comp i).handle input (st.node i) >>= fun x =>
        runFrom S fuel (ts.stepNode S.wiring i x.1) (st.updateNode i x.2)) := by
  rw [runFrom_succ, step_node_of_not_mem_halted S ho ht hh, bind_assoc]
  exact bind_congr fun _ => pure_bind _ _

/-- Deterministic environment activation step inside `runFrom`. -/
theorem runFrom_succ_env_of_pure (S : TypedSystem envSig nodeSig) (fuel : ℕ)
    {ts : SchedulerState envSig nodeSig} {d : EnvDelivery envSig} {st : SystemState S}
    {out : EnvOutcome envSig} {e' : S.env.State}
    (ho : ts.output = none) (ht : ts.token = .env d)
    (h : S.env.handle d st.env = pure (out, e')) :
    runFrom S (fuel + 1) ts st =
      runFrom S fuel (ts.stepEnv S.wiring out) (st.updateEnv e') := by
  rw [runFrom_succ_env S fuel ho ht, h, pure_bind]

/-- Deterministic live-component activation step inside `runFrom`. -/
theorem runFrom_succ_node_of_pure (S : TypedSystem envSig nodeSig) (fuel : ℕ)
    {ts : SchedulerState envSig nodeSig} {i : Node} {input : PortInput (nodeSig i)}
    {st : SystemState S} {out : PushOutcome (nodeSig i)} {s' : (S.comp i).State}
    (ho : ts.output = none) (ht : ts.token = .node i input) (hh : i ∉ ts.halted)
    (h : (S.comp i).handle input (st.node i) = pure (out, s')) :
    runFrom S (fuel + 1) ts st =
      runFrom S fuel (ts.stepNode S.wiring i out) (st.updateNode i s') := by
  rw [runFrom_succ_node S fuel ho ht hh, h, pure_bind]

/-- Halted-component step inside `runFrom`: skips the component and resumes the environment. -/
theorem runFrom_succ_node_of_mem_halted (S : TypedSystem envSig nodeSig) (fuel : ℕ)
    {ts : SchedulerState envSig nodeSig} {i : Node} {input : PortInput (nodeSig i)}
    (ho : ts.output = none) (ht : ts.token = .node i input) (hh : i ∈ ts.halted)
    (st : SystemState S) :
    runFrom S (fuel + 1) ts st = runFrom S fuel { ts with token := .env .resume } st := by
  rw [runFrom_succ, step_node_of_mem_halted S ho ht hh, pure_bind]

end Operational

/-! ### Pure initialization and zero-fuel evaluation -/

section PureInit

variable {Node : Type} [FinEnum Node] {envSig : PortSig} {nodeSig : Node → PortSig}

private theorem cast_dep_apply {α : Type} {β : α → Type} (f : (a : α) → β a)
    {a b : α} (h : a = b) : cast (congrArg β h) (f a) = f b := by
  cases h; rfl

private theorem cast_dep_comm {α : Type} {β₁ β₂ : α → Type}
    (f : (a : α) → β₁ a → β₂ a) {a b : α} (h : a = b) (x : β₁ a) :
    cast (congrArg β₂ h) (f a x) = f b (cast (congrArg β₁ h) x) := by
  cases h; rfl

/-- Deterministic component initializers collapse `initSystem` to `PMF.pure st₀`. -/
theorem eval_initSystem_of_pure (S : TypedSystem envSig nodeSig)
    (st₀ : SystemState S) (hEnv : S.env.init = pure st₀.env)
    (hNode : ∀ i : Node, (S.comp i).init = pure (st₀.node i)) :
    (initSystem S).eval = PMF.pure st₀ := by
  let e : Node ≃ Fin (FinEnum.card Node) := FinEnum.equiv
  simp only [initSystem, ProbComp.eval_bind, hEnv, ProbComp.eval_pure, PMF.pure_bind]
  have hpi : ProbComp.eval (OracleComp.pi fun k : Fin (FinEnum.card Node) =>
        (S.comp (e.symm k)).init) =
      PMF.pure (fun k : Fin (FinEnum.card Node) => st₀.node (e.symm k)) :=
    (ProbComp.eval_pi_congr fun k => by rw [hNode (e.symm k)]).trans
      (ProbComp.eval_pi_pure fun k => st₀.node (e.symm k))
  rw [hpi, PMF.pure_bind]
  cases st₀ with
  | mk e₀ n₀ =>
    exact congrArg PMF.pure (congrArg (SystemState.mk e₀) (funext fun i =>
      cast_dep_apply n₀ (e.symm_apply_apply i)))

variable [DecidableEq Node]

/-- Deterministic initialization simplifies `runFull` directly to `runFrom` from `st₀`. -/
theorem eval_runFull_of_pure_init (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) (st₀ : SystemState S)
    (hEnv : S.env.init = pure st₀.env) (hNode : ∀ i : Node, (S.comp i).init = pure (st₀.node i)) :
    (runFull S aux fuel).eval = (runFrom S fuel (SchedulerState.initial aux) st₀).eval := by
  simp only [runFull, ProbComp.eval_bind, eval_initSystem_of_pure S st₀ hEnv hNode, PMF.pure_bind]

/-- Deterministic initialization simplifies `runTrace` to projecting `runFrom` from `st₀`. -/
theorem eval_runTrace_of_pure_init (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) (st₀ : SystemState S)
    (hEnv : S.env.init = pure st₀.env) (hNode : ∀ i : Node, (S.comp i).init = pure (st₀.node i)) :
    (runTrace S aux fuel).eval =
      ((runFrom S fuel (SchedulerState.initial aux) st₀).eval).map
        fun x => (x.1.trace, x.1.output) := by
  simp only [runTrace, ProbComp.eval_map, eval_runFull_of_pure_init S aux fuel st₀ hEnv hNode]

/-- Deterministic initialization simplifies `run` to projecting `runFrom` from `st₀`. -/
theorem eval_run_of_pure_init (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) (st₀ : SystemState S)
    (hEnv : S.env.init = pure st₀.env) (hNode : ∀ i : Node, (S.comp i).init = pure (st₀.node i)) :
    (run S aux fuel).eval =
      ((runFrom S fuel (SchedulerState.initial aux) st₀).eval).map fun x => x.1.output := by
  simp only [run, ProbComp.eval_map, eval_runFull_of_pure_init S aux fuel st₀ hEnv hNode]

/-- Deterministic initialization simplifies `exec` to projecting `runFrom` from `st₀`. -/
theorem eval_exec_of_pure_init (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) (st₀ : SystemState S)
    (hEnv : S.env.init = pure st₀.env) (hNode : ∀ i : Node, (S.comp i).init = pure (st₀.node i)) :
    (exec S aux fuel).eval =
      ((runFrom S fuel (SchedulerState.initial aux) st₀).eval).map
        fun x => x.1.output.getD false := by
  rw [exec, ProbComp.eval_map, eval_run_of_pure_init S aux fuel st₀ hEnv hNode, PMF.map_comp]
  rfl

/-- A zero-fuel run evaluates to `PMF.pure none`. -/
theorem eval_run_zero (S : TypedSystem envSig nodeSig) (aux : List Bool) :
    (run S aux 0).eval = PMF.pure none := by
  simp only [run, runFull, runFrom_zero, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, SchedulerState.initial]
  exact PMF.bind_const _ _

end PureInit

/-! ### Sampling-call budgets -/

section QueryBudgets

variable {Node : Type} [DecidableEq Node] {envSig : PortSig} {nodeSig : Node → PortSig}

/-- Replacing one component with a `t`-bounded component preserves the per-node budget `t`. -/
theorem isBounded_comp_replaceNode (S : TypedSystem envSig nodeSig) (target : Node)
    (replacement : PushComponent (nodeSig target)) {t : ℕ}
    (hNode : ∀ i, (S.comp i).IsBounded t) (hRep : replacement.IsBounded t) :
    ∀ i, ((S.replaceNode target replacement).comp i).IsBounded t := by
  intro i
  by_cases hi : i = target
  · subst hi; simpa only [TypedSystem.replaceNode_self] using hRep
  · simpa only [TypedSystem.replaceNode_ne S hi] using hNode i

set_option linter.unusedSectionVars false in
set_option linter.unusedDecidableInType false in
/-- Initializing `S` makes at most `t + FinEnum.card Node * t` sampling calls when every component
has budget `t`. -/
@[nolint unusedArguments]
theorem isQueryBounded_initSystem [FinEnum Node] (S : TypedSystem envSig nodeSig) {t : ℕ}
    (hEnv : S.env.IsBounded t) (hNode : ∀ i, (S.comp i).IsBounded t) :
    (initSystem S).IsQueryBounded (t + FinEnum.card Node * t) := by
  unfold initSystem
  dsimp only
  refine hEnv.1.bind fun _ => ?_
  simpa only [Nat.add_zero] using
    (OracleComp.isCostBounded_pi fun k =>
      (hNode ((FinEnum.equiv (α := Node)).symm k)).1).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0

/-- One scheduler step activates at most one component and makes at most `t` sampling calls. -/
theorem isQueryBounded_step (S : TypedSystem envSig nodeSig) {t : ℕ}
    (hEnv : S.env.IsBounded t) (hNode : ∀ i, (S.comp i).IsBounded t)
    (ts : SchedulerState envSig nodeSig) (st : SystemState S) :
    (step S ts st).IsQueryBounded t := by
  unfold step
  cases ts.output with
  | some _ => exact OracleComp.IsCostBounded.pure _ t
  | none =>
    cases ts.token with
    | env d =>
      simpa only [Nat.add_zero] using
        (hEnv.2 d st.env).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    | node i input =>
      dsimp only
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ t
      · simpa only [Nat.add_zero] using
          ((hNode i).2 input (st.node i)).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Executing `fuel` scheduler steps makes at most `fuel * t` sampling calls. -/
theorem isQueryBounded_runFrom (S : TypedSystem envSig nodeSig) {t : ℕ}
    (hEnv : S.env.IsBounded t) (hNode : ∀ i, (S.comp i).IsBounded t)
    (fuel : ℕ) (ts : SchedulerState envSig nodeSig) (st : SystemState S) :
    (runFrom S fuel ts st).IsQueryBounded (fuel * t) :=
  OracleComp.IsCostBounded.iterate (step := fun x => step S x.1 x.2)
    (fun x => isQueryBounded_step S hEnv hNode x.1 x.2) fuel (ts, st)

/-- A `fuel`-step typed push run makes at most `t + FinEnum.card Node * t + fuel * t` sampling
calls. -/
theorem isQueryBounded_run [FinEnum Node] (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) {t : ℕ}
    (hEnv : S.env.IsBounded t) (hNode : ∀ i, (S.comp i).IsBounded t) :
    (run S aux fuel).IsQueryBounded (t + FinEnum.card Node * t + fuel * t) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((isQueryBounded_initSystem S hEnv hNode).bind fun st₀ =>
      isQueryBounded_runFrom S hEnv hNode fuel (SchedulerState.initial aux) st₀)

end QueryBudgets

/-! ### Fuel monotonicity and decision stability -/

section FuelProperties

variable {Node : Type} [DecidableEq Node] [FinEnum Node]
  {envSig : PortSig} {nodeSig : Node → PortSig}

private theorem runFull_eq_bind_iterate (S : TypedSystem envSig nodeSig) (aux : List Bool)
    (fuel : ℕ) :
    runFull S aux fuel =
      (((SchedulerState.initial aux, ·) <$> initSystem S) >>=
        OracleComp.iterate fuel (fun x => step S x.1 x.2)) := by
  simp only [runFull, runFrom, bind_map_left]

omit [FinEnum Node] in
private theorem step_absorb (S : TypedSystem envSig nodeSig)
    (x : SchedulerState envSig nodeSig × SystemState S) (b : Bool) (hx : x.1.output = some b) :
    step S x.1 x.2 = pure x :=
  step_of_output_isSome S (by simp only [hx, Option.isSome_some]) x.2

/-- Fuel monotonicity: increasing `fuel` never decreases the probability of deciding `some b`. -/
theorem eval_run_some_mono (S : TypedSystem envSig nodeSig) (aux : List Bool)
    {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) (b : Bool) :
    (run S aux fuel₁).eval (some b) ≤ (run S aux fuel₂).eval (some b) := by
  simp only [run, runFull_eq_bind_iterate]
  exact ProbComp.eval_iterate_some_mono (step_absorb S) _ h b

/-- Timeout antitonicity: increasing `fuel` never increases the probability of `none`. -/
theorem eval_run_none_antitone (S : TypedSystem envSig nodeSig) (aux : List Bool)
    {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) :
    (run S aux fuel₂).eval none ≤ (run S aux fuel₁).eval none := by
  simp only [run, runFull_eq_bind_iterate]
  exact ProbComp.eval_iterate_none_antitone (step_absorb S) _ h

/-- Extra fuel shifts at most the earlier timeout mass `(run ... fuel₁).eval none` into `some b`. -/
theorem eval_run_some_le_add_none (S : TypedSystem envSig nodeSig) (aux : List Bool)
    {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) (b : Bool) :
    (run S aux fuel₂).eval (some b) ≤
      (run S aux fuel₁).eval (some b) + (run S aux fuel₁).eval none := by
  simp only [run, runFull_eq_bind_iterate]
  exact ProbComp.eval_iterate_some_le_add_none (step_absorb S) _ h b

/-- Decision stability for `run`: if `(run S aux fuel₀).eval none = 0`, the distribution is
invariant for all `fuel ≥ fuel₀`. -/
theorem eval_run_eq_of_none_eq_zero (S : TypedSystem envSig nodeSig) (aux : List Bool)
    {fuel₀ fuel : ℕ} (hzero : (run S aux fuel₀).eval none = 0) (hle : fuel₀ ≤ fuel) :
    (run S aux fuel).eval = (run S aux fuel₀).eval := by
  simp only [run, runFull_eq_bind_iterate] at hzero ⊢
  exact ProbComp.eval_iterate_eq_of_none_eq_zero (step_absorb S) _ hzero hle

/-- Decision stability for `exec`: if `(run S aux fuel₀).eval none = 0`, the Boolean output
distribution is invariant for all `fuel ≥ fuel₀`. -/
theorem eval_exec_eq_of_none_eq_zero (S : TypedSystem envSig nodeSig) (aux : List Bool)
    {fuel₀ fuel : ℕ} (hzero : (run S aux fuel₀).eval none = 0) (hle : fuel₀ ≤ fuel) :
    (exec S aux fuel).eval = (exec S aux fuel₀).eval := by
  simp only [exec, ProbComp.eval_map, eval_run_eq_of_none_eq_zero S aux hzero hle]

end FuelProperties

/-! ### Multi-step monotonicity and delivery-isolation invariants -/

section DeliveryIsolation

variable {Node : Type} [DecidableEq Node] {envSig : PortSig} {nodeSig : Node → PortSig}

private theorem support_step_cases (S : TypedSystem envSig nodeSig)
    {ts ts' : SchedulerState envSig nodeSig} {st st' : SystemState S}
    (hmem : (ts', st') ∈ (step S ts st).eval.support) :
    (ts' = ts ∧ st' = st) ∨
      (∃ d out e', ts.output = none ∧ ts.token = .env d ∧
        (out, e') ∈ (S.env.handle d st.env).eval.support ∧
        ts' = ts.stepEnv S.wiring out ∧ st' = st.updateEnv e') ∨
      (∃ i input, ts.output = none ∧ ts.token = .node i input ∧ i ∈ ts.halted ∧
        ts' = { ts with token := .env .resume } ∧ st' = st) ∨
      (∃ i input out s', ts.output = none ∧ ts.token = .node i input ∧ i ∉ ts.halted ∧
        (out, s') ∈ ((S.comp i).handle input (st.node i)).eval.support ∧
        ts' = ts.stepNode S.wiring i out ∧ st' = st.updateNode i s') := by
  unfold step at hmem
  cases ho : ts.output with
  | some _ =>
    simp only [ho, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact Or.inl hmem
  | none =>
    simp only [ho] at hmem
    cases ht : ts.token with
    | env d =>
      simp only [ht, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨⟨out, e'⟩, hsup, hts, hst⟩
      exact Or.inr (Or.inl ⟨d, out, e', rfl, rfl, hsup, hts, hst⟩)
    | node i input =>
      simp only [ht] at hmem
      by_cases hh : i ∈ ts.halted
      · simp only [hh, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        exact Or.inr (Or.inr (Or.inl ⟨i, input, rfl, rfl, hh, hmem.1, hmem.2⟩))
      · simp only [hh, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨out, s'⟩, hsup, hts, hst⟩
        exact Or.inr (Or.inr (Or.inr ⟨i, input, out, s', rfl, rfl, hh, hsup, hts, hst⟩))

/-- Multi-step monotonicity: over any `fuel` steps, `halted` only grows while `trace` and
`wireLog` are extended strictly by appending. -/
theorem support_runFrom_monotonicity (S : TypedSystem envSig nodeSig) (fuel : ℕ)
    {ts ts' : SchedulerState envSig nodeSig} {st st' : SystemState S}
    (hmem : (ts', st') ∈ (runFrom S fuel ts st).eval.support) :
    ts.halted ⊆ ts'.halted ∧ ts.trace <+: ts'.trace ∧ ts.wireLog <+: ts'.wireLog :=
  ProbComp.iterate_invariant fuel (fun x => step S x.1 x.2) (ts, st)
    (fun _ x => ts.halted ⊆ x.1.halted ∧ ts.trace <+: x.1.trace ∧ ts.wireLog <+: x.1.wireLog)
    ⟨Finset.Subset.refl _, List.prefix_rfl, List.prefix_rfl⟩
    (fun _ _ ⟨ts₁, st₁⟩ ⟨hh1, ht1, hw1⟩ ⟨ts₂, st₂⟩ hstep => by
      rcases support_step_cases S hstep with
        ⟨rfl, -⟩ | ⟨_, out, _, -, -, -, rfl, -⟩ | ⟨_, _, -, -, -, rfl, -⟩ |
        ⟨i, _, out, _, -, -, -, -, rfl, -⟩
      · exact ⟨hh1, ht1, hw1⟩
      · exact ⟨hh1.trans (ts₁.halted_subset_stepEnv S.wiring out),
          ht1.trans (ts₁.trace_prefix_stepEnv S.wiring out),
          hw1.trans (ts₁.wireLog_prefix_stepEnv S.wiring out)⟩
      · exact ⟨hh1, ht1, hw1⟩
      · exact ⟨hh1.trans (ts₁.halted_subset_stepNode S.wiring i out),
          ht1.trans (ts₁.trace_prefix_stepNode S.wiring i out),
          hw1.trans (ts₁.wireLog_prefix_stepNode S.wiring i out)⟩)
    (ts', st') hmem

/-- **Multi-step token-wiring reachability invariant**: at every reachable state of `runFull`,
the unique active token is either the initial `start aux`, a `resume` returned to the environment,
or the exact `ActiveToken` produced by routing the most recent emission in `ts.wireLog` through
`S.wiring`. -/
theorem support_runFull_tokenWired [FinEnum Node] (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ)
    {ts : SchedulerState envSig nodeSig} {st : SystemState S}
    (hmem : (ts, st) ∈ (runFull S aux fuel).eval.support) :
    ts.TokenWired S.wiring aux := by
  simp only [runFull, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨st₀, -, hrun⟩
  refine ProbComp.iterate_invariant fuel (fun x => step S x.1 x.2)
    (SchedulerState.initial aux, st₀) (fun _ x => x.1.TokenWired S.wiring aux)
    (Or.inl rfl) (fun _ _ ⟨ts₁, st₁⟩ hInv ⟨ts₂, st₂⟩ hstep => ?_) (ts, st) hrun
  rcases support_step_cases S hstep with
    ⟨rfl, -⟩ | ⟨_, out, _, -, -, -, rfl, -⟩ | ⟨_, _, -, -, -, rfl, -⟩ |
    ⟨i, _, out, _, -, -, -, -, rfl, -⟩
  · exact hInv
  · cases out with
    | emit p msg =>
      refine Or.inr (Or.inr ⟨.fromEnv p msg, ?_, rfl⟩)
      simp only [SchedulerState.stepEnv_emit,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []), List.getLast?_singleton]
    | decide _ =>
      simpa only [SchedulerState.TokenWired, SchedulerState.stepEnv_decide] using hInv
  · exact Or.inr (Or.inl rfl)
  · cases out with
    | emit p msg =>
      refine Or.inr (Or.inr ⟨.fromNode i p msg, ?_, rfl⟩)
      simp only [SchedulerState.stepNode_emit,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []), List.getLast?_singleton]
    | yield => exact Or.inr (Or.inl rfl)
    | halt => exact Or.inr (Or.inl rfl)

omit [DecidableEq Node] in
private theorem exists_wire_of_tokenWired {W : Wiring envSig nodeSig} {aux : List Bool}
    {ts : SchedulerState envSig nodeSig} (hw : ts.TokenWired W aux)
    (hns : ts.token ≠ .env (.start aux)) (hnr : ts.token ≠ .env .resume) :
    ∃ e, ts.wireLog.getLast? = some e ∧ ts.token = e.toToken W := by
  rcases hw with h | h | h
  · exact absurd h hns
  · exact absurd h hnr
  · exact h

/-- **Multi-step port capability isolation**: if no environment output port is wired to `(dst, q)`,
then whenever `(dst, q)` holds the active token at any reachable state of `runFull` (for any
environment `S.env`), the most recent emission in `wireLog` routed to that token came from a
non-environment component (`e.sender ≠ none`), never from `Z`. -/
theorem support_runFull_node_token_not_from_env [FinEnum Node] (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) (dst : Node) (q : (nodeSig dst).InPort)
    (m : (nodeSig dst).inMsg q)
    (hNoPort : ∀ p : envSig.OutPort, ¬ (S.wiring.fromEnv p).HitsNodePort dst q)
    {ts : SchedulerState envSig nodeSig} {st : SystemState S}
    (hmem : (ts, st) ∈ (runFull S aux fuel).eval.support)
    (htok : ts.token = .node dst ⟨q, m⟩) :
    ∃ e, ts.wireLog.getLast? = some e ∧ ts.token = e.toToken S.wiring ∧ e.sender ≠ none := by
  obtain ⟨e, hlast, hetok⟩ := exists_wire_of_tokenWired (support_runFull_tokenWired S aux fuel hmem)
    (by rw [htok]; intro h; cases h) (by rw [htok]; intro h; cases h)
  refine ⟨e, hlast, hetok, ?_⟩
  cases e with
  | fromEnv p msg =>
    have hne := S.wiring.no_env_emit_to_port dst q hNoPort ts p msg m
    rw [SchedulerState.stepEnv_emit] at hne
    exact absurd (hetok.symm.trans htok) hne
  | fromNode _ _ _ => simp only [TraceEntry.sender, ne_eq, reduceCtorEq, not_false_eq_true]

omit [DecidableEq Node] in
private theorem exists_wire_sender_ne_of_owner {W : Wiring envSig nodeSig} {aux : List Bool}
    {ts : SchedulerState envSig nodeSig} (hw : ts.TokenWired W aux) (i : Node)
    (hns : ts.token ≠ .env (.start aux)) (hnr : ts.token ≠ .env .resume)
    (hNo : ∀ p (msg : (nodeSig i).outMsg p),
      (ActiveToken.ofDest (W.fromNode i p) msg).owner ≠ ts.token.owner) :
    ∃ e, ts.wireLog.getLast? = some e ∧ ts.token = e.toToken W ∧ e.sender ≠ some i := by
  obtain ⟨e, hlast, hetok⟩ := exists_wire_of_tokenWired hw hns hnr
  refine ⟨e, hlast, hetok, ?_⟩
  cases e with
  | fromEnv _ _ => simp only [TraceEntry.sender, ne_eq, reduceCtorEq, not_false_eq_true]
  | fromNode src p msg =>
    intro hs
    simp only [TraceEntry.sender, Option.some.injEq] at hs
    subst hs
    exact hNo p msg (congrArg ActiveToken.owner hetok.symm)

/-- **Multi-step `Z`-delivery isolation**: if no output port of component `i` is wired to the
environment, then whenever the environment holds a delivered message `.env (.deliver x)` at any
reachable state of `runFull`, the most recent emission routed to that delivery was not sent by `i`.
(Control can still return to `Z` via `.env .resume` on `yield`, `halt`, or a halted target.) -/
theorem support_runFull_env_deliver_not_from_node [FinEnum Node] (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) (i : Node) (x : PortInput envSig)
    (hNoEnv : ∀ p : (nodeSig i).OutPort, (S.wiring.fromNode i p).isEnv = false)
    {ts : SchedulerState envSig nodeSig} {st : SystemState S}
    (hmem : (ts, st) ∈ (runFull S aux fuel).eval.support)
    (htok : ts.token = .env (.deliver x)) :
    ∃ e, ts.wireLog.getLast? = some e ∧ ts.token = e.toToken S.wiring ∧ e.sender ≠ some i :=
  exists_wire_sender_ne_of_owner (support_runFull_tokenWired S aux fuel hmem) i
    (by rw [htok]; intro h; cases h) (by rw [htok]; intro h; cases h)
    (fun p msg => by
      rw [htok]
      simpa only [SchedulerState.stepNode_emit, ActiveToken.owner] using
        S.wiring.no_emit_to_env i hNoEnv ts p msg)

/-- **Multi-step helper encapsulation**: if no output port of component `i` is wired to component
`j`, then whenever `j` holds the active token `.node j input` at any reachable state of `runFull`,
the most recent emission routed to that token was not sent by `i`. -/
theorem support_runFull_node_token_not_from_node [FinEnum Node] (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) (i j : Node) (input : PortInput (nodeSig j))
    (hNoEdge : ∀ p : (nodeSig i).OutPort, (S.wiring.fromNode i p).targetNode ≠ some j)
    {ts : SchedulerState envSig nodeSig} {st : SystemState S}
    (hmem : (ts, st) ∈ (runFull S aux fuel).eval.support)
    (htok : ts.token = .node j input) :
    ∃ e, ts.wireLog.getLast? = some e ∧ ts.token = e.toToken S.wiring ∧ e.sender ≠ some i :=
  exists_wire_sender_ne_of_owner (support_runFull_tokenWired S aux fuel hmem) i
    (by rw [htok]; intro h; cases h) (by rw [htok]; intro h; cases h)
    (fun p msg => by
      rw [htok]
      simpa only [SchedulerState.stepNode_emit, ActiveToken.owner] using
        S.wiring.no_emit_to_node i j hNoEdge ts p msg)

end DeliveryIsolation

/-! ### State re-encoding invariance -/

section StateSimulation

variable {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}

/-- Exact per-activation state re-encoding between identically wired systems `S₁` and `S₂`:
componentwise state maps commuting in law with every initializer and handler. -/
structure StateSim (S₁ S₂ : TypedSystem envSig nodeSig) : Type where
  /-- Both systems share the same static wiring. -/
  wiring_eq : S₁.wiring = S₂.wiring
  /-- State map on the environment component. -/
  mapEnv : S₁.env.State → S₂.env.State
  /-- State map on each non-environment component `i`. -/
  mapNode : (i : Node) → (S₁.comp i).State → (S₂.comp i).State
  /-- Environment initializer commutation. -/
  env_init : S₂.env.init.eval = S₁.env.init.eval.map mapEnv
  /-- Environment handler commutation. -/
  env_handle : ∀ d e,
    (S₂.env.handle d (mapEnv e)).eval = (S₁.env.handle d e).eval.map (Prod.map id mapEnv)
  /-- Component initializer commutation. -/
  node_init : ∀ i, (S₂.comp i).init.eval = (S₁.comp i).init.eval.map (mapNode i)
  /-- Component handler commutation. -/
  node_handle : ∀ i input s,
    ((S₂.comp i).handle input (mapNode i s)).eval =
      ((S₁.comp i).handle input s).eval.map (Prod.map id (mapNode i))

/-- Lift a `StateSim` coordinatewise to `SystemState`. -/
def StateSim.mapState {S₁ S₂ : TypedSystem envSig nodeSig} (sim : StateSim S₁ S₂)
    (st : SystemState S₁) : SystemState S₂ where
  env := sim.mapEnv st.env
  node i := sim.mapNode i (st.node i)

variable [DecidableEq Node]

private theorem comp_init_eval_congr {sig : PortSig} {c₁ c₂ : PushComponent sig}
    (hc : c₁ = c₂) :
    c₁.init.eval = c₂.init.eval.map (cast (congrArg PushComponent.State hc.symm)) := by
  subst hc
  exact (PMF.map_id _).symm

private theorem comp_handle_eval_congr {sig : PortSig} {c₁ c₂ : PushComponent sig}
    (hc : c₁ = c₂) (input : PortInput sig) (s : c₂.State) :
    (c₁.handle input (cast (congrArg PushComponent.State hc.symm) s)).eval =
      (c₂.handle input s).eval.map
        (Prod.map id (cast (congrArg PushComponent.State hc.symm))) := by
  subst hc
  rw [show Prod.map id (cast (congrArg PushComponent.State rfl)) = id from
    funext fun ⟨_, _⟩ => rfl, PMF.map_id]
  rfl

/-- Construct a `StateSim` from a single-component state re-encoding at `target`, keeping the
environment and every other component unchanged. -/
def StateSim.replaceNode (S : TypedSystem envSig nodeSig) (target : Node)
    (replacement : PushComponent (nodeSig target))
    (f : (S.comp target).State → replacement.State)
    (hInit : replacement.init.eval = (S.comp target).init.eval.map f)
    (hHandle : ∀ input s,
      (replacement.handle input (f s)).eval =
        ((S.comp target).handle input s).eval.map (Prod.map id f)) :
    StateSim S (S.replaceNode target replacement) where
  wiring_eq := rfl
  mapEnv := id
  mapNode i s :=
    if h : i = target then
      cast (by rw [h, TypedSystem.replaceNode_self])
        (f (cast (congrArg (fun j => (S.comp j).State) h) s))
    else
      cast (congrArg PushComponent.State (TypedSystem.replaceNode_ne S h replacement).symm) s
  env_init := (PMF.map_id _).symm
  env_handle := fun _ _ => by
    dsimp only [TypedSystem.replaceNode, id_eq]
    rw [show Prod.map id id = id from funext fun ⟨_, _⟩ => rfl, PMF.map_id]
  node_init := fun i => by
    by_cases h : i = target
    · subst h
      rw [comp_init_eval_congr (TypedSystem.replaceNode_self S i replacement), hInit, PMF.map_comp]
      refine congrArg ((S.comp i).init.eval.map ·) (funext fun s => ?_)
      simp only [Function.comp_apply, ↓reduceDIte, cast_eq]
    · rw [comp_init_eval_congr (TypedSystem.replaceNode_ne S h replacement)]
      refine congrArg ((S.comp i).init.eval.map ·) (funext fun s => ?_)
      simp only [h, ↓reduceDIte]
  node_handle := fun i input s => by
    by_cases h : i = target
    · subst h
      simp only [↓reduceDIte, cast_eq]
      rw [comp_handle_eval_congr (TypedSystem.replaceNode_self S i replacement) input (f s),
        hHandle input s, PMF.map_comp]
      exact congrArg (((S.comp i).handle input s).eval.map ·) (funext fun ⟨_, _⟩ => rfl)
    · simp only [h, ↓reduceDIte]
      exact comp_handle_eval_congr (TypedSystem.replaceNode_ne S h replacement) input s

private theorem updateNode_mapState {S₁ S₂ : TypedSystem envSig nodeSig} (sim : StateSim S₁ S₂)
    (st : SystemState S₁) (i : Node) (s' : (S₁.comp i).State) :
    (sim.mapState st).updateNode i (sim.mapNode i s') = sim.mapState (st.updateNode i s') := by
  cases st with
  | mk e n =>
    refine congrArg (SystemState.mk (sim.mapEnv e)) (funext fun j => ?_)
    by_cases hji : j = i
    · subst hji; simp only [SystemState.updateNode, Function.update_self]
    · simp only [SystemState.updateNode, Function.update_of_ne hji]
      rfl

omit [DecidableEq Node] in
private theorem eval_initSystem_mapState [FinEnum Node] {S₁ S₂ : TypedSystem envSig nodeSig}
    (sim : StateSim S₁ S₂) :
    (initSystem S₂).eval = (initSystem S₁).eval.map sim.mapState := by
  have hpi : ProbComp.eval (OracleComp.pi fun k : Fin (FinEnum.card Node) =>
        (S₂.comp ((FinEnum.equiv (α := Node)).symm k)).init) =
      (ProbComp.eval (OracleComp.pi fun k : Fin (FinEnum.card Node) =>
        (S₁.comp ((FinEnum.equiv (α := Node)).symm k)).init)).map
        (fun vec k => sim.mapNode ((FinEnum.equiv (α := Node)).symm k) (vec k)) := by
    refine (ProbComp.eval_pi_congr fun k => ?_).trans
      (ProbComp.eval_pi_map (fun k => (S₁.comp ((FinEnum.equiv (α := Node)).symm k)).init)
        (fun k => sim.mapNode ((FinEnum.equiv (α := Node)).symm k)))
    rw [sim.node_init ((FinEnum.equiv (α := Node)).symm k), ProbComp.eval_map]
  simp only [initSystem, ProbComp.eval_bind, ProbComp.eval_pure, sim.env_init, hpi, PMF.bind_map,
    PMF.map_bind, PMF.pure_map, Function.comp_def]
  refine congrArg S₁.env.init.eval.bind (funext fun e₁ => ?_)
  refine congrArg (ProbComp.eval _).bind (funext fun vec₁ => ?_)
  exact congrArg PMF.pure (congrArg (SystemState.mk (sim.mapEnv e₁)) (funext fun i =>
    cast_dep_comm sim.mapNode ((FinEnum.equiv (α := Node)).symm_apply_apply i)
      (vec₁ ((FinEnum.equiv (α := Node)) i))))

private theorem eval_step_mapState {S₁ S₂ : TypedSystem envSig nodeSig} (sim : StateSim S₁ S₂)
    (ts : SchedulerState envSig nodeSig) (st : SystemState S₁) :
    (step S₂ ts (sim.mapState st)).eval = (step S₁ ts st).eval.map (Prod.map id sim.mapState) := by
  unfold step
  cases ts.output with
  | some _ => simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
  | none =>
    cases ts.token with
    | env d =>
      simp only [ProbComp.eval_bind, ProbComp.eval_pure]
      have hst : (sim.mapState st).env = sim.mapEnv st.env := rfl
      rw [hst, sim.env_handle d st.env, sim.wiring_eq]
      simp only [PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def, Prod.map_fst,
        Prod.map_snd, id_eq]
      rfl
    | node i input =>
      by_cases hh : i ∈ ts.halted
      · simp only [hh, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
      · simp only [hh, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
        have hst : (sim.mapState st).node i = sim.mapNode i (st.node i) := rfl
        rw [hst, sim.node_handle i input (st.node i), sim.wiring_eq]
        simp only [PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def, Prod.map_fst,
          Prod.map_snd, id_eq]
        refine congrArg ((S₁.comp i).handle input (st.node i)).eval.bind (funext fun x => ?_)
        exact congrArg PMF.pure (congrArg (ts.stepNode S₂.wiring i x.1, ·)
          (updateNode_mapState sim st i x.2))

private theorem eval_runFrom_mapState {S₁ S₂ : TypedSystem envSig nodeSig} (sim : StateSim S₁ S₂)
    (fuel : ℕ) (ts : SchedulerState envSig nodeSig) (st : SystemState S₁) :
    (runFrom S₂ fuel ts (sim.mapState st)).eval =
      (runFrom S₁ fuel ts st).eval.map (Prod.map id sim.mapState) := by
  induction fuel generalizing ts st with
  | zero => simp only [runFrom_zero, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
  | succ fuel ih =>
    simp only [runFrom_succ, ProbComp.eval_bind, eval_step_mapState sim, PMF.bind_map,
      PMF.map_bind, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
    exact congrArg (step S₁ ts st).eval.bind (funext fun x => ih x.1 x.2)

/-- **State re-encoding invariance for `runFull`**: a `StateSim S₁ S₂` induces the exact mapped
final joint distribution for every auxiliary input and fuel bound. -/
theorem eval_runFull_eq_of_stateSim [FinEnum Node] {S₁ S₂ : TypedSystem envSig nodeSig}
    (sim : StateSim S₁ S₂) (aux : List Bool) (fuel : ℕ) :
    (runFull S₂ aux fuel).eval =
      (runFull S₁ aux fuel).eval.map (Prod.map id sim.mapState) := by
  simp only [runFull, ProbComp.eval_bind, eval_initSystem_mapState sim, PMF.bind_map,
    PMF.map_bind, Function.comp_def]
  exact congrArg (initSystem S₁).eval.bind (funext fun st₀ =>
    eval_runFrom_mapState sim fuel (SchedulerState.initial aux) st₀)

/-- State re-encoding invariance preserves the `(trace, output)` distribution. -/
theorem eval_runTrace_eq_of_stateSim [FinEnum Node] {S₁ S₂ : TypedSystem envSig nodeSig}
    (sim : StateSim S₁ S₂) (aux : List Bool) (fuel : ℕ) :
    (runTrace S₂ aux fuel).eval = (runTrace S₁ aux fuel).eval := by
  simp only [runTrace, ProbComp.eval_map, eval_runFull_eq_of_stateSim sim, PMF.map_comp]
  rfl

/-- State re-encoding invariance preserves the final Boolean `exec` distribution. -/
theorem eval_exec_eq_of_stateSim [FinEnum Node] {S₁ S₂ : TypedSystem envSig nodeSig}
    (sim : StateSim S₁ S₂) (aux : List Bool) (fuel : ℕ) :
    (exec S₂ aux fuel).eval = (exec S₁ aux fuel).eval := by
  simp only [exec, run, ProbComp.eval_map, eval_runFull_eq_of_stateSim sim, PMF.map_comp]
  rfl

end StateSimulation

end Cslib.Crypto.Protocols.UC.TypedPush
