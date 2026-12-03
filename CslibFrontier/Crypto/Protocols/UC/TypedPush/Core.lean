/-
Copyright (c) 2026 Peter Rindal, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Mathlib.Data.Finset.Insert

/-!
# Statically Typed Local-Port Push Components and Wiring (Definitions)

This is a definitions module introducing the core interface vocabulary and pure single-token
scheduler transitions for *statically typed local-port push execution* (`UC.TypedPush`), a typed
local-port alternative to the global-addressing and runtime `ControlFunction` push model of
[Canetti2020] (§3.1.2, JACM pp. 28:23–28:24) and this library's untyped `PushSystem`
(`CslibFrontier/Crypto/Protocols/UC/Reactive.lean`,
`CslibFrontier/Crypto/Protocols/UC/PushExecution.lean`).

```
+-----------------------------------------------------------------------------+
|  TypedPush Architecture (Single Token, Local Typed Ports)                   |
+-----------------------------------------------------------------------------+
|                                                                             |
|    +------------------------+              +---------------------------+    |
|    | EnvComponent envSig    |   W.fromEnv  | PushComponent (nodeSig i) |    |
|    | (sole decider of Bool) |------------->| (local InPort / OutPort   |    |
|    |                        |              |  ONLY; no Fin m / no Msg) |    |
|    |  start / deliver /     |<-------------|                           |    |
|    |  resume  --> emit |    |  W.fromNode  |  PortInput --> emit |     |    |
|    |              decide b  |              |                yield |    |    |
|    +------------------------+              |                halt       |    |
|                                            +---------------------------+    |
|                                                         |                   |
|                         W.fromNode (type-checked!)      v                   |
|                                            +---------------------------+    |
|                                            | PushComponent (nodeSig j) |    |
|                                            +---------------------------+    |
+-----------------------------------------------------------------------------+
```

## Design choices and contrast with untyped `PushSystem` and `UC.Machine`

* **Local typed ports only (no global address space, no shared `Msg`)**: each component is written
  solely against its own `PortSig` (`InPort`, `inMsg`, `OutPort`, `outMsg`). It has no `Fin m`
  peer address, no global tape tag, and no access to other components' message types.
* **Direct `ProbComp` handlers instead of `UC.Machine`**: a push component makes no imported
  pull-oracle calls during an activation—all external interaction occurs by returning a typed
  `PushOutcome` or `EnvOutcome` and transferring the token. Storing `handle` directly in `ProbComp`
  therefore avoids the `ProbOracleComp OracleSpec.empty` / `Machine.closeProgram` / `StateT`
  wrapping layer needed by `ReactiveNode` (`CslibFrontier/Crypto/Protocols/UC/Reactive.lean`),
  while `PushComponent.IsBounded` and `EnvComponent.IsBounded` are the closed-`ProbComp`
  counterparts of `Machine.IsBounded` (`CslibFrontier/Crypto/Protocols/UC/Machine.lean`).
* **Static well-typed wiring (no `ControlFunction`, no disallowed-write bounce)**: a static
  `Wiring` assigns each output port to one destination input port carrying the exact same Lean
  message type, with no injectivity requirement—an input port may have zero, one, or multiple
  writers, and a receiver does not observe sender identity unless encoded in its port or payload.
  There is no runtime `ControlFunction` and no refused write. As in `Reactive.lean`, returning
  control to the environment via `EnvDelivery.resume` on `PushOutcome.yield` or `PushOutcome.halt`
  is a library convention, whereas skipping activations of halted non-environment components and
  returning `EnvDelivery.resume` at run time follows [Canetti2020] §3.3.2 ("Deleting ITIs").
* **Role separation & swappable components**: only `EnvComponent envSig` receives `start`/`resume`
  and can `decide (bit : Bool)`. `TypedSystem.replaceNode` swaps one component while keeping `env`,
  `wiring`, and every other component unchanged. Runtime execution and multi-step theorems live in
  `CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean`; follow-up phases (`#8377`) build on this
  vocabulary while keeping the existing untyped `PushSystem` files intact.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.PortSig`, `PortInput`: local typed input and output port
  families.
* `Cslib.Crypto.Protocols.UC.TypedPush.PushOutcome`, `PushComponent`, `PushComponent.ofPure`,
  `PushComponent.stateless`, `PushComponent.IsBounded`: non-environment push components, pure
  constructors, and per-activation sampling-call budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.EnvDelivery`, `EnvOutcome`, `EnvComponent`,
  `EnvComponent.ofPure`, `EnvComponent.stateless`, `EnvComponent.IsBounded`: distinguished
  environment component, pure constructors, and sampling-call budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.WireDest`, `WireDest.isEnv`, `WireDest.targetNode`,
  `WireDest.HitsNodePort`, `Wiring`, `TypedSystem`, `TypedSystem.replaceNode`: static well-typed
  wiring and linked systems.
* `Cslib.Crypto.Protocols.UC.TypedPush.ActiveToken`, `ActiveToken.owner`, `ActiveToken.ofDest`,
  `TraceEntry`, `TraceEntry.sender`, `TraceEntry.toToken`, `SchedulerState`,
  `SchedulerState.initial`, `SchedulerState.stepEnv`, `SchedulerState.stepNode`,
  `SchedulerState.TokenWired`: single-token scheduler state, pure transition table, and reachable
  token-wiring invariant.

## Interface lemmas

All theorems in this module are interface lemmas (budget certificates for pure constructors,
record-update equations, single-step monotonicity, and one-step wiring-table facts); substantive
multi-step execution results live in `CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean`:

* `PushComponent.isBounded_ofPure`, `EnvComponent.isBounded_ofPure`: zero-budget certificates for
  deterministic constructors.
* `TypedSystem.replaceNode_self`, `TypedSystem.replaceNode_ne`, `ActiveToken.owner_ofDest`,
  `ActiveToken.owner_ofDest_eq_none_iff`, `SchedulerState.stepEnv_emit`,
  `SchedulerState.stepEnv_decide`, `SchedulerState.stepNode_emit`, `SchedulerState.stepNode_yield`,
  `SchedulerState.stepNode_halt`: simp equations for system updates and scheduler rows.
* `SchedulerState.halted_subset_stepEnv`, `SchedulerState.halted_subset_stepNode`,
  `SchedulerState.trace_prefix_stepEnv`, `SchedulerState.trace_prefix_stepNode`,
  `SchedulerState.wireLog_prefix_stepEnv`, `SchedulerState.wireLog_prefix_stepNode`: single-step
  monotonicity of `halted`, `trace`, and `wireLog`.
* `Wiring.no_emit_to_env`, `Wiring.no_emit_to_node`, `Wiring.no_env_emit_to_port`: one-step
  routing consequences of missing edges in a static `Wiring` value.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (JACM pp. 28:23–28:24) and
  §3.3.2, "Deleting ITIs" (JACM p. 28:33): single-token push activation and halted-target skipping
  (this module replaces global addressing and runtime control functions with statically typed
  local ports).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

/-! ### Local typed port signatures -/

/-- Local typed port signature of an interactive push component: named local input ports `InPort`
and output ports `OutPort`, each carrying its own message type. A component written against
`PortSig` is oblivious to peer identities, global addressing, and external wiring. -/
structure PortSig : Type 1 where
  /-- Local input port names. -/
  InPort : Type
  /-- Message type expected on each input port. -/
  inMsg : InPort → Type
  /-- Local output port names. -/
  OutPort : Type
  /-- Message type emitted on each output port. -/
  outMsg : OutPort → Type

/-- A typed message arriving on one local input port of `sig`. -/
abbrev PortInput (sig : PortSig) : Type := Sigma sig.inMsg

/-! ### Non-environment components and environment component -/

/-- Outcome of one activation of a non-environment component with port signature `sig`:
emit a typed message on one local output port (transferring the token along the static wire),
yield control back to the environment, or halt permanently (returning control to the environment).
A non-environment component cannot decide the experiment's output bit. -/
inductive PushOutcome (sig : PortSig) : Type where
  /-- Emit `msg` on local output port `port`, routing the token to the statically wired recipient
  (if a wired peer component has halted, the runtime skips it and resumes the environment). -/
  | emit (port : sig.OutPort) (msg : sig.outMsg port)
  /-- End the activation without emitting; control returns to the environment with `resume`. -/
  | yield
  /-- Permanently halt this component and return control to the environment with `resume`. -/
  | halt

/-- A non-environment push component with local port signature `sig`: private state initialized by
a closed probabilistic program `init`, and an activation handler taking a typed `PortInput sig`
and current state to a `PushOutcome sig` and updated state. -/
structure PushComponent (sig : PortSig) : Type 1 where
  /-- Private local state of the component. -/
  State : Type
  /-- Probabilistic initializer for the private state. -/
  init : ProbComp State
  /-- Activation handler on a typed local input and current state. -/
  handle : PortInput sig → State → ProbComp (PushOutcome sig × State)

/-- Construct a deterministic stateful `PushComponent` from an initial state and pure step. -/
@[expose] def PushComponent.ofPure {sig : PortSig} (S : Type) (s₀ : S)
    (step : PortInput sig → S → PushOutcome sig × S) : PushComponent sig where
  State := S
  init := pure s₀
  handle input s := pure (step input s)

/-- Construct a deterministic stateless `PushComponent` from a pure reaction function. -/
@[expose] def PushComponent.stateless {sig : PortSig}
    (step : PortInput sig → PushOutcome sig) : PushComponent sig :=
  PushComponent.ofPure Unit () fun input s => (step input, s)

/-- Sampling-call budget `t` for a `PushComponent`: `init` and every activation make at most `t`
sampling calls on every execution path (closed-`ProbComp` counterpart of `UC.Machine.IsBounded`). -/
@[expose] def PushComponent.IsBounded {sig : PortSig} (C : PushComponent sig) (t : ℕ) : Prop :=
  C.init.IsQueryBounded t ∧ ∀ input s, (C.handle input s).IsQueryBounded t

/-- Every deterministic component constructed with `PushComponent.ofPure` has call budget `0`. -/
theorem PushComponent.isBounded_ofPure {sig : PortSig} (S : Type) (s₀ : S)
    (step : PortInput sig → S → PushOutcome sig × S) :
    (PushComponent.ofPure S s₀ step).IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Delivery activating the distinguished environment component `Z`. -/
inductive EnvDelivery (sig : PortSig) : Type where
  /-- Initial activation carrying auxiliary input `aux`. -/
  | start (aux : List Bool)
  /-- Typed message arriving on one of the environment's local input ports. -/
  | deliver (input : PortInput sig)
  /-- Return of control after a peer yielded, halted, or was targeted while halted. -/
  | resume

/-- Outcome of one activation of the environment component `Z`: emit a typed message on one local
output port, or terminate the execution with a final output bit `decide bit`. -/
inductive EnvOutcome (sig : PortSig) : Type where
  /-- Emit `msg` on local output port `port`, routing the token to the statically wired recipient
  (if a wired peer component has halted, the runtime skips it and resumes the environment). -/
  | emit (port : sig.OutPort) (msg : sig.outMsg port)
  /-- Terminate the execution with output bit `bit`. -/
  | decide (bit : Bool)

/-- The distinguished environment component `Z` with local port signature `sig`: the sole component
that starts the execution, receives `resume`, and decides the final Boolean outcome. -/
structure EnvComponent (sig : PortSig) : Type 1 where
  /-- Private state of the environment. -/
  State : Type
  /-- Probabilistic initializer for the environment's private state. -/
  init : ProbComp State
  /-- Activation handler on an `EnvDelivery sig` and current state. -/
  handle : EnvDelivery sig → State → ProbComp (EnvOutcome sig × State)

/-- Construct a deterministic stateful `EnvComponent` from an initial state and pure step. -/
@[expose] def EnvComponent.ofPure {sig : PortSig} (S : Type) (s₀ : S)
    (step : EnvDelivery sig → S → EnvOutcome sig × S) : EnvComponent sig where
  State := S
  init := pure s₀
  handle d s := pure (step d s)

/-- Construct a deterministic stateless `EnvComponent` from a pure reaction function. -/
@[expose] def EnvComponent.stateless {sig : PortSig}
    (step : EnvDelivery sig → EnvOutcome sig) : EnvComponent sig :=
  EnvComponent.ofPure Unit () fun d s => (step d, s)

/-- Sampling-call budget `t` for an `EnvComponent`: `init` and every activation make at most `t`
sampling calls on every execution path. -/
@[expose] def EnvComponent.IsBounded {sig : PortSig} (Z : EnvComponent sig) (t : ℕ) : Prop :=
  Z.init.IsQueryBounded t ∧ ∀ d s, (Z.handle d s).IsQueryBounded t

/-- Every deterministic environment constructed with `EnvComponent.ofPure` has call budget `0`. -/
theorem EnvComponent.isBounded_ofPure {sig : PortSig} (S : Type) (s₀ : S)
    (step : EnvDelivery sig → S → EnvOutcome sig × S) :
    (EnvComponent.ofPure S s₀ step).IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-! ### Static well-typed wiring and systems -/

/-- A statically typed destination input port expecting messages of type `M`: either an input port
of the environment (`toEnv`) or an input port of a non-environment component `dst` (`toNode`). The
type-equality proof `h` defaults to `rfl` when the source and destination types match directly. -/
inductive WireDest {Node : Type} (envSig : PortSig) (nodeSig : Node → PortSig)
    (M : Type) : Type where
  /-- Route to the environment's input port `port`. -/
  | toEnv (port : envSig.InPort) (h : envSig.inMsg port = M := by rfl)
  /-- Route to component `dst`'s input port `port`. -/
  | toNode (dst : Node) (port : (nodeSig dst).InPort)
      (h : (nodeSig dst).inMsg port = M := by rfl)

namespace WireDest

variable {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig} {M : Type}

/-- Whether this wire destination targets the environment (`true`) or a peer node (`false`). -/
@[expose] def isEnv : WireDest envSig nodeSig M → Bool
  | .toEnv _ _ => true
  | .toNode _ _ _ => false

/-- The destination node (`none` for the environment, `some dst` for component `dst`). -/
@[expose] def targetNode : WireDest envSig nodeSig M → Option Node
  | .toEnv _ _ => none
  | .toNode dst _ _ => some dst

/-- Predicate asserting that a destination wire targets component `dst`'s specific input port
`port`. -/
@[expose] def HitsNodePort (dst : Node) (port : (nodeSig dst).InPort) :
    WireDest envSig nodeSig M → Prop
  | .toEnv _ _ => False
  | .toNode dst' port' _ => ∃ h : dst' = dst, h ▸ port' = port

end WireDest

/-- Static, total, type-preserving wiring between the environment `envSig` and the family of
non-environment components `nodeSig`. Every local output port maps to one statically typed input
port (with no injectivity requirement: an input port may have zero, one, or multiple writers);
there is no runtime `ControlFunction` and no disallowed-write bounce. -/
structure Wiring {Node : Type} (envSig : PortSig) (nodeSig : Node → PortSig) : Type where
  /-- Destination of each environment output port. -/
  fromEnv : (p : envSig.OutPort) → WireDest envSig nodeSig (envSig.outMsg p)
  /-- Destination of each output port of component `i`. -/
  fromNode : (i : Node) → (p : (nodeSig i).OutPort) →
    WireDest envSig nodeSig ((nodeSig i).outMsg p)

/-- A complete typed push system: the environment component, one `PushComponent` per role `i :
Node`, and a static well-typed `Wiring` connecting their local ports. -/
structure TypedSystem {Node : Type} (envSig : PortSig) (nodeSig : Node → PortSig) : Type 1 where
  /-- The distinguished environment component `Z`. -/
  env : EnvComponent envSig
  /-- The component occupying role `i`. -/
  comp : (i : Node) → PushComponent (nodeSig i)
  /-- The static port wiring. -/
  wiring : Wiring envSig nodeSig

/-- Swap the component at a single role `target` for another component `replacement` with the
exact same local port signature, keeping the environment, wiring, and every other component
unchanged. -/
@[expose] def TypedSystem.replaceNode {Node : Type} [DecidableEq Node]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) (target : Node)
    (replacement : PushComponent (nodeSig target)) : TypedSystem envSig nodeSig where
  env := S.env
  comp := Function.update S.comp target replacement
  wiring := S.wiring

@[simp] theorem TypedSystem.replaceNode_self {Node : Type} [DecidableEq Node]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) (target : Node)
    (replacement : PushComponent (nodeSig target)) :
    (S.replaceNode target replacement).comp target = replacement := by
  simp only [TypedSystem.replaceNode, Function.update_self]

@[simp] theorem TypedSystem.replaceNode_ne {Node : Type} [DecidableEq Node]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) {target other : Node} (h : other ≠ target)
    (replacement : PushComponent (nodeSig target)) :
    (S.replaceNode target replacement).comp other = S.comp other := by
  simp only [TypedSystem.replaceNode, Function.update_of_ne h]

/-! ### Single-token scheduler state and pure transition rules -/

/-- The single activation token currently in flight, holding the exact typed delivery for either
the environment (`env`) or one non-environment component (`node`). Token conservation is enforced
by construction: there is always exactly one `ActiveToken`. -/
inductive ActiveToken {Node : Type} (envSig : PortSig) (nodeSig : Node → PortSig) : Type where
  /-- The environment holds the token with delivery `delivery`. -/
  | env (delivery : EnvDelivery envSig)
  /-- Component `target` holds the token with typed local input `input`. -/
  | node (target : Node) (input : PortInput (nodeSig target))

namespace ActiveToken

variable {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}

/-- The owner of the active token (`none` for the environment, `some i` for component `i`). -/
@[expose] def owner : ActiveToken envSig nodeSig → Option Node
  | .env _ => none
  | .node i _ => some i

/-- Construct the next `ActiveToken` from a statically typed wire destination and payload `msg`. -/
@[expose] def ofDest {M : Type} (dest : WireDest envSig nodeSig M) (msg : M) :
    ActiveToken envSig nodeSig :=
  match dest with
  | .toEnv port h => .env (.deliver ⟨port, h.symm ▸ msg⟩)
  | .toNode dst port h => .node dst ⟨port, h.symm ▸ msg⟩

@[simp] theorem owner_ofDest {M : Type} (dest : WireDest envSig nodeSig M) (msg : M) :
    (ofDest dest msg).owner = dest.targetNode := by
  cases dest <;> rfl

/-- `ofDest` targets the environment iff `dest.isEnv = true`. -/
theorem owner_ofDest_eq_none_iff {M : Type} (dest : WireDest envSig nodeSig M) (msg : M) :
    (ofDest dest msg).owner = none ↔ dest.isEnv = true := by
  cases dest <;> simp [ofDest, owner, WireDest.isEnv]

end ActiveToken

/-- One statically typed wire emission recorded in `SchedulerState.wireLog`. -/
inductive TraceEntry {Node : Type} (envSig : PortSig) (nodeSig : Node → PortSig) : Type where
  /-- The environment emitted `msg` on output port `port`. -/
  | fromEnv (port : envSig.OutPort) (msg : envSig.outMsg port)
  /-- Component `src` emitted `msg` on output port `port`. -/
  | fromNode (src : Node) (port : (nodeSig src).OutPort) (msg : (nodeSig src).outMsg port)

namespace TraceEntry

variable {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}

/-- The sender of a logged wire emission (`none` for the environment, `some src` for component
`src`). -/
@[expose] def sender : TraceEntry envSig nodeSig → Option Node
  | .fromEnv _ _ => none
  | .fromNode src _ _ => some src

/-- The `ActiveToken` produced by routing a logged emission through static wiring `W`. -/
@[expose] def toToken (W : Wiring envSig nodeSig) :
    TraceEntry envSig nodeSig → ActiveToken envSig nodeSig
  | .fromEnv p msg => ActiveToken.ofDest (W.fromEnv p) msg
  | .fromNode src p msg => ActiveToken.ofDest (W.fromNode src p) msg

end TraceEntry

/-- Scheduler bookkeeping for a single-token typed push execution: the unique active token, the set
of halted non-environment components, the append-only activation trace (`none` = environment,
`some i` = component `i`), the append-only typed wire log, and the environment's final output bit
once it has decided. -/
structure SchedulerState {Node : Type} (envSig : PortSig) (nodeSig : Node → PortSig) : Type where
  /-- The unique activation token currently in flight. -/
  token : ActiveToken envSig nodeSig
  /-- Non-environment components that have halted. -/
  halted : Finset Node
  /-- Append-only sequence of activated roles (`none` = environment, `some i` = component `i`). -/
  trace : List (Option Node)
  /-- Append-only log of emitted typed wire events. -/
  wireLog : List (TraceEntry envSig nodeSig)
  /-- Final Boolean decision once the environment has executed `EnvOutcome.decide`. -/
  output : Option Bool

namespace SchedulerState

variable {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}

/-- Initial scheduler state with auxiliary input `aux`: the environment holds the token with
`EnvDelivery.start aux`, no component is halted, both logs are empty, and no decision exists. -/
@[expose] def initial (aux : List Bool) : SchedulerState envSig nodeSig where
  token := .env (.start aux)
  halted := ∅
  trace := []
  wireLog := []
  output := none

/-- Pure scheduler transition applying an environment outcome under wiring `W`. -/
@[expose] def stepEnv (W : Wiring envSig nodeSig) (ts : SchedulerState envSig nodeSig) :
    EnvOutcome envSig → SchedulerState envSig nodeSig
  | .emit p msg =>
    { ts with
      token := ActiveToken.ofDest (W.fromEnv p) msg
      trace := ts.trace ++ [none]
      wireLog := ts.wireLog ++ [.fromEnv p msg] }
  | .decide b =>
    { ts with
      trace := ts.trace ++ [none]
      output := some b }

/-- Pure scheduler transition applying an outcome of live component `i` under wiring `W`. -/
@[expose] def stepNode [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) :
    PushOutcome (nodeSig i) → SchedulerState envSig nodeSig
  | .emit p msg =>
    { ts with
      token := ActiveToken.ofDest (W.fromNode i p) msg
      trace := ts.trace ++ [some i]
      wireLog := ts.wireLog ++ [.fromNode i p msg] }
  | .yield =>
    { ts with
      token := .env .resume
      trace := ts.trace ++ [some i] }
  | .halt =>
    { ts with
      token := .env .resume
      halted := insert i ts.halted
      trace := ts.trace ++ [some i] }

/-- Reachable token-wiring invariant: the unique active token is either the initial `start aux`,
a `resume` returned to the environment (after `yield`, `halt`, or a halted target), or the exact
`ActiveToken` produced by routing the most recent logged emission `ts.wireLog.getLast?` through
static wiring `W`. -/
@[expose] def TokenWired (W : Wiring envSig nodeSig) (aux : List Bool)
    (ts : SchedulerState envSig nodeSig) : Prop :=
  ts.token = .env (.start aux) ∨
    ts.token = .env .resume ∨
    ∃ e, ts.wireLog.getLast? = some e ∧ ts.token = e.toToken W

@[simp] theorem stepEnv_emit (W : Wiring envSig nodeSig) (ts : SchedulerState envSig nodeSig)
    (p : envSig.OutPort) (msg : envSig.outMsg p) :
    ts.stepEnv W (.emit p msg) =
      { ts with
        token := ActiveToken.ofDest (W.fromEnv p) msg
        trace := ts.trace ++ [none]
        wireLog := ts.wireLog ++ [.fromEnv p msg] } := rfl

@[simp] theorem stepEnv_decide (W : Wiring envSig nodeSig) (ts : SchedulerState envSig nodeSig)
    (b : Bool) :
    ts.stepEnv W (.decide b) = { ts with trace := ts.trace ++ [none], output := some b } := rfl

@[simp] theorem stepNode_emit [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) (p : (nodeSig i).OutPort)
    (msg : (nodeSig i).outMsg p) :
    ts.stepNode W i (.emit p msg) =
      { ts with
        token := ActiveToken.ofDest (W.fromNode i p) msg
        trace := ts.trace ++ [some i]
        wireLog := ts.wireLog ++ [.fromNode i p msg] } := rfl

@[simp] theorem stepNode_yield [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) :
    ts.stepNode W i .yield = { ts with token := .env .resume, trace := ts.trace ++ [some i] } :=
  rfl

@[simp] theorem stepNode_halt [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) :
    ts.stepNode W i .halt =
      { ts with
        token := .env .resume
        halted := insert i ts.halted
        trace := ts.trace ++ [some i] } := rfl

/-- `stepEnv` never modifies the set of halted components. -/
theorem halted_subset_stepEnv (W : Wiring envSig nodeSig) (ts : SchedulerState envSig nodeSig)
    (out : EnvOutcome envSig) : ts.halted ⊆ (ts.stepEnv W out).halted := by
  cases out <;> exact Finset.Subset.refl _

/-- `stepNode` never removes a component from `halted`. -/
theorem halted_subset_stepNode [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) (out : PushOutcome (nodeSig i)) :
    ts.halted ⊆ (ts.stepNode W i out).halted := by
  cases out
  · exact Finset.Subset.refl _
  · exact Finset.Subset.refl _
  · exact Finset.subset_insert i ts.halted

/-- `stepEnv` only appends to `trace`. -/
theorem trace_prefix_stepEnv (W : Wiring envSig nodeSig) (ts : SchedulerState envSig nodeSig)
    (out : EnvOutcome envSig) : ts.trace <+: (ts.stepEnv W out).trace := by
  cases out <;> exact List.prefix_append _ _

/-- `stepNode` only appends to `trace`. -/
theorem trace_prefix_stepNode [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) (out : PushOutcome (nodeSig i)) :
    ts.trace <+: (ts.stepNode W i out).trace := by
  cases out <;> exact List.prefix_append _ _

/-- `stepEnv` only appends to `wireLog`. -/
theorem wireLog_prefix_stepEnv (W : Wiring envSig nodeSig) (ts : SchedulerState envSig nodeSig)
    (out : EnvOutcome envSig) : ts.wireLog <+: (ts.stepEnv W out).wireLog := by
  cases out
  · exact List.prefix_append _ _
  · exact List.prefix_rfl

/-- `stepNode` only appends to `wireLog`. -/
theorem wireLog_prefix_stepNode [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) (out : PushOutcome (nodeSig i)) :
    ts.wireLog <+: (ts.stepNode W i out).wireLog := by
  cases out
  · exact List.prefix_append _ _
  · exact List.prefix_rfl
  · exact List.prefix_rfl

end SchedulerState

/-! ### One-step wiring-table routing lemmas -/

namespace Wiring

variable {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}

/-- One-step `Z`-delivery isolation (a property of the static wiring value `W`, applying to `emit`
only): if no output port of component `i` is wired to the environment, no `emit` from `i` transfers
the token to the environment. (Component `yield`, `halt`, and targeting a halted component still
return control to the environment with `EnvDelivery.resume`.) -/
theorem no_emit_to_env [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (hNoEnv : ∀ p : (nodeSig i).OutPort, (W.fromNode i p).isEnv = false)
    (ts : SchedulerState envSig nodeSig) (p : (nodeSig i).OutPort)
    (msg : (nodeSig i).outMsg p) :
    (ts.stepNode W i (.emit p msg)).token.owner ≠ none := by
  simp only [SchedulerState.stepNode_emit, ne_eq, ActiveToken.owner_ofDest_eq_none_iff, hNoEnv p,
    Bool.false_eq_true, not_false_eq_true]

/-- One-step helper encapsulation (a property of the static wiring value `W`): if no output port of
component `i` is wired to component `j`, then no `emit` from `i` transfers the token to `j`. -/
theorem no_emit_to_node [DecidableEq Node] (W : Wiring envSig nodeSig) (i j : Node)
    (hNoEdge : ∀ p : (nodeSig i).OutPort, (W.fromNode i p).targetNode ≠ some j)
    (ts : SchedulerState envSig nodeSig) (p : (nodeSig i).OutPort)
    (msg : (nodeSig i).outMsg p) :
    (ts.stepNode W i (.emit p msg)).token.owner ≠ some j := by
  simp only [SchedulerState.stepNode_emit, ActiveToken.owner_ofDest]
  exact hNoEdge p

/-- One-step environment port-capability isolation (a property of the static wiring value `W`): if
no environment output port is wired to component `dst`'s input port `q`, then no `emit` from the
environment can deliver a message to `(dst, q)` (for any message payload). -/
theorem no_env_emit_to_port (W : Wiring envSig nodeSig) (dst : Node) (q : (nodeSig dst).InPort)
    (hNoPort : ∀ p : envSig.OutPort, ¬ (W.fromEnv p).HitsNodePort dst q)
    (ts : SchedulerState envSig nodeSig) (p : envSig.OutPort) (msg : envSig.outMsg p)
    (m : (nodeSig dst).inMsg q) :
    (ts.stepEnv W (.emit p msg)).token ≠ .node dst ⟨q, m⟩ := by
  simp only [SchedulerState.stepEnv_emit]
  cases h : W.fromEnv p with
  | toEnv _ _ => intro hTok; cases hTok
  | toNode dst' q' hEq =>
    intro hTok
    simp only [ActiveToken.ofDest, ActiveToken.node.injEq] at hTok
    rcases hTok with ⟨rfl, hIn⟩
    exact hNoPort p (by rw [h]; exact ⟨rfl, congrArg Sigma.fst (eq_of_heq hIn)⟩)

end Wiring

end Cslib.Crypto.Protocols.UC.TypedPush
