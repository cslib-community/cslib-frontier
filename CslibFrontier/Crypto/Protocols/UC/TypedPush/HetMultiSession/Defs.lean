/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.JointState.Defs
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.Vector.Perm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Option.Compare
import CslibFrontier.Tactic.SuppCases

/-!
# Push-Semantics Heterogeneous Multi-Session Definitions, Couplings, and Slot Focusing

Fixed-arity (`Fin m`, including `m = 0`) heterogeneous multi-session multiplexing primitives for
`UC.TypedPush`, where each slot `j : Fin m` carries its own `PortSig` and `PushComponent (sig j)`.
Reuses `portRouterContext`, `singleSubSystem`, and `SubBurstCoupling.portRouter` from
`UC.TypedPush.JointState.PortRouter` and `UC.TypedPush.JointState.Defs`, and
`AmbientContext.absorbEnv` / `isBounded_absorbEnv` from `UC.TypedPush.Compose`. Pull bridges live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/HetMultiSession/PullBridge.lean`; equivalences,
composition, and witnesses live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/HetMultiSession.lean`.

Independent library-original infrastructure motivated by [Canetti2020] (§3.1.2, §6.3) and
[BrzuskaDFKK2018] in `UC.TypedPush`'s statistical, unbounded-local-computation, call-bounded,
finite-fuel, single-token push runtime (not Canetti's PPT ITM UC model; no Turing-machine,
Word-RAM, PPT, import-token, dynamic-spawning, or adaptive-corruption claims). Each activation emits
on at most one port (no automatic simultaneous adversary session notification); per-session
`PushOutcome.halt` is recorded in `PushHetSessionState.halted` and returns `PushOutcome.yield`.

## Main definitions

* `HetSessionPort`, `HetSessionMsg`: dependent `Fin m`-indexed port labels and tagged payloads.
* `hetMultiPortSig`, `hetJointPortSig`, `hetMuxInputEquiv`, `hetMuxOutputEquiv`: per-session and
  single-bus shared port signatures with exact routing bijections.
* `hetProtoPortSig`, `hetProtoInputEquiv`, `hetProtoOutputEquiv`: two-channel (`party`/`net`) shared
  protocol signature preserving `pushWiring` isolation, with exact routing bijections.
* `PushComponent.relabel`, `pushHetMux`, `pushHetDemux`, `hetRepeatProbeEnv`: zero-hop relabeling,
  `portRouterContext` mux/demux instantiations, and the `q`-query probe environment.
* `PushHetSessionState`, `pushHetMultiSession`, `pushHetMultiSessionEager`,
  `parHetSessionSubSystem`: state table, lazy/eager single-node multiplexers, and `m`-node parallel
  subsystem.
* `subBurstCouplingParHetToEager`, `subBurstCouplingParHetToMux`, `subBurstCouplingHetEagerToDemux`,
  `stepBurstSimParHetOfJointCoupling`: `(1, 1)` and `(1, 3)` couplings and additive `(b + 2)` lift.
* `hetSlotSubCtx`, `hetSlotCtx`, `hetSlotHopEnv`: single-slot focusing and absorbed hop environment.

## Main results

* `isBounded_pushHetMultiSession`, `isBounded_pushHetMultiSessionEager`,
  `support_pushHetMultiSession_handle_isolation`: call budgets (`2 * sup t` lazy, `∑ j, t j` eager,
  both `0` at `m = 0`) and single-activation session/state/halt isolation.
* `eval_run_plugSystem_hetSlotSubCtx`, `isBounded_hetSlotHopEnv`: exact-fuel slot focusing and
  absorbed hop budget `max (FinEnum.card Out + m) k_out * t` (`F₂ i` for `i < j₀`, `F₁ i` for
  `j₀ < i`).
* `eval_run_plugSystem_hetMulti_zero`, `eval_run_plugSystem_hetJoint_zero`,
  `eval_run_pushHetMux_fuel_sharp`: `m = 0` factor-`1` collapse (no `EntersNode` premise) and exact
  `2 * q + 1` vs. `4 * q + 1` `pushHetMux` sharpness.

## Interface lemmas

* `PushComponent.isBounded_relabel`, `exists_init_coupling_parHetOfJointCoupling`,
  `eval_run_eq_ite_of_threshold`: relabel budget, initial-state coupling, and exact threshold law.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2, §6.3 (motivation only).
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018] (motivation only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability

/-! ### Section 1: Heterogeneous port signatures, routing equivalences, and relabeling -/

/-- Static port label selecting `session : Fin m` and session-local `port : P session`. -/
structure HetSessionPort {m : ℕ} (P : Fin m → Type) : Type where
  /-- Target session index in `Fin m`. -/
  session : Fin m
  /-- Session-local port label. -/
  port : P session

instance {m : ℕ} {P : Fin m → Type} [∀ j, DecidableEq (P j)] : DecidableEq (HetSessionPort P) :=
  Equiv.decidableEq
    ⟨fun p => (⟨p.session, p.port⟩ : Σ j, P j), fun s => ⟨s.1, s.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- Wire payload tagged with `session : Fin m` carrying `payload : M session`. -/
structure HetSessionMsg {m : ℕ} (M : Fin m → Type) : Type where
  /-- Session index carried by the message. -/
  session : Fin m
  /-- Session-typed message payload. -/
  payload : M session

instance {m : ℕ} {M : Fin m → Type} [∀ j, DecidableEq (M j)] : DecidableEq (HetSessionMsg M) :=
  Equiv.decidableEq
    ⟨fun x => (⟨x.session, x.payload⟩ : Σ j, M j), fun s => ⟨s.1, s.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- Per-session port signature exposing every port of each `sig j` separately (commutes with `.dual`
definitionally; empty port sets when `m = 0`). -/
@[expose] def hetMultiPortSig {m : ℕ} (sig : Fin m → PortSig) : PortSig where
  InPort := HetSessionPort fun j => (sig j).InPort
  inMsg p := (sig p.session).inMsg p.port
  OutPort := HetSessionPort fun j => (sig j).OutPort
  outMsg q := (sig q.session).outMsg q.port

/-- Single-bus shared port signature multiplexing `sig : Fin m → PortSig` (even with distinct
port-name types) over one `Unit` input and output port (commutes with `.dual` definitionally). -/
@[expose] def hetJointPortSig {m : ℕ} (sig : Fin m → PortSig) : PortSig where
  InPort := Unit
  inMsg _ := HetSessionMsg fun j => PortInput (sig j)
  OutPort := Unit
  outMsg _ := HetSessionMsg fun j => PortInput (sig j).dual

/-- Bijection between `hetMultiPortSig sig` and single-bus `hetJointPortSig sig` inputs. -/
@[expose] def hetMuxInputEquiv {m : ℕ} (sig : Fin m → PortSig) :
    PortInput (hetMultiPortSig sig) ≃ PortInput (hetJointPortSig sig) where
  toFun | ⟨⟨j, p⟩, msg⟩ => ⟨(), ⟨j, ⟨p, msg⟩⟩⟩
  invFun | ⟨(), ⟨j, ⟨p, msg⟩⟩⟩ => ⟨⟨j, p⟩, msg⟩
  left_inv | ⟨⟨_, _⟩, _⟩ => rfl
  right_inv | ⟨(), ⟨_, ⟨_, _⟩⟩⟩ => rfl

/-- Bijection between `hetMultiPortSig sig` and single-bus `hetJointPortSig sig` outputs. -/
@[expose] def hetMuxOutputEquiv {m : ℕ} (sig : Fin m → PortSig) :
    PortInput (hetMultiPortSig sig).dual ≃ PortInput (hetJointPortSig sig).dual :=
  hetMuxInputEquiv fun j => (sig j).dual

/-- Two-channel (`party`/`net`) shared protocol signature for `m` heterogeneous sessions, reusing
`pushProtoSig` so `execSystem` and `pushWiring` keep `.partyQuery` and `.netQuery` isolated. -/
abbrev hetProtoPortSig {m : ℕ} (PIn POut NIn NOut : Fin m → Type) : PortSig :=
  pushProtoSig (HetSessionMsg PIn) (HetSessionMsg POut) (HetSessionMsg NIn) (HetSessionMsg NOut)

/-- Bijection between per-session `pushProtoSig` inputs and shared `hetProtoPortSig` inputs. -/
@[expose] def hetProtoInputEquiv {m : ℕ} (PIn POut NIn NOut : Fin m → Type) :
    PortInput (hetMultiPortSig fun j => pushProtoSig (PIn j) (POut j) (NIn j) (NOut j)) ≃
      PortInput (hetProtoPortSig PIn POut NIn NOut) where
  toFun | ⟨⟨j, .partyQuery⟩, x⟩ => ⟨.partyQuery, ⟨j, x⟩⟩
        | ⟨⟨j, .netQuery⟩, q⟩ => ⟨.netQuery, ⟨j, q⟩⟩
  invFun | ⟨.partyQuery, ⟨j, x⟩⟩ => ⟨⟨j, .partyQuery⟩, x⟩
         | ⟨.netQuery, ⟨j, q⟩⟩ => ⟨⟨j, .netQuery⟩, q⟩
  left_inv | ⟨⟨_, .partyQuery⟩, _⟩ | ⟨⟨_, .netQuery⟩, _⟩ => rfl
  right_inv | ⟨.partyQuery, ⟨_, _⟩⟩ | ⟨.netQuery, ⟨_, _⟩⟩ => rfl

/-- Bijection between per-session `pushProtoSig` outputs and shared `hetProtoPortSig` outputs. -/
@[expose] def hetProtoOutputEquiv {m : ℕ} (PIn POut NIn NOut : Fin m → Type) :
    PortInput (hetMultiPortSig fun j => pushProtoSig (PIn j) (POut j) (NIn j) (NOut j)).dual ≃
      PortInput (hetProtoPortSig PIn POut NIn NOut).dual where
  toFun | ⟨⟨j, .partyReply⟩, y⟩ => ⟨.partyReply, ⟨j, y⟩⟩
        | ⟨⟨j, .netReply⟩, r⟩ => ⟨.netReply, ⟨j, r⟩⟩
  invFun | ⟨.partyReply, ⟨j, y⟩⟩ => ⟨⟨j, .partyReply⟩, y⟩
         | ⟨.netReply, ⟨j, r⟩⟩ => ⟨⟨j, .netReply⟩, r⟩
  left_inv | ⟨⟨_, .partyReply⟩, _⟩ | ⟨⟨_, .netReply⟩, _⟩ => rfl
  right_inv | ⟨.partyReply, ⟨_, _⟩⟩ | ⟨.netReply, ⟨_, _⟩⟩ => rfl

/-- Zero-hop relabeling of a `PushComponent` along `(eIn, eOut)`, keeping `State` and `init`. -/
@[expose] def PushComponent.relabel {s₁ s₂ : PortSig}
    (eIn : PortInput s₁ ≃ PortInput s₂) (eOut : PortInput s₁.dual ≃ PortInput s₂.dual)
    (C : PushComponent s₁) : PushComponent s₂ where
  State := C.State
  init := C.init
  handle inp s := do
    let (out, s') ← C.handle (eIn.symm inp) s
    return (match out with
      | .emit q msg => .emit (eOut ⟨q, msg⟩).1 (eOut ⟨q, msg⟩).2
      | .yield => .yield
      | .halt => .halt, s')

/-- Zero-hop port relabeling preserves any `PushComponent.IsBounded` sampling-call budget. -/
theorem PushComponent.isBounded_relabel {s₁ s₂ : PortSig}
    (eIn : PortInput s₁ ≃ PortInput s₂) (eOut : PortInput s₁.dual ≃ PortInput s₂.dual)
    {C : PushComponent s₁} {t : ℕ} (hC : C.IsBounded t) :
    (C.relabel eIn eOut).IsBounded t :=
  ⟨hC.1, fun inp s => (hC.2 (eIn.symm inp) s).bind_pure⟩

private theorem relabel_symm_relabel {s₁ s₂ : PortSig}
    (eIn : PortInput s₁ ≃ PortInput s₂) (eOut : PortInput s₁.dual ≃ PortInput s₂.dual)
    (C : PushComponent s₁) :
    (C.relabel eIn eOut).relabel eIn.symm eOut.symm = C := by
  rcases C with ⟨S, init, handle⟩
  refine congrArg (PushComponent.mk S init) (funext fun inp => funext fun s => ?_)
  dsimp only [PushComponent.relabel, Equiv.symm_symm]
  rw [eIn.symm_apply_apply, bind_assoc]
  refine (bind_congr fun ⟨out, s'⟩ => ?_).trans (bind_pure _)
  cases out with
  | yield | halt => exact pure_bind _ _
  | emit q msg =>
    exact (pure_bind _ _).trans (congrArg
      (fun x : PortInput s₁.dual => pure (PushOutcome.emit x.1 x.2, s'))
      (eOut.symm_apply_apply ⟨q, msg⟩))

/-- Stateless multiplexer from `hetJointPortSig sig` to `hetMultiPortSig sig`. -/
@[expose] def pushHetMux {m : ℕ} (sig : Fin m → PortSig) :
    SubContext (hetMultiPortSig sig)
      (fun _ : Unit => portRouterSig (hetMultiPortSig sig) (hetJointPortSig sig))
      (hetJointPortSig sig) :=
  portRouterContext (hetMuxInputEquiv sig) (hetMuxOutputEquiv sig).symm

/-- Stateless demultiplexer from `hetMultiPortSig sig` to `hetJointPortSig sig`. -/
@[expose] def pushHetDemux {m : ℕ} (sig : Fin m → PortSig) :
    SubContext (hetJointPortSig sig)
      (fun _ : Unit => portRouterSig (hetJointPortSig sig) (hetMultiPortSig sig))
      (hetMultiPortSig sig) :=
  portRouterContext (hetMuxInputEquiv sig).symm (hetMuxOutputEquiv sig)

/-- Deterministic `q`-query probe environment sending `(j₀, p, msg)` on `hetMultiPortSig sig` and
deciding `true` after `q` deliveries (`false` on `.resume`). -/
@[expose] def hetRepeatProbeEnv {m : ℕ} {sig : Fin m → PortSig}
    (j₀ : Fin m) (p : (sig j₀).InPort) (msg : (sig j₀).inMsg p) (q : ℕ) :
    EnvComponent (hetMultiPortSig sig).dual :=
  EnvComponent.ofPure ℕ q fun d rem => match d with
    | .resume => (.decide false, rem)
    | .start _ | .deliver _ => match rem with
      | 0 => (.decide true, 0)
      | r + 1 => (.emit ⟨j₀, p⟩ msg, r)

/-! ### Section 2: Lazy, eager, and parallel heterogeneous multi-session components -/

/-- Dependent per-session state table over `Fin m` paired with the set of halted sessions. -/
structure PushHetSessionState {m : ℕ} (S : Fin m → Type) : Type where
  /-- Dependent per-session private state table. -/
  sessions : (j : Fin m) → S j
  /-- Sessions that have returned `PushOutcome.halt`. -/
  halted : Finset (Fin m)

/-- Lazy first-touch single-node multiplexer for `F : (j : Fin m) → PushComponent (sig j)`.
Initializes slot `j` on first activation and records `.halt` in `halted`, returning `.yield`. -/
@[expose] def pushHetMultiSession {m : ℕ} {sig : Fin m → PortSig}
    (F : (j : Fin m) → PushComponent (sig j)) : PushComponent (hetMultiPortSig sig) where
  State := PushHetSessionState fun j => Option (F j).State
  init := pure ⟨fun _ => none, ∅⟩
  handle := fun ⟨⟨j, p⟩, msg⟩ s =>
    if j ∈ s.halted then pure (.yield, s) else do
      let st ← (s.sessions j).elim (F j).init pure
      let (out, st') ← (F j).handle ⟨p, msg⟩ st
      let sessions' := Function.update s.sessions j (some st')
      return match out with
        | .emit q v => (.emit ⟨j, q⟩ v, ⟨sessions', s.halted⟩)
        | .yield => (.yield, ⟨sessions', s.halted⟩)
        | .halt => (.yield, ⟨sessions', insert j s.halted⟩)

/-- Eager single-node multiplexer sampling all `m` initial states via `OracleComp.pi` in `init`. -/
@[expose] def pushHetMultiSessionEager {m : ℕ} {sig : Fin m → PortSig}
    (F : (j : Fin m) → PushComponent (sig j)) : PushComponent (hetMultiPortSig sig) where
  State := PushHetSessionState fun j => (F j).State
  init := (OracleComp.pi fun j : Fin m => (F j).init) >>= fun vec => pure ⟨vec, ∅⟩
  handle := fun ⟨⟨j, p⟩, msg⟩ s =>
    if j ∈ s.halted then pure (.yield, s) else do
      let (out, st') ← (F j).handle ⟨p, msg⟩ (s.sessions j)
      let sessions' := Function.update s.sessions j st'
      return match out with
        | .emit q v => (.emit ⟨j, q⟩ v, ⟨sessions', s.halted⟩)
        | .yield => (.yield, ⟨sessions', s.halted⟩)
        | .halt => (.yield, ⟨sessions', insert j s.halted⟩)

/-- Independent `m`-node parallel-session `SubSystem` running `F j` at node `j : Fin m`. -/
@[expose] def parHetSessionSubSystem {m : ℕ} {sig : Fin m → PortSig}
    (F : (j : Fin m) → PushComponent (sig j)) : SubSystem (hetMultiPortSig sig) sig where
  comp := F
  entry p := .toNode p.session p.port
  wiring := ⟨fun j q => .toEnv ⟨j, q⟩⟩

/-- Lazy `pushHetMultiSession` has sampling-call budget `2 * Finset.univ.sup t` (`0` at `m = 0`). -/
theorem isBounded_pushHetMultiSession {m : ℕ} {sig : Fin m → PortSig}
    {F : (j : Fin m) → PushComponent (sig j)} {t : Fin m → ℕ}
    (hF : ∀ j, (F j).IsBounded (t j)) :
    (pushHetMultiSession F).IsBounded (2 * Finset.univ.sup t) := by
  refine ⟨.pure _ _, fun ⟨⟨j, p⟩, msg⟩ s => ?_⟩
  have hj : t j ≤ Finset.univ.sup t := Finset.le_sup (f := t) (Finset.mem_univ j)
  dsimp only [pushHetMultiSession]
  split_ifs
  · exact .pure _ _
  · have hinit : ((s.sessions j).elim (F j).init pure).IsQueryBounded (t j) :=
      match s.sessions j with | none => (hF j).1 | some _ => .pure _ _
    exact (hinit.bind fun st => ((hF j).2 ⟨p, msg⟩ st).bind_pure).mono (by omega)

/-- Eager `pushHetMultiSessionEager` has additive call budget `∑ j, t j` (`0` at `m = 0`). -/
theorem isBounded_pushHetMultiSessionEager {m : ℕ} {sig : Fin m → PortSig}
    {F : (j : Fin m) → PushComponent (sig j)} {t : Fin m → ℕ}
    (hF : ∀ j, (F j).IsBounded (t j)) :
    (pushHetMultiSessionEager F).IsBounded (∑ j : Fin m, t j) := by
  refine ⟨(OracleComp.isCostBounded_pi_sum fun j => (hF j).1).bind_pure, fun ⟨⟨j, p⟩, msg⟩ s => ?_⟩
  dsimp only [pushHetMultiSessionEager]
  split_ifs
  · exact .pure _ _
  · exact ((hF j).2 ⟨p, msg⟩ (s.sessions j)).bind_pure.mono
      (Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

/-- Single-activation isolation for `pushHetMultiSession`: never emits outer `.halt`, keeps emitted
ports in session `j`, preserves every `i ≠ j`'s state and halted bit, and only grows `halted`. -/
theorem support_pushHetMultiSession_handle_isolation {m : ℕ} {sig : Fin m → PortSig}
    (F : (j : Fin m) → PushComponent (sig j)) (j : Fin m) (p : (sig j).InPort)
    (msg : (sig j).inMsg p) (s : PushHetSessionState fun i => Option (F i).State)
    {out : PushOutcome (hetMultiPortSig sig)} {s' : PushHetSessionState fun i => Option (F i).State}
    (hmem : (out, s') ∈ ((pushHetMultiSession F).handle ⟨⟨j, p⟩, msg⟩ s).eval.support) :
    out ≠ .halt ∧
      (∀ q v, out = .emit q v → q.session = j) ∧
      (∀ i, i ≠ j → s'.sessions i = s.sessions i ∧ (i ∈ s'.halted ↔ i ∈ s.halted)) ∧
      s.halted ⊆ s'.halted := by
  dsimp only [pushHetMultiSession] at hmem
  by_cases hh : j ∈ s.halted
  · rw [ite_eq_left hh, ProbComp.eval_pure] at hmem
    rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem) with ⟨rfl, rfl⟩
    exact ⟨by simp, fun _ _ h => (nomatch h), fun _ _ => ⟨rfl, Iff.rfl⟩, Finset.Subset.refl _⟩
  · rw [ite_eq_right hh] at hmem
    supp_cases hmem with ⟨_, _, ⟨o, st'⟩, _, hres⟩
    cases o <;> rcases Prod.mk.inj hres with ⟨rfl, rfl⟩
    · refine ⟨by simp, fun _ _ h => ?_,
        fun i hi => ⟨Function.update_of_ne hi _ _, Iff.rfl⟩, Finset.Subset.refl _⟩
      cases h
      rfl
    · exact ⟨by simp, fun _ _ h => (nomatch h),
        fun i hi => ⟨Function.update_of_ne hi _ _, Iff.rfl⟩, Finset.Subset.refl _⟩
    · exact ⟨by simp, fun _ _ h => (nomatch h),
        fun i hi => ⟨Function.update_of_ne hi _ _, by simp [Finset.mem_insert, hi]⟩,
        Finset.subset_insert _ _⟩

/-! ### Section 3: Standalone burst couplings and `StepBurstSim` lifts -/

section BurstCouplings

private def singleBurstMap {sig : PortSig} (C : PushComponent sig) :
    PushOutcome sig × C.State → StandaloneBurstResult (singleSubSystem C)
  | (.yield, s') => ⟨1, some .resume, ⟨fun _ => s', ∅⟩⟩
  | (.halt, s') => ⟨1, some .resume, ⟨fun _ => s', {()}⟩⟩
  | (.emit q v, s') => ⟨1, some (.emit q v), ⟨fun _ => s', ∅⟩⟩

private theorem eval_runBurst_single {sig : PortSig} (C : PushComponent sig)
    (p : sig.InPort) (msg : sig.inMsg p) (sc : SubCompState (singleSubSystem C).comp) :
    ((singleSubSystem C).runBurst 1 p msg sc).eval =
      if () ∈ sc.halted then PMF.pure ⟨1, some .resume, sc⟩
      else (C.handle ⟨p, msg⟩ (sc.node ())).eval.map (singleBurstMap C) := by
  change ((singleSubSystem C).runBurstFrom 1 ⟨(), ⟨p, msg⟩⟩ sc).eval = _
  by_cases hh : () ∈ sc.halted
  · rw [SubSystem.runBurstFrom, ite_eq_left hh, ite_eq_left hh, ProbComp.eval_pure]
  · have he : sc.halted = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨⟩ => hh
    have hu (s' : C.State) : Function.update sc.node () s' = fun _ => s' :=
      funext fun ⟨⟩ => Function.update_self () s' sc.node
    rw [SubSystem.runBurstFrom, ite_eq_right hh, ite_eq_right hh, ProbComp.eval_bind,
      ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun ⟨o, s'⟩ => ?_)
    cases o <;> refine (ProbComp.eval_pure _).trans ?_ <;> simp only [hu s', he] <;> rfl

variable {s₁ s₂ : PortSig} (eIn : PortInput s₁ ≃ PortInput s₂)
  (eOut : PortInput s₁.dual ≃ PortInput s₂.dual)

private def liftSingleRouterState {C : PushComponent s₁}
    (sc : SubCompState (singleSubSystem C).comp) :
    SubCompState ((portRouterContext eIn eOut.symm).plugSub
      (singleSubSystem (C.relabel eIn eOut))).comp :=
  ⟨Sum.rec (fun _ => ()) sc.node, sc.halted.map Function.Embedding.inr⟩

private def liftSingleRouterResult {C : PushComponent s₁}
    (r : StandaloneBurstResult (singleSubSystem C)) :
    StandaloneBurstResult ((portRouterContext eIn eOut.symm).plugSub
      (singleSubSystem (C.relabel eIn eOut))) :=
  ⟨match r.exit with | some (.emit _ _) => 3 | _ => 2, r.exit,
    liftSingleRouterState eIn eOut r.state⟩

private theorem eval_runBurst_router_relabel (C : PushComponent s₁) (p : s₁.InPort)
    (msg : s₁.inMsg p) (sc : SubCompState (singleSubSystem C).comp) :
    (((portRouterContext eIn eOut.symm).plugSub (singleSubSystem (C.relabel eIn eOut))).runBurst
        3 p msg (liftSingleRouterState eIn eOut sc)).eval =
      ((singleSubSystem C).runBurst 1 p msg sc).eval.map (liftSingleRouterResult eIn eOut) := by
  let R := (portRouterContext eIn eOut.symm).plugSub (singleSubSystem (C.relabel eIn eOut))
  let mkR := StandaloneBurstResult.mk (sub := R)
  let ls : SubCompState R.comp := liftSingleRouterState eIn eOut sc
  have hstep1 : R.runBurst 3 p msg ls = (R.runBurstFrom 2 ⟨.inr (), eIn ⟨p, msg⟩⟩ ls >>=
      fun r => pure (mkR (r.steps + 1) r.exit r.state)) := by
    change R.runBurstFrom 3 ⟨.inl (), ⟨.inl p, msg⟩⟩ ls = _
    rw [SubSystem.runBurstFrom, ite_eq_right (by simp [ls, liftSingleRouterState])]
    exact (pure_bind _ _).trans (congrArg (fun n => R.runBurstFrom 2 ⟨.inr (), eIn ⟨p, msg⟩⟩
      ⟨n, ls.halted⟩ >>= _) (Function.update_eq_self (Sum.inl ()) ls.node))
  change (R.runBurst 3 p msg ls).eval = _
  rw [hstep1, eval_runBurst_single C p msg sc, ProbComp.eval_bind]
  have hm : (Sum.inr () : Unit ⊕ Unit) ∈ ls.halted ↔ () ∈ sc.halted := Finset.mem_map' _
  by_cases hh : () ∈ sc.halted
  · rw [SubSystem.runBurstFrom, ite_eq_left (hm.mpr hh), ite_eq_left hh,
      ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_pure, PMF.pure_map]
    rfl
  · have hle : ls.halted = ∅ := by simp [ls, liftSingleRouterState,
      show sc.halted = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun ⟨⟩ => hh]
    have hnd (s' : C.State) : Function.update ls.node (.inr ()) s' =
        Sum.rec (fun _ => ()) (fun _ => s') := funext fun
      | .inl () => rfl | .inr () => Function.update_self (Sum.inr ()) s' ls.node
    have hrel : ((R.comp (.inr ())).handle (eIn ⟨p, msg⟩) (ls.node (.inr ()))).eval =
        (C.handle ⟨p, msg⟩ (sc.node ())).eval.bind fun y => PMF.pure (match y.1 with
          | .emit q v => .emit (eOut ⟨q, v⟩).1 (eOut ⟨q, v⟩).2
          | .yield => .yield | .halt => .halt, y.2) := by
      change ((C.relabel eIn eOut).handle (eIn ⟨p, msg⟩) (sc.node ())).eval = _
      simp only [PushComponent.relabel, eIn.symm_apply_apply, ProbComp.eval_bind]
      exact congrArg _ (funext fun _ => ProbComp.eval_pure _)
    rw [SubSystem.runBurstFrom, ite_eq_right (mt hm.mp hh), ite_eq_right hh,
      ProbComp.eval_bind, hrel, PMF.map_comp, ← PMF.bind_pure_comp]
    refine (PMF.bind_bind ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun ⟨o, s'⟩ =>
      (PMF.pure_bind _ _).trans ?_)))
    let st' : SubCompState R.comp := liftSingleRouterState eIn eOut ⟨fun _ => s', ∅⟩
    have hst : (⟨Function.update ls.node (.inr ()) s', ls.halted⟩ : SubCompState R.comp) = st' :=
      congrArg₂ SubCompState.mk (hnd s') (by simp [hle])
    have hpur (r : StandaloneBurstResult R) : (pure r : ProbComp _).eval.bind (fun a =>
        (pure (mkR (a.steps + 1) a.exit a.state) : ProbComp _).eval) =
        PMF.pure (mkR (r.steps + 1) r.exit r.state) := by simp [ProbComp.eval_pure]
    cases o with
    | yield => exact (hpur _).trans (congrArg (fun x => PMF.pure (mkR 2 (some .resume) x)) hst)
    | halt => exact (hpur _).trans (congrArg (fun x => PMF.pure (mkR 2 (some .resume) x))
        (congrArg₂ SubCompState.mk (hnd s') (by simp [hle, singleBurstMap])))
    | emit q v =>
      let y := eOut ⟨q, v⟩
      have hr : R.runBurstFrom 1 ⟨.inl (), ⟨.inr y.1, y.2⟩⟩ st' =
          pure (mkR 1 (some (.emit (eOut.symm y).1 (eOut.symm y).2)) st') := by
        rw [SubSystem.runBurstFrom, ite_eq_right (by simp [st', liftSingleRouterState])]
        exact (pure_bind _ _).trans (congrArg (fun n => (pure (mkR 1 (some (.emit
          (eOut.symm y).1 (eOut.symm y).2)) ⟨n, st'.halted⟩) : ProbComp _))
          (Function.update_eq_self (Sum.inl ()) st'.node))
      change ((R.runBurstFrom 1 ⟨.inl (), ⟨.inr y.1, y.2⟩⟩ ⟨_, _⟩ >>= _).eval.bind _) = _
      rw [hst, hr]
      exact (congrArg (fun c : ProbComp _ => c.eval.bind _) (pure_bind _ _)).trans ((hpur _).trans
        (congrArg (fun x : PortInput s₁.dual => PMF.pure (mkR 3 (some (.emit x.1 x.2)) st'))
          (eOut.symm_apply_apply ⟨q, v⟩)))

private def subBurstCouplingSingleToRouter (C : PushComponent s₁) :
    SubBurstCoupling (singleSubSystem C)
      ((portRouterContext eIn eOut.symm).plugSub (singleSubSystem (C.relabel eIn eOut))) 1 3 where
  Rel sc₁ sc₂ := sc₂ = liftSingleRouterState eIn eOut sc₁
  init_coupling := ⟨(singleSubSystem C).initState.eval.map
      fun sc => (sc, liftSingleRouterState eIn eOut sc),
    fun _ h => ((PMF.mem_support_map_iff _ _ _).mp h).elim fun _ ⟨_, he⟩ => he ▸ rfl,
    (PMF.map_comp ..).trans (PMF.map_id _), by
      rw [PMF.map_comp, eval_initState_portRouterContext, eval_initState_singleSubSystem,
        eval_initState_singleSubSystem, PMF.map_comp, PMF.map_comp]
      rfl⟩
  burst_match := by
    rintro sc _ rfl p msg
    refine ⟨((singleSubSystem C).runBurst 1 p msg sc).eval.map
        fun r => (r, liftSingleRouterResult eIn eOut r), fun _ h => ?_,
      (PMF.map_comp ..).trans (PMF.map_id _),
      (PMF.map_comp ..).trans (eval_runBurst_router_relabel eIn eOut C p msg sc).symm⟩
    supp_cases h with ⟨r, hr, rfl⟩
    refine ⟨?_, rfl, rfl⟩
    rw [eval_runBurst_single] at hr
    by_cases hh : () ∈ sc.halted
    · rw [ite_eq_left hh, PMF.mem_support_pure_iff] at hr
      simp [hr]
    · rw [ite_eq_right hh, PMF.mem_support_map_iff] at hr
      rcases hr with ⟨⟨o, _⟩, _, rfl⟩
      cases o <;> rfl

private def parHetToEagerState {m : ℕ} {sig : Fin m → PortSig}
    {F : (j : Fin m) → PushComponent (sig j)}
    (sc : SubCompState (parHetSessionSubSystem F).comp) :
    SubCompState (singleSubSystem (pushHetMultiSessionEager F)).comp :=
  ⟨fun _ => ⟨sc.node, sc.halted⟩, ∅⟩

private theorem parHetToEager_burst_match {m : ℕ} {sig : Fin m → PortSig}
    (F : (j : Fin m) → PushComponent (sig j)) (sc : SubCompState (parHetSessionSubSystem F).comp)
    (p : (hetMultiPortSig sig).InPort) (msg : (hetMultiPortSig sig).inMsg p) :
    ∃ μ : PMF (StandaloneBurstResult (parHetSessionSubSystem F) ×
        StandaloneBurstResult (singleSubSystem (pushHetMultiSessionEager F))),
      (∀ r ∈ μ.support, r.1.exit.isSome ∧ r.1.exit = r.2.exit ∧
        r.2.state = parHetToEagerState r.1.state) ∧
      μ.map Prod.fst = ((parHetSessionSubSystem F).runBurst 1 p msg sc).eval ∧
      μ.map Prod.snd = ((singleSubSystem (pushHetMultiSessionEager F)).runBurst 1 p msg
        (parHetToEagerState sc)).eval := by
  rcases p with ⟨j, p⟩
  let g (r : StandaloneBurstResult (parHetSessionSubSystem F)) :
      StandaloneBurstResult (singleSubSystem (pushHetMultiSessionEager F)) :=
    ⟨r.steps, r.exit, parHetToEagerState r.state⟩
  have hpar : ((parHetSessionSubSystem F).runBurst 1 ⟨j, p⟩ msg sc).eval =
      if j ∈ sc.halted then PMF.pure ⟨1, some .resume, sc⟩
      else ((F j).handle ⟨p, msg⟩ (sc.node j)).eval.map fun x => match x.1 with
        | .yield => ⟨1, some .resume, ⟨Function.update sc.node j x.2, sc.halted⟩⟩
        | .halt => ⟨1, some .resume, ⟨Function.update sc.node j x.2, insert j sc.halted⟩⟩
        | .emit q v => ⟨1, some (.emit ⟨j, q⟩ v),
            ⟨Function.update sc.node j x.2, sc.halted⟩⟩ := by
    change ((parHetSessionSubSystem F).runBurstFrom 1 ⟨j, ⟨p, msg⟩⟩ sc).eval = _
    by_cases hh : j ∈ sc.halted
    · rw [SubSystem.runBurstFrom, ite_eq_left hh, ite_eq_left hh, ProbComp.eval_pure]
    · rw [SubSystem.runBurstFrom, ite_eq_right hh, ite_eq_right hh, ProbComp.eval_bind,
        ← PMF.bind_pure_comp]
      exact congrArg _ (funext fun ⟨o, _⟩ => by cases o <;> exact ProbComp.eval_pure _)
  refine ⟨((parHetSessionSubSystem F).runBurst 1 ⟨j, p⟩ msg sc).eval.map fun r => (r, g r),
    fun _ h => ?_, (PMF.map_comp ..).trans (PMF.map_id _), ?_⟩
  · supp_cases h with ⟨r, hr, rfl⟩
    refine ⟨?_, rfl, rfl⟩
    rw [hpar] at hr
    by_cases hh : j ∈ sc.halted
    · rw [ite_eq_left hh, PMF.mem_support_pure_iff] at hr
      simp [hr]
    · rw [ite_eq_right hh, PMF.mem_support_map_iff] at hr
      rcases hr with ⟨⟨o, _⟩, _, rfl⟩
      cases o <;> rfl
  · refine ((PMF.map_comp ..).trans ?_).trans
      (eval_runBurst_single (pushHetMultiSessionEager F) ⟨j, p⟩ msg (parHetToEagerState sc)).symm
    rw [hpar]
    by_cases hh : j ∈ sc.halted
    · simp [hh, pushHetMultiSessionEager, parHetToEagerState, g, singleBurstMap]
    · simp only [hh, ↓reduceIte, pushHetMultiSessionEager, parHetToEagerState,
        Finset.notMem_empty, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.map_comp,
        PMF.pure_map]
      rw [← PMF.bind_pure_comp]
      exact congrArg _ (funext fun ⟨o, _⟩ => by cases o <;> rfl)

/-- Exact `(1, 1)` burst coupling from `parHetSessionSubSystem F` to `pushHetMultiSessionEager F`
(zero router overhead, since both share `hetMultiPortSig sig`). -/
def subBurstCouplingParHetToEager {m : ℕ} {sig : Fin m → PortSig}
    (F : (j : Fin m) → PushComponent (sig j)) :
    SubBurstCoupling (parHetSessionSubSystem F)
      (singleSubSystem (pushHetMultiSessionEager F)) 1 1 where
  Rel sc₁ sc₂ := sc₂ = parHetToEagerState sc₁
  init_coupling := ⟨(parHetSessionSubSystem F).initState.eval.map
      fun sc => (sc, parHetToEagerState sc),
    fun _ h => ((PMF.mem_support_map_iff _ _ _).mp h).elim fun _ ⟨_, he⟩ => he ▸ rfl,
    (PMF.map_comp ..).trans (PMF.map_id _), by
      let e := FinEnum.equiv (α := Fin m)
      rw [PMF.map_comp, eval_initState_singleSubSystem]
      simp only [SubSystem.initState, pushHetMultiSessionEager, parHetSessionSubSystem,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rw [← ProbComp.eval_pi_fin_equiv (fun j => (F j).init) e.symm, PMF.bind_map]
      refine congrArg _ (funext fun v => ?_)
      have hv : (fun i => cast (congrArg (fun j => (F j).State) (e.symm_apply_apply i))
          (v (e.symm (e i)))) = v := funext fun i =>
        eq_of_heq ((cast_heq _ _).trans (by rw [e.symm_apply_apply]))
      exact congrArg (fun u => PMF.pure (SubCompState.mk
        (sub := (singleSubSystem (pushHetMultiSessionEager F)).comp) (fun _ => ⟨u, ∅⟩) ∅)) hv⟩
  burst_match := fun {sc sc₂} h => match sc₂, h with | _, rfl => parHetToEager_burst_match F sc

variable {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub] [FinEnum Sub] {m : ℕ}
  {envSig jointSig : PortSig} {outSig : Out → PortSig} {sig : Fin m → PortSig}
  {subSig : Sub → PortSig}

/-- Standalone `(1, 3)` burst coupling from `parHetSessionSubSystem F` to a `portRouterContext`-
multiplexed relabeled `pushHetMultiSessionEager F` along `(eIn, eOut)`. -/
def subBurstCouplingParHetToMux (F : (j : Fin m) → PushComponent (sig j))
    (eIn : PortInput (hetMultiPortSig sig) ≃ PortInput jointSig)
    (eOut : PortInput (hetMultiPortSig sig).dual ≃ PortInput jointSig.dual) :
    SubBurstCoupling (parHetSessionSubSystem F)
      ((portRouterContext eIn eOut.symm).plugSub
        (singleSubSystem ((pushHetMultiSessionEager F).relabel eIn eOut))) 1 3 :=
  (subBurstCouplingParHetToEager F).trans
    (subBurstCouplingSingleToRouter eIn eOut (pushHetMultiSessionEager F))

/-- Reverse standalone `(1, 3)` burst coupling from a relabeled `pushHetMultiSessionEager F` to
`portRouterContext`-demultiplexed `parHetSessionSubSystem F` (via `SubBurstCoupling.portRouter`). -/
def subBurstCouplingHetEagerToDemux (F : (j : Fin m) → PushComponent (sig j))
    (eIn : PortInput (hetMultiPortSig sig) ≃ PortInput jointSig)
    (eOut : PortInput (hetMultiPortSig sig).dual ≃ PortInput jointSig.dual) :
    SubBurstCoupling (singleSubSystem ((pushHetMultiSessionEager F).relabel eIn eOut))
      ((portRouterContext eIn.symm eOut).plugSub (parHetSessionSubSystem F)) 1 3 :=
  let E := pushHetMultiSessionEager F
  let c₁ : SubBurstCoupling (singleSubSystem (E.relabel eIn eOut))
      ((portRouterContext eIn.symm eOut).plugSub (singleSubSystem E)) 1 3 :=
    Eq.ndrec (motive := fun C => SubBurstCoupling (singleSubSystem (E.relabel eIn eOut))
      ((portRouterContext eIn.symm eOut).plugSub (singleSubSystem C)) 1 3)
      (subBurstCouplingSingleToRouter eIn.symm eOut.symm (E.relabel eIn eOut))
      (relabel_symm_relabel eIn eOut E)
  c₁.trans ((subBurstCouplingParHetToEager F).symm.portRouter eIn.symm eOut)

/-- Lift a standalone `(1, b)` burst coupling from relabeled `pushHetMultiSessionEager F` to `πHat`
into a `StepBurstSim` from `parHetSessionSubSystem F` with additive factor `b + 2`. -/
def stepBurstSimParHetOfJointCoupling (ctx : AmbientContext envSig outSig (hetMultiPortSig sig))
    {F : (j : Fin m) → PushComponent (sig j)}
    (eIn : PortInput (hetMultiPortSig sig) ≃ PortInput jointSig)
    (eOut : PortInput (hetMultiPortSig sig).dual ≃ PortInput jointSig.dual)
    {πHat : SubSystem jointSig subSig} {b : ℕ}
    (c : SubBurstCoupling (singleSubSystem ((pushHetMultiSessionEager F).relabel eIn eOut))
      πHat 1 b) :
    StepBurstSim (plugSystem ctx (parHetSessionSubSystem F))
      (plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub πHat)) (b + 2) :=
  (stepBurstSimPlugSystemOfOne ctx
    ((subBurstCouplingParHetToMux F eIn eOut).trans (c.portRouter eIn eOut.symm))
    (fun p => ⟨p.session, p.port, rfl, rfl⟩)
    (fun p => ⟨.inl (), .inl p, rfl, rfl⟩)).mono (by omega)

/-- Initial-state coupling witness matching `stepBurstSimParHetOfJointCoupling`. -/
theorem exists_init_coupling_parHetOfJointCoupling [FinEnum Out]
    (ctx : AmbientContext envSig outSig (hetMultiPortSig sig))
    {F : (j : Fin m) → PushComponent (sig j)}
    (eIn : PortInput (hetMultiPortSig sig) ≃ PortInput jointSig)
    (eOut : PortInput (hetMultiPortSig sig).dual ≃ PortInput jointSig.dual)
    {πHat : SubSystem jointSig subSig} {b : ℕ}
    (c : SubBurstCoupling (singleSubSystem ((pushHetMultiSessionEager F).relabel eIn eOut))
      πHat 1 b) (aux : List Bool) :
    ∃ μ₀ : PMF (SystemState (plugSystem ctx (parHetSessionSubSystem F)) ×
        SystemState (plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub πHat))),
      (∀ st ∈ μ₀.support, (stepBurstSimParHetOfJointCoupling ctx eIn eOut c).Rel
        (SchedulerState.initial aux, st.1) (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem (plugSystem ctx (parHetSessionSubSystem F))).eval ∧
      μ₀.map Prod.snd =
        (initSystem (plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub πHat))).eval :=
  exists_init_coupling_plugSystem_of_one ctx
    ((subBurstCouplingParHetToMux F eIn eOut).trans (c.portRouter eIn eOut.symm))
    (fun p => ⟨p.session, p.port, rfl, rfl⟩)
    (fun p => ⟨.inl (), .inl p, rfl, rfl⟩) aux

end BurstCouplings

/-! ### Section 4: Single-slot focusing and absorbed single-hop reduction environment -/

section SlotFocus

variable {Out : Type} [DecidableEq Out] [FinEnum Out] {m : ℕ} {envSig : PortSig}
  {outSig : Out → PortSig} {sig : Fin m → PortSig}

/-- Single-slot focusing `SubContext` isolating `j₀ : Fin m` while running `F i` for `i ≠ j₀`. -/
@[expose] def hetSlotSubCtx (F : (j : Fin m) → PushComponent (sig j)) (j₀ : Fin m) :
    SubContext (hetMultiPortSig sig) (fun i : {k : Fin m // k ≠ j₀} => sig i.val) (sig j₀) where
  comp i := F i.val
  entry := fun ⟨j, p⟩ =>
    if h : j = j₀ then .toSub (h ▸ p) (match h with | rfl => rfl) else .toOuter ⟨j, h⟩ p
  fromNode i q := .toEnv ⟨i.val, q⟩
  fromSub q := .toEnv ⟨j₀, q⟩

private def hetSlotEquiv (j₀ : Fin m) : {k : Fin m // k ≠ j₀} ⊕ Unit ≃ Fin m where
  toFun | .inl k => k.val | .inr () => j₀
  invFun j := if h : j = j₀ then .inr () else .inl ⟨j, h⟩
  left_inv | .inl ⟨_, hk⟩ => dite_eq_right hk | .inr () => dite_eq_left rfl
  right_inv j := by by_cases h : j = j₀ <;> simp [h]

/-- Exact `run` equality at every fuel when focusing slot `j₀` via `hetSlotSubCtx F j₀`. -/
theorem eval_run_plugSystem_hetSlotSubCtx
    (ctx : AmbientContext envSig outSig (hetMultiPortSig sig))
    (F : (j : Fin m) → PushComponent (sig j)) (j₀ : Fin m) (G : PushComponent (sig j₀))
    (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem (ctx.compose (hetSlotSubCtx F j₀)) (singleSubSystem G)) aux fuel).eval =
      (run (plugSystem ctx (parHetSessionSubSystem (Function.update F j₀ G))) aux fuel).eval := by
  rw [eval_run_plugSystem_compose]
  let e := Equiv.sumCongr (Equiv.refl Out) (hetSlotEquiv j₀)
  let s₁ := Sum.elim outSig
    (Sum.elim (fun i : {k : Fin m // k ≠ j₀} => sig i.val) (fun _ : Unit => sig j₀))
  let sub₁ := (hetSlotSubCtx F j₀).plugSub (singleSubSystem G)
  let sub₂ := parHetSessionSubSystem (Function.update F j₀ G)
  have hSig : (fun x => s₁ (e.symm x)) = Sum.elim outSig sig := funext fun x =>
    (show ∀ y, e y = x → s₁ y = Sum.elim outSig sig x by
      rintro (_ | ⟨_, _⟩ | ⟨⟩) rfl <;> rfl) (e.symm x) (e.apply_symm_apply x)
  have hCtx : ∀ {M : Type} (d : CtxDest envSig outSig (hetMultiPortSig sig) M),
      HEq (reindexDest e (plugCtxDest ctx.fromSub sub₁.entry d))
        (plugCtxDest ctx.fromSub sub₂.entry d) := fun d => by
    rcases d with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨⟨j, p⟩, rfl⟩
    · exact reindexDest_toEnv_heq e hSig
    · exact reindexDest_toNode_heq e hSig rfl HEq.rfl
    · dsimp only [plugCtxDest, sub₁, sub₂, SubContext.plugSub, hetSlotSubCtx,
        parHetSessionSubSystem]
      by_cases h : j = j₀
      · subst h
        simp only [↓reduceDIte]
        exact reindexDest_toNode_heq e hSig rfl HEq.rfl
      · simp only [h, ↓reduceDIte]
        exact reindexDest_toNode_heq e hSig rfl HEq.rfl
  have hRet : ∀ q : (hetMultiPortSig sig).OutPort,
      HEq (reindexDest e (plugSubDest (subSig := Sum.elim
          (fun i : {k : Fin m // k ≠ j₀} => sig i.val) (fun _ : Unit => sig j₀))
          ctx.fromSub (.toEnv q rfl)))
        (plugSubDest (subSig := sig) ctx.fromSub (.toEnv q rfl)) := fun q => by
    dsimp only [plugSubDest]
    cases ctx.fromSub q with
    | toEnv _ _ => exact reindexDest_toEnv_heq e hSig
    | toNode _ _ _ => exact reindexDest_toNode_heq e hSig rfl HEq.rfl
  rw [← eval_run_reindexSystem e]
  refine congrArg ProbComp.eval (run_congr_sig hSig (reindexSystem e (plugSystem ctx sub₁))
    (plugSystem ctx sub₂) rfl (fun x => ?_) (fun q => hCtx (ctx.fromEnv q)) (fun x => ?_) aux fuel)
  · refine (show ∀ y, e y = x →
        HEq ((plugSystem ctx sub₁).comp y) ((plugSystem ctx sub₂).comp x) by
      rintro (_ | ⟨k, hk⟩ | ⟨⟩) rfl
      · exact HEq.rfl
      · change HEq (F k) (Function.update F j₀ G k)
        exact heq_of_eq (Function.update_of_ne hk G F).symm
      · change HEq G (Function.update F j₀ G j₀)
        exact heq_of_eq (Function.update_self j₀ G F).symm) (e.symm x) (e.apply_symm_apply x)
  · refine (show ∀ y, e y = x → ∀ (p₁ : (s₁ y).OutPort) p₂, HEq p₁ p₂ →
        HEq (reindexDest e ((plugSystem ctx sub₁).wiring.fromNode y p₁))
          ((plugSystem ctx sub₂).wiring.fromNode x p₂) by
      rintro (o | ⟨k, _⟩ | ⟨⟩) rfl p₁ _ hp <;> cases eq_of_heq hp
      · exact hCtx (ctx.fromOuter o p₁)
      · exact hRet ⟨k, p₁⟩
      · exact hRet ⟨j₀, p₁⟩) (e.symm x) (e.apply_symm_apply x)

/-- Focused single-hop `AmbientContext` for `j₀ : Fin m` over `Game.hybridFamily F₁ F₂ j₀.val`
(`F₂ i` for `i < j₀`, `F₁ i` for `j₀ < i`). -/
abbrev hetSlotCtx (ctx : AmbientContext envSig outSig (hetMultiPortSig sig))
    (F₁ F₂ : (j : Fin m) → PushComponent (sig j)) (j₀ : Fin m) :
    AmbientContext envSig (Sum.elim outSig fun i : {k : Fin m // k ≠ j₀} => sig i.val) (sig j₀) :=
  ctx.compose (hetSlotSubCtx (Game.hybridFamily F₁ F₂ j₀.val) j₀)

/-- Absorbed single-hop reduction environment for slot `j₀` at outer-burst cap `k_out`. -/
@[expose] def hetSlotHopEnv (ctx : AmbientContext envSig outSig (hetMultiPortSig sig))
    (F₁ F₂ : (j : Fin m) → PushComponent (sig j)) (k_out : ℕ) (j₀ : Fin m) :
    EnvComponent (sig j₀).dual :=
  (hetSlotCtx ctx F₁ F₂ j₀).absorbEnv k_out

/-- Sampling-call budget for `hetSlotHopEnv` (via `isBounded_absorbEnv`), bounding `F₂ i` only for
`i < j₀` and `F₁ i` only for `j₀ < i` (never slot `j₀` itself). -/
theorem isBounded_hetSlotHopEnv (ctx : AmbientContext envSig outSig (hetMultiPortSig sig))
    {F₁ F₂ : (j : Fin m) → PushComponent (sig j)} (k_out : ℕ) (j₀ : Fin m) {t : ℕ}
    (hEnv : ctx.env.IsBounded t) (hOut : ∀ o, (ctx.outComp o).IsBounded t)
    (hF₁ : ∀ i : Fin m, j₀ < i → (F₁ i).IsBounded t)
    (hF₂ : ∀ i : Fin m, i < j₀ → (F₂ i).IsBounded t) :
    (hetSlotHopEnv ctx F₁ F₂ k_out j₀).IsBounded (max (FinEnum.card Out + m) k_out * t) := by
  have hcOut : ∀ o, ((hetSlotCtx ctx F₁ F₂ j₀).outComp o).IsBounded t := fun
    | .inl o => hOut o
    | .inr ⟨i, hi⟩ => by
      dsimp only [hetSlotCtx, AmbientContext.compose, hetSlotSubCtx, Game.hybridFamily]
      by_cases hlt : i.val < j₀.val
      · exact (ite_eq_left hlt).symm ▸ hF₂ i hlt
      · exact (ite_eq_right hlt).symm ▸ hF₁ i (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hi))
  have hcard : 1 + FinEnum.card (Out ⊕ {k : Fin m // k ≠ j₀}) = FinEnum.card Out + m := by
    have hsub : Fintype.card {k : Fin m // k ≠ j₀} = m - 1 := by
      rw [Fintype.card_subtype_compl (fun k : Fin m => k = j₀), Fintype.card_fin,
        Fintype.card_unique]
    rw [FinEnum.card_eq_fintypeCard, Fintype.card_sum, ← FinEnum.card_eq_fintypeCard, hsub]
    have := j₀.isLt
    omega
  have hle : max (t + FinEnum.card (Out ⊕ {k : Fin m // k ≠ j₀}) * t) (k_out * t) ≤
      max (FinEnum.card Out + m) k_out * t :=
    max_le ((by rw [← hcard, Nat.add_mul, Nat.one_mul] :
        t + FinEnum.card (Out ⊕ {k : Fin m // k ≠ j₀}) * t = (FinEnum.card Out + m) * t).le.trans
      (Nat.mul_le_mul_right t (le_max_left _ _))) (Nat.mul_le_mul_right t (le_max_right _ _))
  obtain ⟨hi, hh⟩ := isBounded_absorbEnv (hetSlotCtx ctx F₁ F₂ j₀) k_out hEnv hcOut
  exact ⟨hi.mono hle, fun d s => (hh d s).mono hle⟩

end SlotFocus

/-! ### Section 5: Exact `m = 0` collapse and `pushHetMux` fuel-timeout sharpness -/

section Sharpness

private def liftOuterTok {Out Sub : Type} {envSig : PortSig} {outSig : Out → PortSig}
    {subSig : Sub → PortSig} :
    ActiveToken envSig outSig → ActiveToken envSig (Sum.elim outSig subSig)
  | .env d => .env d
  | .node o inp => .node (.inl o) inp

variable {Out Sub₁ Sub₂ : Type} [DecidableEq Out] [FinEnum Out] [DecidableEq Sub₁] [FinEnum Sub₁]
  [DecidableEq Sub₂] [FinEnum Sub₂] {envSig : PortSig} {outSig : Out → PortSig}
  {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}

private theorem eval_run_plugSystem_of_isEmpty_input {bdrySig : PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    (sub₁ : SubSystem bdrySig subSig₁) (sub₂ : SubSystem bdrySig subSig₂)
    (hEmpty : IsEmpty (PortInput bdrySig)) (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem ctx sub₁) aux fuel).eval = (run (plugSystem ctx sub₂) aux fuel).eval := by
  let S₁ := plugSystem ctx sub₁
  let S₂ := plugSystem ctx sub₂
  have hrun (f : ℕ) : ∀ (tok : ActiveToken envSig outSig) t₁ t₂ (s₁ : SystemState S₁)
      (s₂ : SystemState S₂), t₁.output = none → t₂.output = none → t₁.token = liftOuterTok tok →
      t₂.token = liftOuterTok tok → (∀ o, Sum.inl o ∈ t₁.halted ↔ Sum.inl o ∈ t₂.halted) →
      s₁.env = s₂.env → (∀ o, s₁.node (.inl o) = s₂.node (.inl o)) →
      (runFrom S₁ f t₁ s₁).eval.map (·.1.output) = (runFrom S₂ f t₂ s₂).eval.map (·.1.output) := by
    induction f with
    | zero => exact fun _ _ _ _ _ ho₁ ho₂ _ _ _ _ _ => by simp [runFrom_zero, ho₁, ho₂]
    | succ f ih =>
      intro tok t₁ t₂ s₁ s₂ ho₁ ho₂ ht₁ ht₂ hh he hn
      have hd : ∀ {M} (d : CtxDest envSig outSig bdrySig M) (msg : M), ∃ tok',
          ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₁.entry d) msg = liftOuterTok tok' ∧
          ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₂.entry d) msg = liftOuterTok tok' := by
        rintro _ (⟨q, rfl⟩ | ⟨o, q, rfl⟩ | ⟨q, rfl⟩) msg
        exacts [⟨.env (.deliver ⟨q, msg⟩), rfl, rfl⟩, ⟨.node o ⟨q, msg⟩, rfl, rfl⟩,
          (hEmpty.false ⟨q, msg⟩).elim]
      cases tok with
      | env d =>
        rw [runFrom_succ_env S₁ f ho₁ ht₁, runFrom_succ_env S₂ f ho₂ ht₂,
          ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind, PMF.map_bind]
        refine (congrArg (fun e => (ctx.env.handle d e).eval.bind _) he).trans
          (congrArg _ (funext fun ⟨out, _⟩ => ?_))
        cases out with
        | decide _ =>
          rw [runFrom_of_output_isSome S₁ f rfl, runFrom_of_output_isSome S₂ f rfl]
          simp [ProbComp.eval_pure, SchedulerState.stepEnv]
        | emit p msg =>
          obtain ⟨tok', h1, h2⟩ := hd (ctx.fromEnv p) msg
          exact ih tok' _ _ _ _ ho₁ ho₂ h1 h2 hh rfl hn
      | node o inp =>
        by_cases hm : Sum.inl o ∈ t₁.halted
        · rw [runFrom_succ_node_of_mem_halted S₁ f ho₁ ht₁ hm,
            runFrom_succ_node_of_mem_halted S₂ f ho₂ ht₂ ((hh o).mp hm)]
          exact ih (.env .resume) _ _ _ _ ho₁ ho₂ rfl rfl hh he hn
        · rw [runFrom_succ_node S₁ f ho₁ ht₁ hm, runFrom_succ_node S₂ f ho₂ ht₂ (mt (hh o).mpr hm),
            ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind, PMF.map_bind]
          refine (congrArg (fun u => ((ctx.outComp o).handle inp u).eval.bind _) (hn o)).trans
            (congrArg _ (funext fun ⟨out, v⟩ => ?_))
          have hn' (o' : Out) :=
            (Function.update_apply_of_injective s₁.node Sum.inl_injective o v o').trans
              ((congrArg (Function.update · o v o') (funext hn)).trans
                (Function.update_apply_of_injective s₂.node Sum.inl_injective o v o').symm)
          cases out with
          | yield => exact ih (.env .resume) _ _ _ _ ho₁ ho₂ rfl rfl hh he hn'
          | halt => exact ih (.env .resume) _ _ _ _ ho₁ ho₂ rfl rfl
                      (fun o' => by simp [SchedulerState.stepNode, hh o']) he hn'
          | emit p msg =>
            obtain ⟨tok', h1, h2⟩ := hd (ctx.fromOuter o p) msg
            exact ih tok' _ _ _ _ ho₁ ho₂ h1 h2 hh he hn'
  simp only [eval_run, eval_initSystem_plugSystem, pmf_norm, Function.comp_def]
  exact congrArg _ (funext fun e₀ => congrArg _ (funext fun no =>
    (congrArg _ (funext fun a => (PMF.bind_const sub₂.initState.eval _).symm.trans
      (congrArg _ (funext fun b => hrun fuel (.env (.start aux)) (.initial aux) (.initial aux)
        ⟨e₀, fun | .inl o => no o | .inr s => a.node s⟩
        ⟨e₀, fun | .inl o => no o | .inr s => b.node s⟩ rfl rfl rfl rfl
        (fun _ => by simp [SchedulerState.initial]) rfl (fun _ => rfl))))).trans
      (PMF.bind_const sub₁.initState.eval _)))

/-- **`m = 0` exact collapse on `hetMultiPortSig`**: any two subsystems agree at every fuel. -/
theorem eval_run_plugSystem_hetMulti_zero {sig : Fin 0 → PortSig}
    (ctx : AmbientContext envSig outSig (hetMultiPortSig sig))
    (sub₁ : SubSystem (hetMultiPortSig sig) subSig₁)
    (sub₂ : SubSystem (hetMultiPortSig sig) subSig₂) (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem ctx sub₁) aux fuel).eval = (run (plugSystem ctx sub₂) aux fuel).eval :=
  eval_run_plugSystem_of_isEmpty_input ctx sub₁ sub₂ ⟨fun ⟨p, _⟩ => p.session.elim0⟩ aux fuel

/-- **`m = 0` exact collapse on `hetJointPortSig`**: empty payload forces any two subsystems to
agree at every fuel with factor `1` (no `EntersNode` premise). -/
theorem eval_run_plugSystem_hetJoint_zero {sig : Fin 0 → PortSig}
    (ctx : AmbientContext envSig outSig (hetJointPortSig sig))
    (sub₁ : SubSystem (hetJointPortSig sig) subSig₁)
    (sub₂ : SubSystem (hetJointPortSig sig) subSig₂) (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem ctx sub₁) aux fuel).eval = (run (plugSystem ctx sub₂) aux fuel).eval :=
  eval_run_plugSystem_of_isEmpty_input ctx sub₁ sub₂ ⟨fun ⟨_, msg⟩ => msg.session.elim0⟩ aux fuel

/-- Exact threshold law from boundary outputs `none` at `T` and `some b` at `T + 1`. -/
theorem eval_run_eq_ite_of_threshold {N : Type} [DecidableEq N] [FinEnum N] {eSig : PortSig}
    {nSig : N → PortSig} (S : TypedSystem eSig nSig) (aux : List Bool) (T fuel : ℕ) (b : Bool)
    (hAt : ∀ d : Bool, (run S aux (T + d.toNat)).eval = PMF.pure (if d then some b else none)) :
    (run S aux fuel).eval = if T + 1 ≤ fuel then PMF.pure (some b) else PMF.pure none := by
  split_ifs with hf
  · exact (eval_run_eq_of_none_eq_zero S aux (by simpa using congrArg (· none) (hAt true))
      hf).trans (hAt true)
  · exact PMF.ext_of_apply_some fun c => by
      simpa [show (run S aux T).eval = PMF.pure none from hAt false] using
        eval_run_some_mono S aux (show fuel ≤ T by omega) c

variable {m : ℕ} {sig : Fin m → PortSig}

private theorem probe_loop_eq {Node : Type} [DecidableEq Node] {nodeSig : Node → PortSig}
    (sub : SubSystem (hetMultiPortSig sig) nodeSig) (j₀ : Fin m) (p : (sig j₀).InPort)
    (msg : (sig j₀).inMsg p) (q c : ℕ) (Inv : ((i : Node) → (sub.comp i).State) → Prop) :
    let S := sub.close (hetRepeatProbeEnv j₀ p msg q)
    (∀ f ts (st : SystemState S) res, ts.output = none → ts.halted = ∅ → Inv st.node →
      ts.token = ActiveToken.ofDest (sub.entry ⟨j₀, p⟩) msg →
      (∀ d ts' (st' : SystemState S), ts'.output = none → ts'.halted = ∅ → Inv st'.node →
        ts'.token = .env (.deliver d) → st'.env = st.env →
        (runFrom S f ts' st').eval.map (·.1.output) = PMF.pure res) →
      (runFrom S (f + c) ts st).eval.map (·.1.output) = PMF.pure res) →
    ∀ (r : ℕ) (done : Bool) d ts (st : SystemState S), d ≠ .resume → ts.output = none →
      ts.halted = ∅ → ts.token = .env d → Inv st.node → st.env = r →
      (runFrom S ((c + 1) * r + done.toNat) ts st).eval.map (·.1.output) =
        PMF.pure (if done then some true else none) := by
  intro S hRound r
  induction r with
  | zero =>
    rintro (_ | _) d ts st hd ho _ ht _ he
    · simp [runFrom_zero, ho]
    · rw [show (c + 1) * 0 + true.toNat = 0 + 1 from rfl, runFrom_succ_env_of_pure S 0 ho ht
        (out := .decide true) (e' := (0 : ℕ))
        (by cases d <;> first | exact (hd rfl).elim | exact congrArg _ he)]
      simp [runFrom_zero, ProbComp.eval_pure, SchedulerState.stepEnv]
  | succ r ih =>
    intro done d ts st hd ho hhal ht hInv he
    rw [show (c + 1) * (r + 1) + done.toNat = (((c + 1) * r + done.toNat) + c) + 1 by ring,
      runFrom_succ_env_of_pure S _ ho ht (out := .emit ⟨j₀, p⟩ msg) (e' := r)
        (by cases d <;> first | exact (hd rfl).elim | exact congrArg _ he)]
    exact hRound _ _ { st with env := r } _ ho hhal hInv rfl fun d' ts' st' ho' hh' hI' ht' hse =>
      ih done (.deliver d') ts' st' (by simp) ho' hh' ht' hI' hse

/-- **Exact `pushHetMux` fuel-timeout sharpness**: if slot `j₀` always emits on `(p, msg)`,
`hetRepeatProbeEnv` finishes at exact fuel `2 * q + 1` (parallel) vs. `4 * q + 1` (`pushHetMux`),
giving advantage `1` on `[2 * q + 1, 4 * q]` (`f_par * 3` is sufficient, not minimal). -/
theorem eval_run_pushHetMux_fuel_sharp (F : (j : Fin m) → PushComponent (sig j)) (j₀ : Fin m)
    (p : (sig j₀).InPort) (msg : (sig j₀).inMsg p)
    (hEmit : ∀ st, ∀ y ∈ ((F j₀).handle ⟨p, msg⟩ st).eval.support, ∃ qp vp, y.1 = .emit qp vp)
    (q : ℕ) (aux : List Bool) (fuel : ℕ) :
    let sPar := (parHetSessionSubSystem F).close (hetRepeatProbeEnv j₀ p msg q)
    let sMux := ((pushHetMux sig).plugSub (singleSubSystem ((pushHetMultiSession F).relabel
      (hetMuxInputEquiv sig) (hetMuxOutputEquiv sig)))).close (hetRepeatProbeEnv j₀ p msg q)
    (run sPar aux fuel).eval = (if 2 * q + 1 ≤ fuel then PMF.pure (some true) else PMF.pure none) ∧
    (run sMux aux fuel).eval = (if 4 * q + 1 ≤ fuel then PMF.pure (some true) else PMF.pure none) ∧
    (2 * q + 1 ≤ fuel → fuel ≤ 4 * q →
      Game.advantage (typedPushGame sPar aux fuel) (typedPushGame sMux aux fuel) = 1) := by
  intro sPar sMux
  have hP := eval_run_eq_ite_of_threshold sPar aux (2 * q) fuel true fun done => by
    rw [eval_run, eval_initSystem]
    simp only [sPar, SubSystem.close, hetRepeatProbeEnv, EnvComponent.ofPure,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine (congrArg _ (funext fun _ => probe_loop_eq (parHetSessionSubSystem F) j₀ p msg q 1
      (fun _ => True) (fun f ts st res ho hhal _ ht hk => ?_) q done (.start aux) (.initial aux) _
      (by simp) rfl rfl rfl trivial rfl)).trans (PMF.bind_const _ _)
    rw [runFrom_succ_node sPar f ho ht (by simp [hhal]), ProbComp.eval_bind, PMF.map_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure res) fun ⟨o, s'⟩ hy => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨qp, vp, rfl⟩ := hEmit _ (o, s') hy
    exact hk ⟨⟨j₀, qp⟩, vp⟩ _ _ ho hhal trivial rfl rfl
  have hM := eval_run_eq_ite_of_threshold sMux aux (4 * q) fuel true fun done => by
    rw [run, ProbComp.eval_map, eval_runFull_of_pure_init sMux aux _
      ⟨q, fun | .inl () => () | .inr () => ⟨fun _ => none, ∅⟩⟩ rfl (fun | .inl () | .inr () => rfl)]
    let subMux := (pushHetMux sig).plugSub (singleSubSystem
      ((pushHetMultiSession F).relabel (hetMuxInputEquiv sig) (hetMuxOutputEquiv sig)))
    refine probe_loop_eq subMux j₀ p msg q 3 (fun nd => (nd (.inr ())).halted = ∅)
      (fun f ts st res ho hhal hInv ht hk => ?_) q done (.start aux) (.initial aux) _
      (by simp) rfl rfl rfl rfl rfl
    let ts₁ := ts.stepNode sMux.wiring (.inl ()) (.emit (.inl ()) ⟨j₀, ⟨p, msg⟩⟩)
    have hnh : ∀ x, x ∉ ts.halted := by simp [hhal]
    rw [show f + 3 = (f + 1 + 1) + 1 from rfl,
      runFrom_succ_node_of_pure sMux (f + 1 + 1) (i := .inl ()) ho ht (hnh _)
        (out := .emit (.inl ()) ⟨j₀, ⟨p, msg⟩⟩) (s' := ()) rfl,
      runFrom_succ_node sMux (f + 1) (ts := ts₁) (i := .inr ()) ho rfl (hnh _),
      SystemState.updateNode_node_ne st (i := .inl ()) (j := .inr ()) Sum.inr_ne_inl (),
      ProbComp.eval_bind, PMF.map_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure res) fun ⟨o, s'⟩ hy => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [sMux, SubSystem.close, SubContext.plugSub, singleSubSystem, Sum.elim_inr,
      PushComponent.relabel, pushHetMultiSession, hetMuxInputEquiv, Equiv.coe_fn_symm_mk] at hy
    rw [ite_eq_right (show j₀ ∉ (st.node (.inr ())).halted by simp [hInv])] at hy
    supp_cases hy with ⟨⟨o₁, s₁⟩, ⟨st₀, _, ⟨o₀, st'⟩, hF, h1'⟩, h2'⟩
    obtain ⟨qp, vp, rfl⟩ := hEmit st₀ (o₀, st') hF
    rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
    let ts₂ := ts₁.stepNode sMux.wiring (.inr ()) (.emit () ⟨j₀, ⟨qp, vp⟩⟩)
    let s'₂ : (sMux.comp (.inr ())).State :=
      ⟨Function.update (st.node (.inr ())).sessions j₀ (some st'), (st.node (.inr ())).halted⟩
    let st₂ := (st.updateNode (.inl ()) ()).updateNode (.inr ()) s'₂
    change (runFrom sMux (f + 1) ts₂ st₂).eval.map (·.1.output) = PMF.pure res
    rw [runFrom_succ_node_of_pure sMux f (ts := ts₂) (i := .inl ()) ho rfl (hnh _)
      (out := .emit (.inr ⟨j₀, qp⟩) vp) (s' := ()) rfl]
    exact hk ⟨⟨j₀, qp⟩, vp⟩ _ _ ho hhal ((congrArg PushHetSessionState.halted
      ((SystemState.updateNode_node_ne st₂ (i := .inl ()) (j := .inr ()) Sum.inr_ne_inl ()).trans
        (SystemState.updateNode_node_self (st.updateNode (.inl ()) ()) (.inr ()) s'₂))).trans hInv)
      rfl rfl
  refine ⟨hP, hM, fun h1 h2 => ?_⟩
  rw [← NNReal.coe_inj, Game.coe_advantage]
  simp [Game.coe_succProbability, eval_typedPushGame_true, hP, hM, h1,
    show ¬ 4 * q + 1 ≤ fuel by omega]

end Sharpness

end Cslib.Crypto.Protocols.UC.TypedPush
