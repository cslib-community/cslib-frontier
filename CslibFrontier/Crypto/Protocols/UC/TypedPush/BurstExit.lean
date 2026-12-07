/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Core
public import Mathlib.Data.Fintype.BigOperators

/-!
# Subsystem Boundary Routing and Automatic Reactive Burst-Exit Bounds for `UC.TypedPush`

This module defines the closed-subsystem boundary routing vocabulary (`SubWiring`, `SubCompState`,
`SubToken`, `SubExitsWithin`) on top of `TypedPush.Core`'s `PortSig.dual`, `WireDest`, and
`ActiveToken`, together with local reactive-time cascade budgets (`CascadeSpec`,
`PushComponent.CascadeBounded`, `SubReactiveWiring`) for `Cslib.Crypto.Protocols.UC.TypedPush`,
**without** Canetti's cumulative import tokens ([Canetti2020], §3.2):

* `SubWiring` routes each internal node output through `WireDest extSig.dual subSig`: `.toEnv`
  exits the subsystem on an output port of `extSig`, while `.toNode` routes internally within
  `Sub`.
* `SubCompState` pairs internal component states with `halted : Finset Sub`, intentionally omitting
  `SchedulerState`'s `env`, `token`, `trace`, `wireLog`, and `output` fields because an
  encapsulated subsystem has no outer `EnvComponent` state and records no scheduler transcript log
  or decision bit across a single burst; `SubToken` packages the `ActiveToken.node` payload and
  connects directly to `ActiveToken` via `SubToken.toActiveToken` and `SubToken.ofActiveToken?`.
* Each `PushComponent` classifies its local ports into trigger/reply inputs and sub-call/return
  outputs via `CascadeSpec` (`isReplyIn`, `isCallOut`) and tracks per-component reply-round
  budgets via `PushComponent.CascadeBounded`.
* Any finite static subsystem `(sub, Wsub)` whose internal `.toNode` edges respect a strict rank
  hierarchy (`SubReactiveWiring`) exits every internal activation cascade within
  `reactiveBurstFuel rank t R` steps (`reactiveBurstFuel rank t R - 1` internal `.toNode` hops
  plus exit) while preserving its componentwise invariant (`subExitsWithin_of_subReactiveWiring`).

**Scope:** this module lands the self-contained rank-budget burst-exit definitions and theorem
over `SubWiring`/`SubCompState`/`SubExitsWithin`; `SubExitsWithin` is not yet bridged to
`TypedPush.Link`'s `runFrom` / `step` here. Downstream global reactive-time termination, `PushRole`
specialization, and subsystem encapsulation consumers are tracked in `#8377`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.SubWiring`, `SubCompState`, `SubToken`,
  `SubToken.toActiveToken`, `SubToken.ofActiveToken?`, `SubExitsWithin`: closed subsystem boundary
  wiring (`WireDest extSig.dual subSig`), encapsulated node/halted state, `ActiveToken.node`
  token adapters, and finite-step internal exit predicate.
* `Cslib.Crypto.Protocols.UC.TypedPush.CascadeSpec`, `leafCascadeSpec`,
  `PushComponent.CascadeBounded`: local port cascade classifications and per-component budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.SubReactiveWiring`, `rankBudget`, `reactiveBurstFuel`:
  rank-respecting internal subsystem wiring predicate and explicit burst step budget.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.TypedPush.SubToken.ofActiveToken?_toActiveToken`,
  `SubToken.toActiveToken_ofDest_toNode`, `SubToken.ofActiveToken?_ofDest`: `ActiveToken` and
  `ActiveToken.ofDest` bridge lemmas for `SubToken` and `WireDest extSig.dual subSig`.
* `Cslib.Crypto.Protocols.UC.TypedPush.SubExitsWithin.of_mem_halted`,
  `SubExitsWithin.step`: halted-node and single-step constructors for `SubExitsWithin`.
* `Cslib.Crypto.Protocols.UC.TypedPush.PushComponent.cascadeBounded_leaf`: zero-budget
  `CascadeBounded` witness for leaf components making no sub-calls.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.subExitsWithin_of_subReactiveWiring`: automatic internal
  subsystem exit bound within `reactiveBurstFuel rank t R` steps.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation)
  and §3.2 (import-bounded runtime motivation).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

/-! ### Section 1: Minimal subsystem boundary routing and exit predicate -/

section SubsystemBoundary

/-- Internal output wiring of a subsystem `Sub` exiting to external boundary `extSig` via
`WireDest extSig.dual subSig`: `.toEnv` exits on `extSig.OutPort`, while `.toNode` routes
internally within `Sub`. -/
structure SubWiring {Sub : Type} (extSig : PortSig) (subSig : Sub → PortSig) : Type where
  /-- Output routing from each internal node either out to `extSig.OutPort` (`toEnv`) or
  internally within `Sub` (`toNode`). -/
  fromSub : (i : Sub) → (p : (subSig i).OutPort) →
    WireDest extSig.dual subSig ((subSig i).outMsg p)

/-- Private encapsulated state of a subsystem: internal node states together with the set of
halted internal components (omitting `SchedulerState`'s `env`, `token`, `trace`, `wireLog`, and
`output` fields since an encapsulated subsystem has no outer environment state or log). -/
structure SubCompState {Sub : Type} {subSig : Sub → PortSig}
    (sub : (i : Sub) → PushComponent (subSig i)) : Type where
  /-- Local states of all internal components. -/
  node : (i : Sub) → (sub i).State
  /-- Internal components that have halted. -/
  halted : Finset Sub

/-- An in-flight internal activation token within subsystem `Sub` (the `ActiveToken.node` payload
of `Core.lean`). -/
structure SubToken {Sub : Type} (subSig : Sub → PortSig) : Type where
  /-- Active internal component holding the token. -/
  node : Sub
  /-- Typed local input delivered to `node`. -/
  input : PortInput (subSig node)

/-- Embed a subsystem token directly as `ActiveToken.node tok.node tok.input`. -/
@[expose] def SubToken.toActiveToken {Sub : Type} {subSig : Sub → PortSig}
    (envSig : PortSig) (tok : SubToken subSig) : ActiveToken envSig subSig :=
  .node tok.node tok.input

/-- Recover a `SubToken` when an `ActiveToken` targets an internal node (`none` on `.env`). -/
@[expose] def SubToken.ofActiveToken? {Sub : Type} {envSig : PortSig} {subSig : Sub → PortSig} :
    ActiveToken envSig subSig → Option (SubToken subSig)
  | .env _ => none
  | .node target input => some ⟨target, input⟩

@[simp] theorem SubToken.ofActiveToken?_toActiveToken {Sub : Type} {subSig : Sub → PortSig}
    (envSig : PortSig) (tok : SubToken subSig) :
    SubToken.ofActiveToken? (tok.toActiveToken envSig) = some tok := rfl

theorem SubToken.toActiveToken_ofDest_toNode {Sub : Type} {envSig : PortSig}
    {subSig : Sub → PortSig} {M : Type} {dst : Sub} {q : (subSig dst).InPort}
    {heq : (subSig dst).inMsg q = M} {msg : M} :
    (⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ : SubToken subSig).toActiveToken envSig =
      ActiveToken.ofDest (.toNode dst q heq : WireDest envSig subSig M) msg := rfl

theorem SubToken.ofActiveToken?_ofDest {Sub : Type} {extSig : PortSig} {subSig : Sub → PortSig}
    {M : Type} (dest : WireDest extSig.dual subSig M) (msg : M) :
    SubToken.ofActiveToken? (ActiveToken.ofDest dest msg) =
      match dest with
      | .toEnv _ _ => none
      | .toNode dst q heq => some ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ := by
  cases dest <;> rfl

/-- Internal termination predicate: every burst inside `Sub` starting at `(tok, cs)` exits within
`k` activations (`k - 1` internal `.toNode` hops plus exit) and preserves `Inv` upon exit. -/
@[expose] def SubExitsWithin {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    (sub : (i : Sub) → PushComponent (subSig i)) (Wsub : SubWiring extSig subSig)
    (Inv : SubCompState sub → Prop) : ℕ → SubToken subSig → SubCompState sub → Prop
  | 0, _, _ => False
  | k + 1, tok, cs =>
    if tok.node ∈ cs.halted then Inv cs
    else ∀ out s',
      (out, s') ∈ ((sub tok.node).handle tok.input (cs.node tok.node)).eval.support →
      let cs' : SubCompState sub := { cs with node := Function.update cs.node tok.node s' }
      match out with
      | .yield => Inv cs'
      | .halt => Inv { cs' with halted := insert tok.node cs'.halted }
      | .emit p msg =>
        match Wsub.fromSub tok.node p with
        | .toEnv _ _ => Inv cs'
        | .toNode dst q heq =>
          SubExitsWithin sub Wsub Inv k ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ cs'

/-- A halted internal node exits immediately, preserving `Inv cs`. -/
theorem SubExitsWithin.of_mem_halted {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {Inv : SubCompState sub → Prop} {k : ℕ} {tok : SubToken subSig} {cs : SubCompState sub}
    (h : tok.node ∈ cs.halted) (hInv : Inv cs) :
    SubExitsWithin sub Wsub Inv (k + 1) tok cs := by
  simp only [SubExitsWithin, h, ↓reduceIte]
  exact hInv

/-- A live internal node exits or takes one `.toNode` hop within remaining budget `k`. -/
theorem SubExitsWithin.step {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {Inv : SubCompState sub → Prop} {k : ℕ} {tok : SubToken subSig} {cs : SubCompState sub}
    (hh : tok.node ∉ cs.halted)
    (h : ∀ out s',
      (out, s') ∈ ((sub tok.node).handle tok.input (cs.node tok.node)).eval.support →
      let cs' : SubCompState sub := { cs with node := Function.update cs.node tok.node s' }
      match out with
      | .yield => Inv cs'
      | .halt => Inv { cs' with halted := insert tok.node cs'.halted }
      | .emit p msg =>
        match Wsub.fromSub tok.node p with
        | .toEnv _ _ => Inv cs'
        | .toNode dst q heq =>
          SubExitsWithin sub Wsub Inv k ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ cs') :
    SubExitsWithin sub Wsub Inv (k + 1) tok cs := by
  simp only [SubExitsWithin, hh, ↓reduceIte]
  exact h

end SubsystemBoundary

/-! ### Section 2: Cascade specifications, reactive subsystem wiring, and exit bounds -/

section ReactiveCascade

/-- Classification of a `PushComponent`'s local ports into trigger/reply inputs and sub-call/return
outputs, preventing mutual ping-pong without runtime import tokens. -/
structure CascadeSpec (sig : PortSig) : Type where
  /-- `true` on input ports receiving replies to an outstanding sub-call; `false` on fresh
  trigger/call input ports. -/
  isReplyIn : sig.InPort → Bool
  /-- `true` on output ports issuing a sub-call downward; `false` on return/exit output ports. -/
  isCallOut : sig.OutPort → Bool

/-- Trivial leaf `CascadeSpec` for protocols or stateless forwarders making no sub-calls. -/
@[expose] def leafCascadeSpec (sig : PortSig) : CascadeSpec sig where
  isReplyIn _ := false
  isCallOut _ := false

/-- **Reactive-time cascade budget `t` for a `PushComponent`**: starting from `Inv t s₀`, fresh
trigger inputs (`isReplyIn = false`) restore `Inv t s'`, while reply inputs (`isReplyIn = true`)
either consume `1` round budget (`1 ≤ k ∧ Inv (k - 1) s'`) when issuing a sub-call
(`isCallOut = true`) or restore `Inv t s'` when returning, yielding, or halting. -/
@[expose] def PushComponent.CascadeBounded {sig : PortSig} (C : PushComponent sig)
    (spec : CascadeSpec sig) (t : ℕ) : Prop :=
  ∃ Inv : ℕ → C.State → Prop,
    (∀ s₀ ∈ C.init.eval.support, Inv t s₀) ∧
    (∀ {k₁ k₂ s}, k₁ ≤ k₂ → Inv k₁ s → Inv k₂ s) ∧
    (∀ {k s inp out s'}, Inv k s → (out, s') ∈ (C.handle inp s).eval.support →
      if spec.isReplyIn inp.1 then
        match out with
        | .emit q _ => if spec.isCallOut q then 1 ≤ k ∧ Inv (k - 1) s' else Inv t s'
        | _ => Inv t s'
      else Inv t s')

/-- Every `PushComponent` is trivially `CascadeBounded (leafCascadeSpec sig) 0`. -/
theorem PushComponent.cascadeBounded_leaf {sig : PortSig} (C : PushComponent sig) :
    C.CascadeBounded (leafCascadeSpec sig) 0 :=
  ⟨fun _ _ => True, fun _ _ => trivial, fun _ h => h, fun _ _ => trivial⟩

/-- Internal subsystem wiring respects `rank` and `specs`: every `.toNode` edge from a sub-call
port targets a strictly lower-ranked trigger port, and every `.toNode` edge from a return port
targets a strictly higher-ranked reply port. `.toEnv` exits are unrestricted. -/
@[expose] def SubReactiveWiring {Sub : Type} {extSig : PortSig} {subSig : Sub → PortSig}
    (Wsub : SubWiring extSig subSig) (specs : (i : Sub) → CascadeSpec (subSig i))
    (rank : Sub → ℕ) : Prop :=
  ∀ (i : Sub) (p : (subSig i).OutPort),
    match Wsub.fromSub i p with
    | .toEnv _ _ => True
    | .toNode dst r _ =>
      if (specs i).isCallOut p then
        rank dst < rank i ∧ (specs dst).isReplyIn r = false
      else
        rank i < rank dst ∧ (specs dst).isReplyIn r = true

/-- Sum of budgets `k i` across all nodes of rank `r`. -/
@[expose] def rankBudget {Node : Type} [Fintype Node] (rank k : Node → ℕ) (r : ℕ) : ℕ :=
  ∑ i : Node, if rank i = r then k i else 0

/-- Worst-case step budget for one non-environment cascade starting at rank `≤ r`. -/
@[expose] def reactiveBurstFuel {Node : Type} [Fintype Node] (rank t : Node → ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => (1 + reactiveBurstFuel rank t r) * (rankBudget rank t (r + 1) + 1) + 1

private theorem rankBudget_le_of_le {Node : Type} [Fintype Node] (rank k t : Node → ℕ) (r : ℕ)
    (hle : ∀ i, rank i = r → k i ≤ t i) : rankBudget rank k r ≤ rankBudget rank t r := by
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · exact hle i h
  · exact le_rfl

private theorem rankBudget_update_sub_one {Node : Type} [DecidableEq Node] [Fintype Node]
    (rank k : Node → ℕ) {i : Node} {r : ℕ} (hri : rank i = r) (hpos : 1 ≤ k i) :
    rankBudget rank (Function.update k i (k i - 1)) r + 1 = rankBudget rank k r := by
  have hL := Finset.add_sum_erase Finset.univ
    (fun j : Node => if rank j = r then Function.update k i (k i - 1) j else 0)
    (Finset.mem_univ i)
  have hR := Finset.add_sum_erase Finset.univ
    (fun j : Node => if rank j = r then k j else 0) (Finset.mem_univ i)
  have hSum : ∑ j ∈ Finset.univ.erase i,
        (if rank j = r then Function.update k i (k i - 1) j else 0) =
      ∑ j ∈ Finset.univ.erase i, (if rank j = r then k j else 0) :=
    Finset.sum_congr rfl fun j hj => by
      simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  dsimp only [rankBudget]
  rw [← hL, ← hR, hSum, hri]
  simp only [↓reduceIte, Function.update_self]
  omega

private theorem rankBudget_pos_of_mem {Node : Type} [Fintype Node] (rank k : Node → ℕ)
    {i : Node} {r : ℕ} (hri : rank i = r) (hpos : 1 ≤ k i) : 1 ≤ rankBudget rank k r := by
  have hle := Finset.single_le_sum (f := fun j : Node => if rank j = r then k j else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [hri, ↓reduceIte] at hle
  exact Nat.le_trans hpos hle

section SubBurstProof

private structure SubCascadeWitness {Sub : Type} {extSig : PortSig} {subSig : Sub → PortSig}
    (sub : (i : Sub) → PushComponent (subSig i)) (Wsub : SubWiring extSig subSig)
    (specs : (i : Sub) → CascadeSpec (subSig i)) (rank t : Sub → ℕ) : Type where
  Inv : (i : Sub) → ℕ → (sub i).State → Prop
  mono : ∀ i {k₁ k₂ s}, k₁ ≤ k₂ → Inv i k₁ s → Inv i k₂ s
  step : ∀ i {k s inp out s'}, Inv i k s →
    (out, s') ∈ ((sub i).handle inp s).eval.support →
    if (specs i).isReplyIn inp.1 then
      match out with
      | .emit q _ => if (specs i).isCallOut q then 1 ≤ k ∧ Inv i (k - 1) s' else Inv i (t i) s'
      | _ => Inv i (t i) s'
    else Inv i (t i) s'
  wiring : SubReactiveWiring Wsub specs rank

private def SubRankInv {Sub : Type} {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ) (cs : SubCompState sub) : Prop :=
  ∀ j, rank j ≤ r → ∃ kj ≤ t j, cw.Inv j kj (cs.node j)

private def SubRankExits {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    (sub : (i : Sub) → PushComponent (subSig i)) (Wsub : SubWiring extSig subSig)
    (rank : Sub → ℕ) (r : ℕ)
    (Post : SubCompState sub → Prop)
    (Cont : SubToken subSig → SubCompState sub → Prop) :
    ℕ → SubToken subSig → SubCompState sub → Prop
  | 0, _, _ => False
  | k + 1, tok, cs =>
    if tok.node ∈ cs.halted then Post cs
    else ∀ out s',
      (out, s') ∈ ((sub tok.node).handle tok.input (cs.node tok.node)).eval.support →
      let cs' : SubCompState sub := { cs with node := Function.update cs.node tok.node s' }
      match out with
      | .yield => Post cs'
      | .halt => Post { cs' with halted := insert tok.node cs'.halted }
      | .emit p msg =>
        match Wsub.fromSub tok.node p with
        | .toEnv _ _ => Post cs'
        | .toNode dst q heq =>
          if r < rank dst then Cont ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ cs'
          else SubRankExits sub Wsub rank r Post Cont k ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ cs'

private theorem subRankExits_of_mem_halted {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {rank : Sub → ℕ} {r : ℕ} {Post : SubCompState sub → Prop}
    {Cont : SubToken subSig → SubCompState sub → Prop} {k : ℕ}
    {tok : SubToken subSig} {cs : SubCompState sub}
    (hh : tok.node ∈ cs.halted) (h : Post cs) :
    SubRankExits sub Wsub rank r Post Cont (k + 1) tok cs := by
  simp only [SubRankExits, hh, ↓reduceIte]
  exact h

private theorem subRankExits_step {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {rank : Sub → ℕ} {r : ℕ} {Post : SubCompState sub → Prop}
    {Cont : SubToken subSig → SubCompState sub → Prop} {k : ℕ}
    {tok : SubToken subSig} {cs : SubCompState sub}
    (hh : tok.node ∉ cs.halted)
    (h : ∀ out s',
      (out, s') ∈ ((sub tok.node).handle tok.input (cs.node tok.node)).eval.support →
      let cs' : SubCompState sub := { cs with node := Function.update cs.node tok.node s' }
      match out with
      | .yield => Post cs'
      | .halt => Post { cs' with halted := insert tok.node cs'.halted }
      | .emit p msg =>
        match Wsub.fromSub tok.node p with
        | .toEnv _ _ => Post cs'
        | .toNode dst q heq =>
          if r < rank dst then Cont ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ cs'
          else SubRankExits sub Wsub rank r Post Cont k ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ cs') :
    SubRankExits sub Wsub rank r Post Cont (k + 1) tok cs := by
  simp only [SubRankExits, hh, ↓reduceIte]
  exact h

private abbrev SubStageExits {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    (pAbove : SubCompState sub → Prop) (m : ℕ)
    (tok : SubToken subSig) (cs : SubCompState sub) : Prop :=
  SubRankExits sub Wsub rank r
    (fun cs' => pAbove cs' ∧ SubRankInv cw r cs')
    (fun tok' cs' => pAbove cs' ∧ SubRankInv cw r cs' ∧
      r < rank tok'.node ∧ (specs tok'.node).isReplyIn tok'.input.1 = true)
    m tok cs

private abbrev SubReplyIH {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    (pAbove : SubCompState sub → Prop) (Ssum : ℕ) : Prop :=
  ∀ k tok cs, rankBudget rank k (r + 1) = Ssum → rank tok.node = r + 1 →
    (specs tok.node).isReplyIn tok.input.1 = true → pAbove cs →
    (∀ j, rank j = r + 1 → k j ≤ t j ∧ cw.Inv j (k j) (cs.node j)) →
    SubRankInv cw r cs →
    SubStageExits cw (r + 1) pAbove ((1 + reactiveBurstFuel rank t r) * Ssum + 1) tok cs

private theorem subRankExits_mono {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {rank : Sub → ℕ} {r : ℕ} {Post : SubCompState sub → Prop}
    {Cont : SubToken subSig → SubCompState sub → Prop} {k₁ k₂ : ℕ}
    {tok : SubToken subSig} {cs : SubCompState sub}
    (hle : k₁ ≤ k₂) (h : SubRankExits sub Wsub rank r Post Cont k₁ tok cs) :
    SubRankExits sub Wsub rank r Post Cont k₂ tok cs := by
  induction k₁ generalizing k₂ tok cs with
  | zero => exact h.elim
  | succ k₁ ih =>
    obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
    by_cases hh : tok.node ∈ cs.halted
    · simp only [SubRankExits, hh, ↓reduceIte] at h ⊢
      exact h
    · simp only [SubRankExits, hh, ↓reduceIte] at h
      refine subRankExits_step hh fun out s' hmem => ?_
      have hst := h out s' hmem
      cases out with
      | yield | halt => exact hst
      | emit p msg =>
        cases hw : Wsub.fromSub tok.node p with
        | toEnv q heq =>
          simp only [hw] at hst ⊢
          exact hst
        | toNode dst q heq =>
          simp only [hw] at hst ⊢
          by_cases hgt : r < rank dst
          · simp only [hgt, ↓reduceIte] at hst ⊢
            exact hst
          · simp only [hgt, ↓reduceIte] at hst ⊢
            exact ih (by omega) hst

private theorem subRankExits_compose {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {rank : Sub → ℕ} {r₁ r₂ : ℕ} (hrr : r₁ ≤ r₂)
    {Post₁ Post₂ : SubCompState sub → Prop}
    {Cont₁ Cont₂ : SubToken subSig → SubCompState sub → Prop} {k₁ k₂ : ℕ}
    {tok : SubToken subSig} {cs : SubCompState sub}
    (h₁ : SubRankExits sub Wsub rank r₁ Post₁ Cont₁ k₁ tok cs)
    (hPost : ∀ cs', Post₁ cs' → Post₂ cs')
    (hCont₂ : ∀ tok' cs', Cont₁ tok' cs' → r₂ < rank tok'.node → Cont₂ tok' cs')
    (hCont₁ : ∀ tok' cs', Cont₁ tok' cs' → r₁ < rank tok'.node → rank tok'.node ≤ r₂ →
      SubRankExits sub Wsub rank r₂ Post₂ Cont₂ k₂ tok' cs') :
    SubRankExits sub Wsub rank r₂ Post₂ Cont₂ (k₁ + k₂) tok cs := by
  induction k₁ generalizing tok cs with
  | zero => exact h₁.elim
  | succ k₁ ih =>
    rw [Nat.succ_add]
    by_cases hh : tok.node ∈ cs.halted
    · simp only [SubRankExits, hh, ↓reduceIte] at h₁
      exact subRankExits_of_mem_halted hh (hPost _ h₁)
    · simp only [SubRankExits, hh, ↓reduceIte] at h₁
      refine subRankExits_step hh fun out s' hmem => ?_
      have hst := h₁ out s' hmem
      cases out with
      | yield | halt => exact hPost _ hst
      | emit p msg =>
        cases hw : Wsub.fromSub tok.node p with
        | toEnv q heq =>
          simp only [hw] at hst ⊢
          exact hPost _ hst
        | toNode dst q heq =>
          simp only [hw] at hst ⊢
          by_cases hgt₁ : r₁ < rank dst <;> by_cases hgt₂ : r₂ < rank dst
          · simp only [hgt₁, hgt₂, ↓reduceIte] at hst ⊢
            exact hCont₂ _ _ hst hgt₂
          · simp only [hgt₁, hgt₂, ↓reduceIte] at hst ⊢
            exact subRankExits_mono (Nat.le_add_left k₂ k₁)
              (hCont₁ _ _ hst hgt₁ (Nat.not_lt.mp hgt₂))
          · exact absurd (lt_of_le_of_lt hrr hgt₂) hgt₁
          · simp only [hgt₁, hgt₂, ↓reduceIte] at hst ⊢
            exact ih hst

private theorem subRankExits_to_subExitsWithin {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {rank : Sub → ℕ} {R k : ℕ} (hTop : ∀ i, rank i ≤ R)
    {Post : SubCompState sub → Prop} {tok : SubToken subSig} {cs : SubCompState sub}
    (h : SubRankExits sub Wsub rank R Post (fun _ _ => False) k tok cs) :
    SubExitsWithin sub Wsub Post k tok cs := by
  induction k generalizing tok cs with
  | zero => exact h.elim
  | succ k ih =>
    by_cases hh : tok.node ∈ cs.halted
    · simp only [SubRankExits, hh, ↓reduceIte] at h
      exact SubExitsWithin.of_mem_halted hh h
    · simp only [SubRankExits, hh, ↓reduceIte] at h
      refine SubExitsWithin.step hh fun out s' hmem => ?_
      have hst := h out s' hmem
      cases out with
      | yield | halt => exact hst
      | emit p msg =>
        cases hw : Wsub.fromSub tok.node p with
        | toEnv q heq =>
          simp only [hw] at hst ⊢
          exact hst
        | toNode dst q heq =>
          simp only [hw] at hst ⊢
          have hnot : ¬ (R < rank dst) := Nat.not_lt.mpr (hTop dst)
          simp only [hnot, ↓reduceIte] at hst
          exact ih hst

private theorem sub_update_rankInv {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) {r : ℕ}
    {cs : SubCompState sub} {i : Sub} {inp : PortInput (subSig i)}
    {out : PushOutcome (subSig i)} {s' : (sub i).State} (hi : rank i ≤ r)
    (hInv : SubRankInv cw r cs)
    (hmem : (out, s') ∈ ((sub i).handle inp (cs.node i)).eval.support) :
    SubRankInv cw r { cs with node := Function.update cs.node i s' } := by
  intro j hj
  by_cases hij : j = i
  · subst hij
    simp only [Function.update_self]
    obtain ⟨kj, hkj, hIj⟩ := hInv j hj
    have hstep := cw.step j hIj hmem
    cases hrp : (specs j).isReplyIn inp.1 with
    | false =>
      simp only [hrp, Bool.false_eq_true, ↓reduceIte] at hstep
      exact ⟨t j, le_rfl, hstep⟩
    | true =>
      simp only [hrp, ↓reduceIte] at hstep
      cases out with
      | yield | halt => exact ⟨t j, le_rfl, hstep⟩
      | emit q _ =>
        cases hco : (specs j).isCallOut q with
        | false =>
          simp only [hco, Bool.false_eq_true, ↓reduceIte] at hstep
          exact ⟨t j, le_rfl, hstep⟩
        | true =>
          simp only [hco, ↓reduceIte] at hstep
          exact ⟨kj - 1, Nat.le_trans (Nat.sub_le _ _) hkj, hstep.2⟩
  · simpa only [Function.update_of_ne hij] using hInv j hj

private def SubLowerIH {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ) : Prop :=
  ∀ (pAbove : SubCompState sub → Prop),
    (∀ cs j s', rank j ≤ r → pAbove cs →
      pAbove { cs with node := Function.update cs.node j s' }) →
    (∀ cs j, pAbove cs → pAbove { cs with halted := insert j cs.halted }) →
    ∀ (tok : SubToken subSig) (cs : SubCompState sub),
      rank tok.node ≤ r → pAbove cs → SubRankInv cw r cs →
      SubStageExits cw r pAbove (reactiveBurstFuel rank t r) tok cs

private theorem subReactiveWiring_return_gt {Sub : Type} {extSig : PortSig}
    {subSig : Sub → PortSig} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank : Sub → ℕ}
    (hW : SubReactiveWiring Wsub specs rank) {r : ℕ} {i : Sub} {q : (subSig i).OutPort}
    {dst : Sub} {dstPort : (subSig dst).InPort}
    {hEq : (subSig dst).inMsg dstPort = (subSig i).outMsg q}
    (hri : r ≤ rank i) (hco : (specs i).isCallOut q = false)
    (hd : Wsub.fromSub i q = .toNode dst dstPort hEq) :
    r < rank dst ∧ (specs dst).isReplyIn dstPort = true := by
  have hw := hW i q
  rw [hd] at hw
  simp only [hco, Bool.false_eq_true, ↓reduceIte] at hw
  exact ⟨by omega, hw.2⟩

private theorem subReactiveWiring_call_lt {Sub : Type} {extSig : PortSig}
    {subSig : Sub → PortSig} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank : Sub → ℕ}
    (hW : SubReactiveWiring Wsub specs rank) {r : ℕ} {i : Sub} {q : (subSig i).OutPort}
    {dst : Sub} {dstPort : (subSig dst).InPort}
    {hEq : (subSig dst).inMsg dstPort = (subSig i).outMsg q}
    (hri : rank i ≤ r + 1) (hco : (specs i).isCallOut q = true)
    (hd : Wsub.fromSub i q = .toNode dst dstPort hEq) :
    rank dst ≤ r ∧ ¬ (r + 1 < rank dst) := by
  have hw := hW i q
  rw [hd] at hw
  simp only [hco, ↓reduceIte] at hw
  exact ⟨by omega, by omega⟩

private theorem sub_exit_rank_zero {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) : SubLowerIH cw 0 := by
  intro pAbove hPUpd hPHalt tok cs hrk hPA hInv
  by_cases hh : tok.node ∈ cs.halted
  · exact subRankExits_of_mem_halted hh ⟨hPA, hInv⟩
  · refine subRankExits_step hh fun out s' hmem => ?_
    have hInv' := sub_update_rankInv cw hrk hInv hmem
    have hPA' := hPUpd cs tok.node s' hrk hPA
    cases out with
    | yield => exact ⟨hPA', hInv'⟩
    | halt => exact ⟨hPHalt _ tok.node hPA', hInv'⟩
    | emit q msg =>
      cases hd : Wsub.fromSub tok.node q with
      | toEnv _ _ =>
        simp only [hd]
        exact ⟨hPA', hInv'⟩
      | toNode dst dstPort hEq =>
        simp only [hd]
        cases hco : (specs tok.node).isCallOut q with
        | true =>
          have hw := cw.wiring tok.node q
          rw [hd] at hw
          simp only [hco, ↓reduceIte] at hw
          omega
        | false =>
          obtain ⟨hgt, hrep⟩ := subReactiveWiring_return_gt cw.wiring (Nat.zero_le _) hco hd
          rw [ite_eq_left hgt]
          exact ⟨hPA', hInv', hgt, hrep⟩

private theorem sub_pSub_upd {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) {r : ℕ}
    {pAbove : SubCompState sub → Prop}
    (hPUpd : ∀ cs j s', rank j ≤ r + 1 → pAbove cs →
      pAbove { cs with node := Function.update cs.node j s' })
    (k : Sub → ℕ) (cs : SubCompState sub) (j : Sub) (s' : (sub j).State) (hj : rank j ≤ r)
    (h : pAbove cs ∧ ∀ u, rank u = r + 1 → k u ≤ t u ∧ cw.Inv u (k u) (cs.node u)) :
    pAbove { cs with node := Function.update cs.node j s' } ∧
      ∀ u, rank u = r + 1 →
        k u ≤ t u ∧ cw.Inv u (k u) (({ cs with node := Function.update cs.node j s' }).node u) :=
  ⟨hPUpd cs j s' (by omega) h.1, fun u hu => by
    have hne : u ≠ j := fun heq => by
      subst heq
      omega
    simpa only [Function.update_of_ne hne] using h.2 u hu⟩

private theorem sub_rankInv_split {Sub : Type}
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    {cw : SubCascadeWitness sub Wsub specs rank t} {r : ℕ}
    {k : Sub → ℕ} {cs : SubCompState sub}
    (hK : ∀ j, rank j = r + 1 → k j ≤ t j ∧ cw.Inv j (k j) (cs.node j))
    (hLow : SubRankInv cw r cs) : SubRankInv cw (r + 1) cs := fun j hj => by
  by_cases hje : rank j = r + 1
  · exact ⟨k j, (hK j hje).1, (hK j hje).2⟩
  · exact hLow j (by omega)

private theorem sub_exit_call_compose {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ) (ihLower : SubLowerIH cw r)
    {pAbove : SubCompState sub → Prop}
    (hPUpd : ∀ cs j s', rank j ≤ r + 1 → pAbove cs →
      pAbove { cs with node := Function.update cs.node j s' })
    (hPHalt : ∀ cs j, pAbove cs → pAbove { cs with halted := insert j cs.halted })
    (k' : Sub → ℕ) (tok' : SubToken subSig) (cs' : SubCompState sub)
    {m : ℕ} (hrk : rank tok'.node ≤ r) (hPA' : pAbove cs')
    (hK' : ∀ u, rank u = r + 1 → k' u ≤ t u ∧ cw.Inv u (k' u) (cs'.node u))
    (hLow' : SubRankInv cw r cs')
    (hReply : ∀ tok'' cs'', pAbove cs'' →
      (∀ u, rank u = r + 1 → k' u ≤ t u ∧ cw.Inv u (k' u) (cs''.node u)) →
      SubRankInv cw r cs'' → rank tok''.node = r + 1 →
      (specs tok''.node).isReplyIn tok''.input.1 = true →
      SubStageExits cw (r + 1) pAbove m tok'' cs'') :
    SubStageExits cw (r + 1) pAbove (reactiveBurstFuel rank t r + m) tok' cs' :=
  subRankExits_compose (by omega : r ≤ r + 1)
    (ihLower _ (sub_pSub_upd cw hPUpd k') (fun _ j h => ⟨hPHalt _ j h.1, h.2⟩) tok' cs' hrk
      ⟨hPA', hK'⟩ hLow')
    (fun _ ⟨⟨hPA₁, hK₁⟩, hLow₁⟩ => ⟨hPA₁, sub_rankInv_split hK₁ hLow₁⟩)
    (fun _ _ ⟨⟨hPA₁, hK₁⟩, hLow₁, _, hrep₁⟩ hrgt =>
      ⟨hPA₁, sub_rankInv_split hK₁ hLow₁, hrgt, hrep₁⟩)
    (fun tok'' cs'' ⟨⟨hPA₁, hK₁⟩, hLow₁, _, hrep₁⟩ _ _ =>
      hReply tok'' cs'' hPA₁ hK₁ hLow₁ (by omega) hrep₁)

private theorem sub_exit_toNode_dispatch {Sub : Type} [DecidableEq Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank : Sub → ℕ}
    (hW : SubReactiveWiring Wsub specs rank) {r m : ℕ}
    {pAbove Inv : SubCompState sub → Prop}
    {Cont : SubToken subSig → SubCompState sub → Prop}
    {tok : SubToken subSig} {q : (subSig tok.node).OutPort}
    {msg : (subSig tok.node).outMsg q} {cs' : SubCompState sub}
    (dst : Sub) (dstPort : (subSig dst).InPort)
    (hEq : (subSig dst).inMsg dstPort = (subSig tok.node).outMsg q)
    (hd : Wsub.fromSub tok.node q = .toNode dst dstPort hEq)
    (hri : rank tok.node = r + 1) (hPA' : pAbove cs') (hInv' : Inv cs')
    (hCall : (specs tok.node).isCallOut q = true → rank dst ≤ r →
      SubRankExits sub Wsub rank (r + 1) (fun cs₁ => pAbove cs₁ ∧ Inv cs₁) Cont m
        ⟨dst, ⟨dstPort, hEq.symm ▸ msg⟩⟩ cs') :
    if r + 1 < rank dst then
      pAbove cs' ∧ Inv cs' ∧ r + 1 < rank dst ∧ (specs dst).isReplyIn dstPort = true
    else
      SubRankExits sub Wsub rank (r + 1) (fun cs₁ => pAbove cs₁ ∧ Inv cs₁) Cont m
        ⟨dst, ⟨dstPort, hEq.symm ▸ msg⟩⟩ cs' := by
  cases hco : (specs tok.node).isCallOut q with
  | false =>
    obtain ⟨hgt, hrep⟩ := subReactiveWiring_return_gt hW (le_of_eq hri.symm) hco hd
    rw [ite_eq_left hgt]
    exact ⟨hPA', hInv', hgt, hrep⟩
  | true =>
    obtain ⟨hdst, hnot⟩ := subReactiveWiring_call_lt hW (le_of_eq hri) hco hd
    rw [ite_eq_right hnot]
    exact hCall hco hdst

private theorem sub_exit_reply_zero {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    {pAbove : SubCompState sub → Prop}
    (hPUpd : ∀ cs j s', rank j ≤ r + 1 → pAbove cs →
      pAbove { cs with node := Function.update cs.node j s' })
    (hPHalt : ∀ cs j, pAbove cs → pAbove { cs with halted := insert j cs.halted })
    (k : Sub → ℕ) (tok : SubToken subSig) (cs : SubCompState sub)
    (hSsum : rankBudget rank k (r + 1) = 0) (hri : rank tok.node = r + 1)
    (hrp : (specs tok.node).isReplyIn tok.input.1 = true) (hPA : pAbove cs)
    (hK : ∀ j, rank j = r + 1 → k j ≤ t j ∧ cw.Inv j (k j) (cs.node j))
    (hLow : SubRankInv cw r cs) :
    SubStageExits cw (r + 1) pAbove 1 tok cs := by
  have hAll := sub_rankInv_split hK hLow
  by_cases hh : tok.node ∈ cs.halted
  · exact subRankExits_of_mem_halted hh ⟨hPA, hAll⟩
  · refine subRankExits_step hh fun out s' hmem => ?_
    have hAll' := sub_update_rankInv cw (by omega : rank tok.node ≤ r + 1) hAll hmem
    have hPA' := hPUpd cs tok.node s' (by omega) hPA
    have hst := cw.step tok.node (hK tok.node hri).2 hmem
    simp only [hrp, ↓reduceIte] at hst
    cases out with
    | yield => exact ⟨hPA', hAll'⟩
    | halt => exact ⟨hPHalt _ tok.node hPA', hAll'⟩
    | emit q msg =>
      cases hd : Wsub.fromSub tok.node q with
      | toEnv _ _ =>
        simp only [hd]
        exact ⟨hPA', hAll'⟩
      | toNode dst dstPort hEq =>
        simp only [hd]
        cases hco : (specs tok.node).isCallOut q with
        | true =>
          simp only [hco, ↓reduceIte] at hst
          have hpos := rankBudget_pos_of_mem rank k hri hst.1
          omega
        | false =>
          obtain ⟨hgt, hrep⟩ := subReactiveWiring_return_gt cw.wiring (le_of_eq hri.symm) hco hd
          rw [ite_eq_left hgt]
          exact ⟨hPA', hAll', hgt, hrep⟩

private theorem sub_exit_reply_succ_emit {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    (ihLower : SubLowerIH cw r)
    {pAbove : SubCompState sub → Prop}
    (hPUpd : ∀ cs j s', rank j ≤ r + 1 → pAbove cs →
      pAbove { cs with node := Function.update cs.node j s' })
    (hPHalt : ∀ cs j, pAbove cs → pAbove { cs with halted := insert j cs.halted })
    {S' : ℕ} (ihS : SubReplyIH cw r pAbove S')
    (k : Sub → ℕ) (tok : SubToken subSig) (cs : SubCompState sub)
    (hSsum : rankBudget rank k (r + 1) = S' + 1) (hri : rank tok.node = r + 1)
    (hrp : (specs tok.node).isReplyIn tok.input.1 = true) (hPA : pAbove cs)
    (hK : ∀ j, rank j = r + 1 → k j ≤ t j ∧ cw.Inv j (k j) (cs.node j))
    (hLow : SubRankInv cw r cs)
    (q : (subSig tok.node).OutPort) (msg : (subSig tok.node).outMsg q)
    (s' : (sub tok.node).State)
    (hmem : (.emit q msg, s') ∈ ((sub tok.node).handle tok.input (cs.node tok.node)).eval.support)
    (dst : Sub) (dstPort : (subSig dst).InPort)
    (hEq : (subSig dst).inMsg dstPort = (subSig tok.node).outMsg q)
    (hd : Wsub.fromSub tok.node q = .toNode dst dstPort hEq) :
    if r + 1 < rank dst then
      pAbove { cs with node := Function.update cs.node tok.node s' } ∧
        SubRankInv cw (r + 1) { cs with node := Function.update cs.node tok.node s' } ∧
        r + 1 < rank dst ∧ (specs dst).isReplyIn dstPort = true
    else
      SubStageExits cw (r + 1) pAbove
        (reactiveBurstFuel rank t r + ((1 + reactiveBurstFuel rank t r) * S' + 1))
        ⟨dst, ⟨dstPort, hEq.symm ▸ msg⟩⟩
        { cs with node := Function.update cs.node tok.node s' } := by
  have hAll := sub_rankInv_split hK hLow
  have hAll' := sub_update_rankInv cw (by omega : rank tok.node ≤ r + 1) hAll hmem
  have hPA' := hPUpd cs tok.node s' (by omega) hPA
  have hst := cw.step tok.node (hK tok.node hri).2 hmem
  simp only [hrp, ↓reduceIte] at hst
  refine sub_exit_toNode_dispatch cw.wiring dst dstPort hEq hd hri hPA' hAll' fun hco hdst => ?_
  simp only [hco, ↓reduceIte] at hst
  let k' := Function.update k tok.node (k tok.node - 1)
  have hS' : rankBudget rank k' (r + 1) = S' := by
    have hu := rankBudget_update_sub_one rank k hri hst.1
    change rankBudget rank (Function.update k tok.node (k tok.node - 1)) (r + 1) = S'
    omega
  have hK' : ∀ j, rank j = r + 1 →
      k' j ≤ t j ∧ cw.Inv j (k' j)
        (({ cs with node := Function.update cs.node tok.node s' }).node j) := fun j hj => by
    by_cases hij : j = tok.node
    · subst hij
      simp only [k', Function.update_self]
      have hkt := (hK tok.node hj).1
      exact ⟨by omega, hst.2⟩
    · simp only [k', Function.update_of_ne hij]
      exact hK j hj
  exact sub_exit_call_compose cw r ihLower hPUpd hPHalt k' ⟨dst, ⟨dstPort, hEq.symm ▸ msg⟩⟩
    { cs with node := Function.update cs.node tok.node s' } hdst hPA' hK'
    (fun j hj => hAll' j (by omega)) fun tok'' cs'' hPA₁ hK₁ hLow₁ hr'' hrep₁ =>
      ihS k' tok'' cs'' hS' hr'' hrep₁ hPA₁ hK₁ hLow₁

private theorem sub_exit_reply_succ_call {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    (ihLower : SubLowerIH cw r)
    {pAbove : SubCompState sub → Prop}
    (hPUpd : ∀ cs j s', rank j ≤ r + 1 → pAbove cs →
      pAbove { cs with node := Function.update cs.node j s' })
    (hPHalt : ∀ cs j, pAbove cs → pAbove { cs with halted := insert j cs.halted })
    {S' : ℕ} (ihS : SubReplyIH cw r pAbove S')
    (k : Sub → ℕ) (tok : SubToken subSig) (cs : SubCompState sub)
    (hSsum : rankBudget rank k (r + 1) = S' + 1) (hri : rank tok.node = r + 1)
    (hrp : (specs tok.node).isReplyIn tok.input.1 = true) (hPA : pAbove cs)
    (hK : ∀ j, rank j = r + 1 → k j ≤ t j ∧ cw.Inv j (k j) (cs.node j))
    (hLow : SubRankInv cw r cs) :
    SubStageExits cw (r + 1) pAbove ((1 + reactiveBurstFuel rank t r) * (S' + 1) + 1) tok cs := by
  have hAll := sub_rankInv_split hK hLow
  rw [show (1 + reactiveBurstFuel rank t r) * (S' + 1) + 1 =
      (reactiveBurstFuel rank t r + ((1 + reactiveBurstFuel rank t r) * S' + 1)) + 1 from by
    rw [Nat.mul_succ]
    omega]
  by_cases hh : tok.node ∈ cs.halted
  · exact subRankExits_of_mem_halted hh ⟨hPA, hAll⟩
  · refine subRankExits_step hh fun out s' hmem => ?_
    have hAll' := sub_update_rankInv cw (by omega : rank tok.node ≤ r + 1) hAll hmem
    have hPA' := hPUpd cs tok.node s' (by omega) hPA
    cases out with
    | yield => exact ⟨hPA', hAll'⟩
    | halt => exact ⟨hPHalt _ tok.node hPA', hAll'⟩
    | emit q msg =>
      cases hd : Wsub.fromSub tok.node q with
      | toEnv _ _ =>
        simp only [hd]
        exact ⟨hPA', hAll'⟩
      | toNode dst dstPort hEq =>
        simp only [hd]
        exact sub_exit_reply_succ_emit cw r ihLower hPUpd hPHalt ihS k tok cs hSsum hri hrp
          hPA hK hLow q msg s' hmem dst dstPort hEq hd

private theorem sub_exit_reply_step {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    (ihLower : SubLowerIH cw r)
    (pAbove : SubCompState sub → Prop)
    (hPUpd : ∀ cs j s', rank j ≤ r + 1 → pAbove cs →
      pAbove { cs with node := Function.update cs.node j s' })
    (hPHalt : ∀ cs j, pAbove cs → pAbove { cs with halted := insert j cs.halted })
    (Ssum : ℕ) :
    SubReplyIH cw r pAbove Ssum := by
  induction Ssum with
  | zero =>
    intro k tok cs hSsum hri hrp hPA hK hLow
    rw [Nat.mul_zero, Nat.zero_add]
    exact sub_exit_reply_zero cw r hPUpd hPHalt k tok cs hSsum hri hrp hPA hK hLow
  | succ S' ihS =>
    intro k tok cs hSsum hri hrp hPA hK hLow
    exact sub_exit_reply_succ_call cw r ihLower hPUpd hPHalt ihS k tok cs hSsum hri hrp
      hPA hK hLow

private theorem sub_exit_rank_succ_trigger_emit {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    (ihLower : SubLowerIH cw r)
    {pAbove : SubCompState sub → Prop}
    (hPUpd : ∀ cs j s', rank j ≤ r + 1 → pAbove cs →
      pAbove { cs with node := Function.update cs.node j s' })
    (hPHalt : ∀ cs j, pAbove cs → pAbove { cs with halted := insert j cs.halted })
    (extractK : Sub → ℕ)
    {tok : SubToken subSig} {cs : SubCompState sub}
    (hK : ∀ j, rank j = r + 1 → extractK j ≤ t j ∧ cw.Inv j (extractK j) (cs.node j))
    (hri : rank tok.node = r + 1) (hrp : (specs tok.node).isReplyIn tok.input.1 = false)
    (hPA : pAbove cs) (hInv : SubRankInv cw (r + 1) cs)
    (q : (subSig tok.node).OutPort) (msg : (subSig tok.node).outMsg q)
    (s' : (sub tok.node).State)
    (hmem : (.emit q msg, s') ∈ ((sub tok.node).handle tok.input (cs.node tok.node)).eval.support)
    (dst : Sub) (dstPort : (subSig dst).InPort)
    (hEq : (subSig dst).inMsg dstPort = (subSig tok.node).outMsg q)
    (hd : Wsub.fromSub tok.node q = .toNode dst dstPort hEq) :
    if r + 1 < rank dst then
      pAbove { cs with node := Function.update cs.node tok.node s' } ∧
        SubRankInv cw (r + 1) { cs with node := Function.update cs.node tok.node s' } ∧
        r + 1 < rank dst ∧ (specs dst).isReplyIn dstPort = true
    else
      SubStageExits cw (r + 1) pAbove
        ((1 + reactiveBurstFuel rank t r) * (rankBudget rank t (r + 1) + 1))
        ⟨dst, ⟨dstPort, hEq.symm ▸ msg⟩⟩
        { cs with node := Function.update cs.node tok.node s' } := by
  have hInv' := sub_update_rankInv cw (by omega : rank tok.node ≤ r + 1) hInv hmem
  have hPA' := hPUpd cs tok.node s' (by omega) hPA
  refine sub_exit_toNode_dispatch cw.wiring dst dstPort hEq hd hri hPA' hInv' fun _ hdst => ?_
  let k' := Function.update extractK tok.node (t tok.node)
  let S' := rankBudget rank k' (r + 1)
  have hK' : ∀ j, rank j = r + 1 →
      k' j ≤ t j ∧ cw.Inv j (k' j)
        (({ cs with node := Function.update cs.node tok.node s' }).node j) := fun j hj => by
    by_cases hij : j = tok.node
    · subst hij
      simp only [k', Function.update_self]
      have hstep := cw.step tok.node (hK tok.node hj).2 hmem
      simp only [hrp, Bool.false_eq_true, ↓reduceIte] at hstep
      exact ⟨le_rfl, hstep⟩
    · simp only [k', Function.update_of_ne hij]
      exact hK j hj
  have hS'_le := rankBudget_le_of_le rank k' t (r + 1) fun j hj => (hK' j hj).1
  refine subRankExits_mono ?_ (sub_exit_call_compose cw r ihLower hPUpd hPHalt k'
    ⟨dst, ⟨dstPort, hEq.symm ▸ msg⟩⟩ { cs with node := Function.update cs.node tok.node s' }
    hdst hPA' hK' (fun j hj => hInv' j (by omega))
    fun tok'' cs'' hPA₁ hK₁ hLow₁ hr'' hrep₁ =>
      sub_exit_reply_step cw r ihLower pAbove hPUpd hPHalt S' k' tok'' cs'' rfl hr'' hrep₁
        hPA₁ hK₁ hLow₁)
  have hmul := Nat.mul_le_mul_left (1 + reactiveBurstFuel rank t r)
    (show S' ≤ rankBudget rank t (r + 1) from hS'_le)
  rw [Nat.mul_succ]
  omega

private theorem sub_exit_rank_succ {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ)
    (ihLower : SubLowerIH cw r) : SubLowerIH cw (r + 1) := by
  intro pAbove hPUpd hPHalt tok cs hrk hPA hInv
  let extractK : Sub → ℕ := fun j =>
    if h : rank j ≤ r + 1 then Classical.choose (hInv j h) else t j
  have hK : ∀ j, rank j = r + 1 → extractK j ≤ t j ∧ cw.Inv j (extractK j) (cs.node j) := by
    intro j hj
    simp only [extractK, show rank j ≤ r + 1 by omega, ↓reduceDIte]
    exact Classical.choose_spec (hInv j (by omega))
  have hS_le := rankBudget_le_of_le rank extractK t (r + 1) fun j hj => (hK j hj).1
  have hmul := Nat.mul_le_mul_left (1 + reactiveBurstFuel rank t r) hS_le
  have hBound : reactiveBurstFuel rank t r +
      ((1 + reactiveBurstFuel rank t r) * rankBudget rank extractK (r + 1) + 1) ≤
      reactiveBurstFuel rank t (r + 1) := by
    simp only [reactiveBurstFuel]
    rw [Nat.mul_succ]
    omega
  by_cases hri : rank tok.node = r + 1
  · by_cases hrp : (specs tok.node).isReplyIn tok.input.1 = true
    · refine subRankExits_mono (le_trans (Nat.le_add_left _ _) hBound)
        (sub_exit_reply_step cw r ihLower pAbove hPUpd hPHalt
          (rankBudget rank extractK (r + 1)) extractK tok cs rfl hri hrp hPA hK
          (fun j hj => hInv j (by omega)))
    · simp only [reactiveBurstFuel]
      by_cases hh : tok.node ∈ cs.halted
      · exact subRankExits_of_mem_halted hh ⟨hPA, hInv⟩
      · refine subRankExits_step hh fun out s' hmem => ?_
        have hInv' := sub_update_rankInv cw hrk hInv hmem
        have hPA' := hPUpd cs tok.node s' hrk hPA
        cases out with
        | yield => exact ⟨hPA', hInv'⟩
        | halt => exact ⟨hPHalt _ tok.node hPA', hInv'⟩
        | emit q msg =>
          cases hd : Wsub.fromSub tok.node q with
          | toEnv _ _ =>
            simp only [hd]
            exact ⟨hPA', hInv'⟩
          | toNode dst dstPort hEq =>
            simp only [hd]
            exact sub_exit_rank_succ_trigger_emit cw r ihLower hPUpd hPHalt extractK hK hri
              (Bool.eq_false_iff.mpr hrp) hPA hInv q msg s' hmem dst dstPort hEq hd
  · let pSub : SubCompState sub → Prop := fun cs₁ =>
      pAbove cs₁ ∧ ∀ u, rank u = r + 1 → extractK u ≤ t u ∧ cw.Inv u (extractK u) (cs₁.node u)
    have hLowRes := ihLower pSub (sub_pSub_upd cw hPUpd extractK)
      (fun _ j h => ⟨hPHalt _ j h.1, h.2⟩) tok cs (by omega) ⟨hPA, hK⟩
      (fun j hj => hInv j (by omega))
    refine subRankExits_mono hBound (subRankExits_compose (by omega : r ≤ r + 1) hLowRes
      (fun _ ⟨⟨hPA₁, hK₁⟩, hLow₁⟩ => ⟨hPA₁, sub_rankInv_split hK₁ hLow₁⟩)
      (fun tok' cs' ⟨⟨hPA₁, hK₁⟩, hLow₁, _, hrep₁⟩ hrgt =>
        ⟨hPA₁, sub_rankInv_split hK₁ hLow₁, hrgt, hrep₁⟩)
      (fun tok' cs' ⟨⟨hPA₁, hK₁⟩, hLow₁, _, hrep₁⟩ _ _ =>
        sub_exit_reply_step cw r ihLower pAbove hPUpd hPHalt
          (rankBudget rank extractK (r + 1)) extractK tok' cs' rfl (by omega) hrep₁ hPA₁ hK₁ hLow₁))

private theorem sub_exit_rank {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    {sub : (i : Sub) → PushComponent (subSig i)} {Wsub : SubWiring extSig subSig}
    {specs : (i : Sub) → CascadeSpec (subSig i)} {rank t : Sub → ℕ}
    (cw : SubCascadeWitness sub Wsub specs rank t) (r : ℕ) : SubLowerIH cw r := by
  induction r with
  | zero => exact sub_exit_rank_zero cw
  | succ r ih => exact sub_exit_rank_succ cw r ih

end SubBurstProof

/-- **Automatic subsystem exit bound**: any finite subsystem `(sub, Wsub)` whose components satisfy
`CascadeBounded` and whose internal `.toNode` edges satisfy `SubReactiveWiring` exits every internal
burst within `reactiveBurstFuel rank t R` steps (`SubExitsWithin`), preserving the componentwise
invariant. -/
theorem subExitsWithin_of_subReactiveWiring {Sub : Type} [DecidableEq Sub] [Fintype Sub]
    {extSig : PortSig} {subSig : Sub → PortSig}
    (sub : (i : Sub) → PushComponent (subSig i)) (Wsub : SubWiring extSig subSig)
    (specs : (i : Sub) → CascadeSpec (subSig i)) (rank t : Sub → ℕ) (R : ℕ)
    (hRank : ∀ i, rank i ≤ R)
    (hComp : ∀ i, (sub i).CascadeBounded (specs i) (t i))
    (hW : SubReactiveWiring Wsub specs rank) :
    ∃ Inv : SubCompState sub → Prop,
      (∀ nSub, (∀ i, nSub i ∈ (sub i).init.eval.support) → Inv ⟨nSub, ∅⟩) ∧
      (∀ tok cs, Inv cs → SubExitsWithin sub Wsub Inv (reactiveBurstFuel rank t R) tok cs) := by
  choose Inv h0 hMono hStep using hComp
  let cw : SubCascadeWitness sub Wsub specs rank t :=
    ⟨Inv, hMono, fun i {k s inp out s'} hI hm => by
      have h := hStep i hI hm
      cases out <;> exact h, hW⟩
  refine ⟨SubRankInv cw R,
    fun nSub hn i _ => ⟨t i, le_rfl, h0 i _ (hn i)⟩,
    fun tok cs hcs => ?_⟩
  have hRes := sub_exit_rank cw R (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial) tok cs (hRank tok.node) trivial hcs
  have hEq : SubRankExits sub Wsub rank R
      (SubRankInv cw R) (fun _ _ => False) (reactiveBurstFuel rank t R) tok cs :=
    Nat.add_zero (reactiveBurstFuel rank t R) ▸ subRankExits_compose (k₂ := 0) le_rfl hRes
      (fun _ h => h.2)
      (fun _ _ ⟨_, _, _, _⟩ hrgt₂ => absurd ((hRank _).trans_lt hrgt₂) (lt_irrefl _))
      (fun _ _ ⟨_, _, hrgt, _⟩ _ hle => absurd hle (not_le_of_gt hrgt))
  exact subRankExits_to_subExitsWithin hRank hEq

end ReactiveCascade

end Cslib.Crypto.Protocols.UC.TypedPush
