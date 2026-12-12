/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClosedRun
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Bind

/-!
# Truncating a program at its first call of a port

`OracleComp.untilCall stop Z` runs `Z` until its first call `q` whose reply `r` has
`stop q r = some b`, and returns `some b`; it returns `none` if `Z` ends without such a call. The
stopping call itself is made, so a machine that `Z` runs against has answered it: the state of the
machine after the truncated run is its state just after the stopping call. A stop that depends only
on the query is `fun q _ => stop q`.

The truncated program is the prefix of `Z`: `OracleComp.splitAt stop Z` returns the stop value and
the rest of `Z`, and `Z` is the prefix followed by the rest (`OracleComp.splitAt_bind_snd`).
`OracleComp.withStop stop Z` runs `Z` to the end and also returns the stop value.

**The law at the stop.** Against a closed machine, `M.runState (untilCall stop Z) ρ` is the joint
law of the stop value and the machine's state just after the stopping call. The stop value has the
same law at the end of the whole run (`QMachine.runState_withStop_map_fst`).

**Write-once records.** Suppose the machine's state becomes `frozen` at every stopping call, stays
`frozen`, and an observable `obs` of the state does not change from `frozen` states on, as a value
recorded at the stopping call and never overwritten. Then the law of `obs` at the end of the whole
run, jointly with the stop value, is its law at the stop (`QMachine.runState_withStop_map_obs`,
`QMachine.runState_map_obs_eq_untilCall`). An expectation over the final state of a run of a
function of the record is then an expectation over the truncated run.

**Costs.** The truncated program makes a prefix of the calls of `Z` on every path, so every budget
of `Z` is one of the truncation (`OracleComp.IsCostBounded.untilCall`), in particular
`IsCostBounded (portCost c) · Q`.

The machine-level results are stated for stops on the ports of a closed machine
(`QMachine.portStop`); private samples and device operations never stop.

## Main definitions

* `Cslib.OracleComp.splitAt`: the prefix of a program up to its first stopping call, returning
  the stop value and the rest of the program.
* `Cslib.OracleComp.untilCall`: the prefix, returning the stop value.
* `Cslib.OracleComp.withStop`: the whole program, also returning the stop value.
* `QMachine.portStop`: a stop on the port calls of a program run against a closed machine.

## Main results

* `Cslib.OracleComp.splitAt_bind_snd`, `Cslib.OracleComp.snd_withStop`: a program is its prefix
  followed by its rest.
* `Cslib.OracleComp.IsCostBounded.splitAt`, `Cslib.OracleComp.IsCostBounded.untilCall`: truncation
  keeps every budget.
* `Cslib.OracleComp.runWith_withStop_map_obs`, `Cslib.OracleComp.runWith_map_obs_eq_untilCall`: a
  record that is written at the stop and never again has the same law at the end of the run as at
  the stop, against every stateful oracle.
* `QMachine.runState_withStop_map_fst`: the law of the stop value.
* `QMachine.runState_withStop_map_obs`, `QMachine.runState_map_obs_eq_untilCall`: write-once
  records of a closed machine.
-/

public section

namespace Cslib.OracleComp

variable {ι : Type} {spec : ι → Type} {α β : Type}

/-! ### The prefix up to the first stopping call -/

/-- The prefix of a program up to its first call `q` whose reply `r` has `stop q r = some b`,
returning `some b` and the rest of the program after that call; or, if the program ends first,
`none` and the returned value. The stopping call is made. -/
@[expose] def splitAt (stop : (q : ι) → spec q → Option β) :
    OracleComp spec α → OracleComp spec (Option β × OracleComp spec α)
  | .pure a => pure (none, pure a)
  | .liftBind q cont => PFunctor.FreeM.liftBind q fun r =>
      match stop q r with
      | some b => pure (some b, cont r)
      | none => splitAt stop (cont r)

/-- **Truncation at the first stopping call**: run the program until its first call `q` whose
reply `r` has `stop q r = some b`, and return `some b`; return `none` if it ends without one. The
stopping call is made. -/
@[expose] def untilCall (stop : (q : ι) → spec q → Option β) (Z : OracleComp spec α) :
    OracleComp spec (Option β) :=
  Prod.fst <$> splitAt stop Z

/-- Run the whole program and also return the value of its first stopping call, as `untilCall`. -/
@[expose] def withStop (stop : (q : ι) → spec q → Option β) (Z : OracleComp spec α) :
    OracleComp spec (Option β × α) :=
  splitAt stop Z >>= fun p => (p.1, ·) <$> p.2

variable (stop : (q : ι) → spec q → Option β)

/-- **A program is its prefix followed by its rest.** -/
theorem splitAt_bind_snd (Z : OracleComp spec α) : splitAt stop Z >>= Prod.snd = Z := by
  induction Z with
  | pure a => exact pure_bind _ _
  | liftBind q cont ih =>
    change PFunctor.FreeM.liftBind q (fun r => (match stop q r with
      | some b => pure (some b, cont r)
      | none => splitAt stop (cont r)) >>= Prod.snd) = PFunctor.FreeM.liftBind q cont
    refine congrArg (PFunctor.FreeM.liftBind q) (funext fun r => ?_)
    split
    · exact pure_bind _ _
    · exact ih r

/-- `withStop` runs the whole program. -/
theorem snd_withStop (Z : OracleComp spec α) : Prod.snd <$> withStop stop Z = Z := by
  rw [withStop, map_bind]
  simp only [Functor.map_map, id_map']
  exact splitAt_bind_snd stop Z

/-- `splitAt` keeps every budget: it makes a prefix of the calls on every path. -/
theorem IsCostBounded.splitAt {cost : ι → ℕ} {Z : OracleComp spec α} {n : ℕ}
    (h : IsCostBounded cost Z n) : IsCostBounded cost (OracleComp.splitAt stop Z) n := by
  induction h with
  | pure a n => exact .pure _ n
  | liftBind q cont n _ ih =>
    change IsCostBounded cost (PFunctor.FreeM.liftBind q fun r => match stop q r with
      | some b => Pure.pure (some b, cont r)
      | none => OracleComp.splitAt stop (cont r)) (n + cost q)
    refine IsCostBounded.liftBind_iff.2 ⟨Nat.le_add_left _ _, fun r => ?_⟩
    rw [Nat.add_sub_cancel]
    split
    · exact .pure _ n
    · exact ih r

/-- **Truncation keeps every budget.** -/
theorem IsCostBounded.untilCall {cost : ι → ℕ} {Z : OracleComp spec α} {n : ℕ}
    (h : IsCostBounded cost Z n) : IsCostBounded cost (OracleComp.untilCall stop Z) n :=
  (isCostBounded_map_iff _ _ _).2 (h.splitAt stop)

/-! ### Records written at the stop, against a stateful oracle -/

variable {τ : Type} (h : (q : ι) → τ → PMF (spec q × τ))

/-- A returned value leaves the state unchanged. -/
private theorem runWith_freePure (a : α) (t : τ) :
    runWith h (PFunctor.FreeM.pure a : OracleComp spec α) t = PMF.pure (a, t) :=
  rfl

/-- A call followed by a continuation. -/
private theorem runWith_liftBind (q : ι) (cont : spec q → OracleComp spec α) (t : τ) :
    runWith h (PFunctor.FreeM.liftBind q cont : OracleComp spec α) t =
      (h q t).bind fun r => runWith h (cont r.1) r.2 :=
  rfl

/-- From a `frozen` state, if every call keeps the state `frozen` and the observable `obs`
unchanged, every run keeps `obs`. -/
theorem runWith_map_obs_of_frozen (frozen : τ → Prop) {X : Type} (obs : τ → X)
    (hfrozen : ∀ q t, frozen t → ∀ x ∈ (h q t).support, frozen x.2 ∧ obs x.2 = obs t)
    (Z : OracleComp spec α) {t : τ} (ht : frozen t) :
    (runWith h Z t).map (fun x => obs x.2) = PMF.pure (obs t) := by
  induction Z generalizing t with
  | pure a => rw [runWith_freePure, PMF.pure_map]
  | liftBind q cont ih =>
    rw [runWith_liftBind, PMF.map_bind]
    calc (h q t).bind (fun r => (runWith h (cont r.1) r.2).map fun x => obs x.2)
        = (h q t).bind (fun _ => PMF.pure (obs t)) :=
          Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => by
            rw [ih r.1 (hfrozen q t ht r hr).1, (hfrozen q t ht r hr).2]
      _ = PMF.pure (obs t) := PMF.bind_const _ _

/-- Every outcome of the prefix either stopped, in a `frozen` state if every stopping call leads
to one, or ended with nothing left to run. -/
theorem mem_support_runWith_splitAt (frozen : τ → Prop)
    (hstop : ∀ q t x, x ∈ (h q t).support → (stop q x.1).isSome → frozen x.2)
    (Z : OracleComp spec α) (t : τ) (y : (Option β × OracleComp spec α) × τ)
    (hy : y ∈ (runWith h (splitAt stop Z) t).support) :
    (let (result, rest) := y.1
     (result.isSome ∧ frozen y.2) ∨ (result = none ∧ ∃ a, rest = pure a)) := by
  induction Z generalizing t with
  | pure a =>
    change y ∈ (PMF.pure ((none, pure a), t)).support at hy
    rw [PMF.mem_support_pure_iff] at hy
    subst hy
    exact Or.inr ⟨rfl, a, rfl⟩
  | liftBind q cont ih =>
    change y ∈ ((h q t).bind fun r => runWith h (match stop q r.1 with
      | some b => pure (some b, cont r.1)
      | none => splitAt stop (cont r.1)) r.2).support at hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨r, hr, hy⟩ := hy
    revert hy
    cases hs : stop q r.1 with
    | some b =>
      intro hy
      change y ∈ (PMF.pure ((some b, cont r.1), r.2)).support at hy
      rw [PMF.mem_support_pure_iff] at hy
      subst hy
      exact Or.inl ⟨rfl, hstop q t r hr (by simp [hs])⟩
    | none => exact ih r.1 r.2

/-- **A record written at the stop has the same law at the end of the run.** Against a stateful
oracle whose state becomes `frozen` at every stopping call, stays `frozen`, and keeps the
observable `obs` from then on, the stop value and the final `obs` of the whole run have the joint
law of the stop value and `obs` after the truncated run. -/
theorem runWith_withStop_map_obs (frozen : τ → Prop) {X : Type} (obs : τ → X)
    (hstop : ∀ q t x, x ∈ (h q t).support → (stop q x.1).isSome → frozen x.2)
    (hfrozen : ∀ q t, frozen t → ∀ x ∈ (h q t).support, frozen x.2 ∧ obs x.2 = obs t)
    (Z : OracleComp spec α) (t : τ) :
    (runWith h (withStop stop Z) t).map (fun ⟨⟨result, _⟩, state⟩ => (result, obs state)) =
      (runWith h (untilCall stop Z) t).map (fun x => (x.1, obs x.2)) := by
  rw [withStop, untilCall, runWith_bind, runWith_map, PMF.map_comp, PMF.map_bind]
  rw [show (runWith h (splitAt stop Z) t).map ((fun x => (x.1, obs x.2)) ∘ Prod.map Prod.fst id) =
      (runWith h (splitAt stop Z) t).bind fun y => PMF.pure (y.1.1, obs y.2) from rfl]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
  rw [runWith_map, PMF.map_comp]
  rcases mem_support_runWith_splitAt stop h frozen hstop Z t y hy with ⟨-, hf⟩ | ⟨-, a, ha⟩
  · have hobs := runWith_map_obs_of_frozen h frozen obs hfrozen y.1.2 hf
    calc (runWith h y.1.2 y.2).map ((fun x => (x.1.1, obs x.2)) ∘ Prod.map (y.1.1, ·) id)
        = ((runWith h y.1.2 y.2).map fun x => obs x.2).map (y.1.1, ·) := by
          rw [PMF.map_comp]
          rfl
      _ = PMF.pure (y.1.1, obs y.2) := by rw [hobs, PMF.pure_map]
  · rw [ha]
    change (PMF.pure (a, y.2)).map _ = _
    rw [PMF.pure_map]
    rfl

/-- **A record written at the stop has the same law at the end of the run as at the stop**,
alone. -/
theorem runWith_map_obs_eq_untilCall (frozen : τ → Prop) {X : Type} (obs : τ → X)
    (hstop : ∀ q t x, x ∈ (h q t).support → (stop q x.1).isSome → frozen x.2)
    (hfrozen : ∀ q t, frozen t → ∀ x ∈ (h q t).support, frozen x.2 ∧ obs x.2 = obs t)
    (Z : OracleComp spec α) (t : τ) :
    (runWith h Z t).map (fun x => obs x.2) =
      (runWith h (untilCall stop Z) t).map (fun x => obs x.2) := by
  calc (runWith h Z t).map (fun x => obs x.2)
      = (runWith h (withStop stop Z) t).map (Prod.snd ∘ fun x => (x.1.1, obs x.2)) := by
        conv_lhs => rw [← snd_withStop stop Z]
        rw [runWith_map, PMF.map_comp]
        rfl
    _ = (runWith h (untilCall stop Z) t).map (Prod.snd ∘ fun x => (x.1, obs x.2)) := by
        rw [← PMF.map_comp, ← PMF.map_comp,
          runWith_withStop_map_obs stop h frozen obs hstop hfrozen Z t]
    _ = _ := rfl

end Cslib.OracleComp

/-! ### Closed machines -/

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O : Type} {ιE : Type} {LE : ιE → Type} {E : ιE → Type} {α β : Type}

namespace QMachine

/-- A stop on the port calls of a program with wires `WZ`: the call of the port `q` with reply `r`
stops with `stop q r`; private samples and device operations never stop. -/
@[expose] def portStop {WZ : Type} (stop : (q : ιE) → E q → Option β) :
    (i : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ))) → probOracleSpec (QPorts WZ LE E) i → Option β
  | .inr (.inr ⟨q, _⟩), r => stop q r
  | .inr (.inl _), _ => none
  | .inl _, _ => none

variable {WZ : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **Write-once records of a closed machine.** Suppose that every activation answering a stopping
call (`stop q r = some b`) ends in a `frozen` state, and that from a `frozen` state every activation
ends in a `frozen` state with the same `obs`, against every stateful oracle. Then the stop value
and the final `obs` of the whole run have the joint law of the stop value and `obs` after the run
truncated at the first stopping call. -/
theorem runState_withStop_map_obs (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (stop : (q : ιE) → E q → Option β) (frozen : M.State → Prop) {X : Type} (obs : M.State → X)
    (hstop : ∀ (q : ιE) (s : M.State) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × M.State) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((M.handle q).run s) t).support →
        (let (reply, state) := x.1; (stop q reply).isSome → frozen state))
    (hfrozen : ∀ (q : ιE) (s : M.State), frozen s → ∀ {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × M.State) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((M.handle q).run s) t).support →
        frozen (activationState x) ∧ obs (activationState x) = obs s)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M.runState (OracleComp.withStop (portStop stop) Z) ρ).map
        (fun ⟨⟨result, _⟩, state⟩ => (result, obs state)) =
      (M.runState (OracleComp.untilCall (portStop stop) Z) ρ).map (fun x => (x.1, obs x.2)) := by
  rw [runState_eq_closedCall, runState_eq_closedCall, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  unfold ProbOracleComp.runWith
  refine OracleComp.runWith_withStop_map_obs (portStop stop) _
    (fun st : M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit => frozen st.1)
    (fun st : M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit => obs st.1)
    (fun i st x hx hs => ?_) (fun i st hst x hx => ?_) Z _
  · rcases i with n | op | ⟨q, e⟩
    · simp [portStop] at hs
    · simp [portStop] at hs
    · change x ∈ (closedCall M WZ Ref (.inr ⟨q, e⟩) st).support at hx
      rw [closedCall_inr_eq_map, PMF.mem_support_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hstop q st.1 _ st.2 y hy hs
  · rcases i with n | op | ⟨q, e⟩
    · change x ∈ ((ProbComp.unifOracle n).map (·, st)).support at hx
      obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
      exact ⟨hst, rfl⟩
    · change x ∈ (closedCall M WZ Ref (.inl op) st).support at hx
      rw [closedCall_inl, PMF.mem_support_map_iff] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact ⟨hst, rfl⟩
    · change x ∈ (closedCall M WZ Ref (.inr ⟨q, e⟩) st).support at hx
      rw [closedCall_inr_eq_map, PMF.mem_support_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hfrozen q st.1 hst _ st.2 y hy

/-- **The law at the stop**: the value of the first stopping call has the same law at the end of
the whole run as after the truncated run, against which `runState` also gives the machine's state
just after the stopping call. -/
theorem runState_withStop_map_fst (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (stop : (q : ιE) → E q → Option β) (Z : ProbOracleComp (QPorts WZ LE E) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M.runState (OracleComp.withStop (portStop stop) Z) ρ).map (fun ⟨⟨result, _⟩, _⟩ => result) =
      (M.runState (OracleComp.untilCall (portStop stop) Z) ρ).map (fun x => x.1) := by
  have h := congrArg (PMF.map Prod.fst) (runState_withStop_map_obs M stop (fun _ => True)
    (fun _ => ()) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => ⟨trivial, rfl⟩) Z ρ)
  rw [PMF.map_comp, PMF.map_comp] at h
  exact h

/-- **A write-once record has the same law at the end of the run as at the stop**, under the
hypotheses of `runState_withStop_map_obs`. An expectation over the final state of a function of
the record is the same expectation over the truncated run. -/
theorem runState_map_obs_eq_untilCall
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (stop : (q : ιE) → E q → Option β) (frozen : M.State → Prop) {X : Type} (obs : M.State → X)
    (hstop : ∀ (q : ιE) (s : M.State) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × M.State) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((M.handle q).run s) t).support →
        (let (reply, state) := x.1; (stop q reply).isSome → frozen state))
    (hfrozen : ∀ (q : ιE) (s : M.State), frozen s → ∀ {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × M.State) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((M.handle q).run s) t).support →
        frozen (activationState x) ∧ obs (activationState x) = obs s)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M.runState Z ρ).map (fun x => obs x.2) =
      (M.runState (OracleComp.untilCall (portStop stop) Z) ρ).map (fun x => obs x.2) := by
  calc (M.runState Z ρ).map (fun x => obs x.2)
      = (M.runState (OracleComp.withStop (portStop stop) Z) ρ).map
          (Prod.snd ∘ fun x => (x.1.1, obs x.2)) := by
        conv_lhs => rw [← OracleComp.snd_withStop (portStop stop) Z]
        rw [runState_eq_closedCall, runState_eq_closedCall, PMF.map_bind, PMF.map_bind]
        refine congrArg _ (funext fun s => ?_)
        rw [ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]
        rfl
    _ = (M.runState (OracleComp.untilCall (portStop stop) Z) ρ).map
          (Prod.snd ∘ fun x => (x.1, obs x.2)) := by
        rw [← PMF.map_comp, ← PMF.map_comp,
          runState_withStop_map_obs M stop frozen obs hstop hfrozen Z ρ]
    _ = _ := rfl

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
