/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SubmitLatch
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Call Budgets, Latch Soundness, Non-Interference, and Sharpness for `SubmitLatch`

This module is **original library infrastructure** (no cited theorem) building on the shared
honest-submitter write-once latch relation `SubmitLatchRel`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/SubmitLatch.lean`). It packages the canonical
one-shot submit-latch ideal functionality `fsubmitLatch` in the static-corruption pull-based UC
execution model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`) and establishes four concrete
properties over arbitrary static corruption sets `C : Finset (Fin n)` and `{Resource : Type*}`-
polymorphic resource predicates `Within`:

1. **Zero-call concrete machine budget & execution invariant (`fsubmitLatch_isBounded`,
   `fsubmitLatch_rel_of_mem_support_execMachine`, `fsubmitLatch_honest_read_eq_submitted`).**
   Every activation of `fsubmitLatch` has call budget `0`, preserves `SubmitLatchRel` and
   `released = true → outcome.isSome` across arbitrary `execMachine` runs, and ensures that when
   `submitter ∉ C` every `read` output equals `.latched (some m)` for the recorded submission.
2. **Concrete latch-immutability soundness (`submitLatchSoundnessGame_eq_pure_false`,
   `succWithin_submitLatchSoundnessGame`) & `2`-query non-vacuity sharpness
   (`succProbability_submitLatchOverwrite_eq_one`).** `fsubmitLatchGuard` instruments `fsubmitLatch`
   with a `violated` flag checking all four latch-safety clauses (submission immutability, outcome
   immutability, honest-submitter outcome validity, and no release before latching). With write-once
   protection enabled (`allowOverwrite = false`), `submitLatchSoundnessGame` evaluates to
   `PMF.pure false` for every adversary `A` and corruption set `C`, giving `Game.SuccWithin ... 0`.
   Removing write-once submission protection (`allowOverwrite = true`) allows the `2`-query
   environment `submitLatchOverwriteEnv` to raise `violated` with probability `1` for every
   adversary `A` whenever `submitter ∉ C` and `m₀ ≠ m₁`.
3. **Pre-finalization non-interference (`exec_fsubmitLatchChallenge_preFinalize_eq`,
   `indistinguishableWithin_fsubmitLatchChallenge_preFinalize`) & `3`-query post-finalize sharpness
   (`eval_exec_submitLatchFinalizeDist`, `advantage_fsubmitLatchChallenge_eq_one`).** In the
   left-or-right wrapper `fsubmitLatchChallenge`, holding back `.finalize` (`finalizeEnabled =
   false`) yields identical executions across worlds `b = false` and `b = true` for every adversary
   `A` and every corruption set `C` (including `submitter ∈ C`). Enabling `.finalize`
   (`finalizeEnabled = true`) gives exact distinguishing advantage `1` at `3` queries via
   `submitLatchFinalizeDist` whenever `submitter ∉ C` and `m₀ ≠ m₁`.
4. **Behavioral sharpness separations (`advantage_fsubmitLatch_vs_overwritable_eq_one`,
   `advantage_fsubmitLatch_vs_earlyRelease_eq_one`).** `submitLatchResubmitDist` (`4` queries)
   separates `fsubmitLatch` from `fsubmitLatchOverwritable` with exact advantage `1` for
   `submitter ∉ C` and `m₀ ≠ m₁`, and `submitLatchEarlyReleaseDist` (`2` queries) separates
   `fsubmitLatch` from `fsubmitLatchEarlyRelease` with exact advantage `1` for every corruption set
   `C`. Callers refute any bound `< 1` directly via `Game.IndistinguishableWithin.not_of_lt` or
   `Game.SuccWithin.not_of_lt`.

## Scope and model conventions

All statements live in the statistical, unbounded-local-computation, fixed-`n`-party,
static-corruption, pull-only UC port model (#6043, #11047). Concrete zero-error bounds hold for all
adversaries, environments, and `{Resource : Type*}`-indexed predicates `Within`, and carry no
running-time assumptions. Query bounds on attack environments use `OracleComp.IsQueryBounded` (total
calls, matching `ucWithinCalls`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.SubmitLatchInput`, `Cslib.Crypto.Protocols.UC.SubmitLatchOutput`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchBackQ`, `Cslib.Crypto.Protocols.UC.SubmitLatchBackR`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchState`, `Cslib.Crypto.Protocols.UC.fsubmitLatch`: ports,
  state, transitions, and canonical one-shot submit-latch ideal functionality.
* `Cslib.Crypto.Protocols.UC.SubmitLatchGuardState`, `Cslib.Crypto.Protocols.UC.fsubmitLatchGuard`,
  `Cslib.Crypto.Protocols.UC.submitLatchSoundnessGame`,
  `Cslib.Crypto.Protocols.UC.submitLatchOverwriteEnv`: instrumented latch-safety monitor, concrete
  one-sided soundness game, and `2`-query non-vacuity attack.
* `Cslib.Crypto.Protocols.UC.SubmitLatchChallengeInput`,
  `Cslib.Crypto.Protocols.UC.fsubmitLatchChallenge`,
  `Cslib.Crypto.Protocols.UC.submitLatchFinalizeDist`: left-or-right pre-finalization wrapper and
  `3`-query post-finalize distinguisher.
* `Cslib.Crypto.Protocols.UC.fsubmitLatchOverwritable`,
  `Cslib.Crypto.Protocols.UC.submitLatchResubmitDist`,
  `Cslib.Crypto.Protocols.UC.fsubmitLatchEarlyRelease`,
  `Cslib.Crypto.Protocols.UC.submitLatchEarlyReleaseDist`: broken overwritable and early-release
  variants with `4`-query and `2`-query exact distinguishers.

## Main results

* `Cslib.Crypto.Protocols.UC.fsubmitLatch_isBounded`,
  `Cslib.Crypto.Protocols.UC.fsubmitLatchGuard_isBounded`: exact `0`-call concrete machine budgets.
* `Cslib.Crypto.Protocols.UC.fsubmitLatch_rel_of_mem_support_execMachine`,
  `Cslib.Crypto.Protocols.UC.fsubmitLatch_honest_read_eq_submitted`: multi-step `SubmitLatchRel`
  and honest-submitter validity across arbitrary `execMachine` executions.
* `Cslib.Crypto.Protocols.UC.submitLatchSoundnessGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.succWithin_submitLatchSoundnessGame`,
  `Cslib.Crypto.Protocols.UC.succProbability_submitLatchOverwrite_eq_one`: concrete `0`-error latch
  soundness over arbitrary `{Resource : Type*}` and `= 1` non-vacuity separation at `2` queries.
* `Cslib.Crypto.Protocols.UC.exec_fsubmitLatchChallenge_preFinalize_eq`,
  `Cslib.Crypto.Protocols.UC.indistinguishableWithin_fsubmitLatchChallenge_preFinalize`,
  `Cslib.Crypto.Protocols.UC.eval_exec_submitLatchFinalizeDist`,
  `Cslib.Crypto.Protocols.UC.advantage_fsubmitLatchChallenge_eq_one`: pre-finalization
  non-interference (`0` error, arbitrary `C`) and exact `= 1` post-finalize sharpness at `3`
  queries.
* `Cslib.Crypto.Protocols.UC.advantage_fsubmitLatch_vs_overwritable_eq_one`,
  `Cslib.Crypto.Protocols.UC.advantage_fsubmitLatch_vs_earlyRelease_eq_one`: exact `= 1`
  re-submission overwrite and release-before-submit boundary separations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  functionalities.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Canonical one-shot submit-latch ideal functionality -/

/-- Party inputs of `fsubmitLatch`: `submitter` records a payload once with `submit m`, and any
party reads the released outcome with `read`. -/
inductive SubmitLatchInput (M : Type) : Type
  | submit (m : M)
  | read
  deriving DecidableEq, Repr

/-- Party outputs of `fsubmitLatch`: `latched (some m)` is a finalized value and `latched none` is
an agreed corrupt-submitter fallback. -/
inductive SubmitLatchOutput (M : Type) : Type
  | latched (v : Option M)
  deriving DecidableEq, Repr

/-- Backdoor queries of `fsubmitLatch`: inspect public latch status (`poll`), finalize an honest
submitter's recorded message (`finalize`), latch an outcome for a corrupt submitter
(`corruptLatch v`), or release a latched outcome to party reads (`release`). -/
inductive SubmitLatchBackQ (M : Type) : Type
  | poll
  | finalize
  | corruptLatch (v : Option M)
  | release
  deriving DecidableEq, Repr

/-- Backdoor replies of `fsubmitLatch`: status snapshot (exposing only `hasSubmitted`, `outcome`,
and `released`, without leaking an unfinalized honest payload) or acknowledgement. -/
inductive SubmitLatchBackR (M : Type) : Type
  | status (hasSubmitted : Bool) (outcome : Option (Option M)) (released : Bool)
  | ack
  deriving DecidableEq, Repr

/-- Private state of `fsubmitLatch n submitter M`. -/
structure SubmitLatchState (M : Type) : Type where
  /-- Whether `submitter` belongs to the static corruption set `C`. -/
  submitterCorrupt : Bool
  /-- First message recorded by `submitter` while `outcome` is still `none`. -/
  submitted : Option M := none
  /-- Immutable latched outcome once finalized or corrupt-latched (`none` before latching). -/
  outcome : Option (Option M) := none
  /-- Whether the latched outcome has been released to party `read` queries. -/
  released : Bool := false
  deriving DecidableEq, Repr

/-- Pure party-port transition of `fsubmitLatch`. Only `submitter` can write `submitted` while
`submitted` and `outcome` are both `none`, and `read` returns `outcome.map .latched` once
`released = true`. -/
@[expose] def SubmitLatchState.onInput {n : ℕ} {M : Type} (submitter i : Fin n)
    (x : SubmitLatchInput M) (s : SubmitLatchState M) :
    Option (SubmitLatchOutput M) × SubmitLatchState M :=
  match x with
  | .submit m =>
    if i = submitter ∧ s.submitted.isNone ∧ s.outcome.isNone then
      (none, { s with submitted := some m })
    else (none, s)
  | .read =>
    if s.released then (s.outcome.map .latched, s) else (none, s)

/-- Pure backdoor transition of `fsubmitLatch`. When `!s.submitterCorrupt`, `finalize` latches
`some (some m)` only once `s.submitted = some m`, and `release` sets `released := true` only once
`s.outcome.isSome`. -/
@[expose] def SubmitLatchState.onBackdoor {M : Type} (q : SubmitLatchBackQ M)
    (s : SubmitLatchState M) : SubmitLatchBackR M × SubmitLatchState M :=
  match q with
  | .poll => (.status s.submitted.isSome s.outcome s.released, s)
  | .finalize =>
    match s.submitted with
    | some m =>
      if !s.submitterCorrupt ∧ s.outcome.isNone then
        (.ack, { s with outcome := some (some m) })
      else (.ack, s)
    | none => (.ack, s)
  | .corruptLatch v =>
    if s.submitterCorrupt ∧ s.outcome.isNone then
      (.ack, { s with outcome := some v })
    else (.ack, s)
  | .release =>
    if s.outcome.isSome then (.ack, { s with released := true }) else (.ack, s)

/-- Canonical `n`-party one-shot submit-latch ideal functionality `fsubmitLatch n submitter M`. -/
@[expose] def fsubmitLatch (n : ℕ) (submitter : Fin n) (M : Type) :
    IdealFunctionality n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) where
  State := SubmitLatchState M
  init _ C := pure { submitterCorrupt := decide (submitter ∈ C) }
  onInput i x s := pure (s.onInput submitter i x)
  onBackdoor q s := pure (s.onBackdoor q)

/-- Every activation of `fsubmitLatch` has concrete call budget `0` for any corruption set `C`. -/
theorem fsubmitLatch_isBounded (n : ℕ) (submitter : Fin n) (M : Type) (κ : ℕ)
    (C : Finset (Fin n)) :
    ((fsubmitLatch n submitter M).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ 0

/-- Per-activation latch invariant of `fsubmitLatch`: `SubmitLatchRel` together with
`released = true → outcome.isSome` preservation. -/
private abbrev LatchStepRel {M : Type} (s₁ s₂ : SubmitLatchState M) : Prop :=
  SubmitLatchRel (fun s => s.submitterCorrupt = false)
    SubmitLatchState.submitted SubmitLatchState.outcome s₁ s₂ ∧
    ((s₁.released = true → s₁.outcome.isSome = true) →
      (s₂.released = true → s₂.outcome.isSome = true))

private theorem latchStepRel_refl {M : Type} (s : SubmitLatchState M) : LatchStepRel s s :=
  ⟨SubmitLatchRel.refl _ _ _ s, fun h => h⟩

private theorem latchStepRel_trans {M : Type} {a b c : SubmitLatchState M}
    (hab : LatchStepRel a b) (hbc : LatchStepRel b c) : LatchStepRel a c :=
  ⟨hab.1.trans hbc.1, fun h => hbc.2 (hab.2 h)⟩

private theorem latchStepRel_onInput {n : ℕ} {M : Type} (submitter i : Fin n)
    (x : SubmitLatchInput M) (s : SubmitLatchState M) :
    LatchStepRel s (s.onInput submitter i x).2 := by
  cases x with
  | submit m =>
    dsimp only [SubmitLatchState.onInput]
    split_ifs with h
    · exact ⟨SubmitLatchRel.submit Iff.rfl h.2.1 rfl, fun hr => hr⟩
    · exact latchStepRel_refl s
  | read =>
    dsimp only [SubmitLatchState.onInput]
    split_ifs <;> exact latchStepRel_refl s

private theorem latchStepRel_onBackdoor {M : Type} (q : SubmitLatchBackQ M)
    (s : SubmitLatchState M) : LatchStepRel s (s.onBackdoor q).2 := by
  cases q with
  | poll => exact latchStepRel_refl s
  | finalize =>
    dsimp only [SubmitLatchState.onBackdoor]
    cases hsub : s.submitted with
    | none => exact latchStepRel_refl s
    | some m =>
      split_ifs with h
      · exact ⟨SubmitLatchRel.finalize Iff.rfl hsub h.2 hsub.symm rfl, fun _ _ => rfl⟩
      · exact latchStepRel_refl s
  | corruptLatch v =>
    dsimp only [SubmitLatchState.onBackdoor]
    split_ifs with h
    · exact ⟨SubmitLatchRel.corruptLatch Iff.rfl
        (fun hc => by rw [hc] at h; cases h.1) h.2 rfl, fun _ _ => rfl⟩
    · exact latchStepRel_refl s
  | release =>
    dsimp only [SubmitLatchState.onBackdoor]
    split_ifs with h
    · exact ⟨SubmitLatchRel.of_eq Iff.rfl rfl rfl, fun _ _ => h⟩
    · exact latchStepRel_refl s

/-- Multi-step execution invariant of `fsubmitLatch`: across any run of
`execMachine (fsubmitLatch n submitter M).toProtocol A κ C` for arbitrary adversary `A` and
corruption set `C`, the functionality state satisfies `SubmitLatchRel` and preserves
`released = true → outcome.isSome = true`. -/
theorem fsubmitLatch_rel_of_mem_support_execMachine {n : ℕ} {M AdvQ AdvR α : Type}
    (submitter : Fin n) (A : ExecAdversary n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (SubmitLatchInput M) (SubmitLatchOutput M) AdvQ AdvR) α)
    (st₀ : (execMachine (fsubmitLatch n submitter M).toProtocol A κ C).State)
    {a : α} {st₁ : (execMachine (fsubmitLatch n submitter M).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fsubmitLatch n submitter M).toProtocol A κ C).runFrom prog st₀)).support) :
    SubmitLatchRel (fun s => s.submitterCorrupt = false)
        SubmitLatchState.submitted SubmitLatchState.outcome st₀.2 st₁.2 ∧
      ((st₀.2.released = true → st₀.2.outcome.isSome = true) →
        (st₁.2.released = true → st₁.2.outcome.isSome = true)) := by
  refine execMachine_invariant_of_mem_support_runFrom (fsubmitLatch n submitter M).toProtocol
    A κ C LatchStepRel latchStepRel_refl latchStepRel_trans (fun q s r hr => ?_) prog st₀ hx
  rcases q with ⟨i, x⟩ | bq
  · have hr1 := (PMF.mem_support_pure_iff _ _).mp
      ((congrArg (fun p : PMF (Option (SubmitLatchOutput M) × SubmitLatchState M) =>
          (r.1, r.2) ∈ p.support)
        ((closeEval_toProtocol_inl (F := fsubmitLatch n submitter M) κ C i x s).trans
          (ProbComp.eval_pure _))).mp hr)
    exact (Prod.mk.inj hr1).2 ▸ latchStepRel_onInput submitter i x s
  · have hr1 := (PMF.mem_support_pure_iff _ _).mp
      ((congrArg (fun p : PMF (SubmitLatchBackR M × SubmitLatchState M) =>
          (r.1, r.2) ∈ p.support)
        ((closeEval_toProtocol_inr (F := fsubmitLatch n submitter M) κ C bq s).trans
          (ProbComp.eval_pure _))).mp hr)
    exact (Prod.mk.inj hr1).2 ▸ latchStepRel_onBackdoor bq s

/-- **Honest-submitter validity of `fsubmitLatch`:** when `submitter ∉ C`, if any party `i` receives
`some (.latched v)` on `read` at a state reached from initialization by an arbitrary adversary `A`
and environment program `prog`, then `st₁.2.released = true` and `v = some m` for the recorded
submission `st₁.2.submitted = some m`. -/
theorem fsubmitLatch_honest_read_eq_submitted {n : ℕ} {M AdvQ AdvR α : Type}
    (submitter : Fin n) (A : ExecAdversary n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin n)} (hs : submitter ∉ C)
    (prog : ProbOracleComp (execSpec n (SubmitLatchInput M) (SubmitLatchOutput M) AdvQ AdvR) α)
    {st₀ : (execMachine (fsubmitLatch n submitter M).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (fsubmitLatch n submitter M).toProtocol A κ C).init.eval.support)
    {a : α} {st₁ : (execMachine (fsubmitLatch n submitter M).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fsubmitLatch n submitter M).toProtocol A κ C).runFrom prog st₀)).support)
    {i : Fin n} {v : Option M}
    (hread : (st₁.2.onInput submitter i .read).1 = some (.latched v)) :
    st₁.2.released = true ∧ ∃ m, st₁.2.submitted = some m ∧ v = some m := by
  have hinit : st₀.2 = { submitterCorrupt := decide (submitter ∈ C) } := by
    have hP := (mem_support_execMachine_init hst₀).2
    supp_cases hP [IdealFunctionality.toProtocol, fsubmitLatch]
    exact hP
  have hrel := (fsubmitLatch_rel_of_mem_support_execMachine submitter A κ C prog st₀ hx).1
  dsimp only [SubmitLatchState.onInput] at hread
  split_ifs at hread with hrelFlag
  · cases hout : st₁.2.outcome with
    | none => rw [hout] at hread; cases hread
    | some w =>
      rw [hout] at hread
      have hvw : w = v := by cases hread; rfl
      subst hvw
      have hhon : st₀.2.submitterCorrupt = false := by rw [hinit, decide_eq_false hs]
      have hout₀ : st₀.2.outcome = none := by rw [hinit]
      exact ⟨hrelFlag, hrel.honest_outcome_of_none hhon hout₀ hout⟩

/-! ### Concrete latch-immutability soundness (`Game.SuccWithin`) and non-vacuity sharpness -/

/-- State of the instrumented latch-safety monitor `fsubmitLatchGuard`. -/
structure SubmitLatchGuardState (M : Type) : Type where
  /-- Underlying submit-latch state. -/
  latch : SubmitLatchState M
  /-- Sticky violation flag raised if any latch-safety clause fails on any activation. -/
  violated : Bool := false
  deriving DecidableEq, Repr

/-- Decidable single-step latch-violation predicate checking all four safety clauses:
submission immutability, outcome immutability, honest-submitter outcome validity, and no release
before an outcome is latched. -/
@[expose] def SubmitLatchGuardState.badTransition {M : Type} [DecidableEq M]
    (prev next : SubmitLatchState M) : Bool :=
  (prev.submitted.any fun m => next.submitted != some m) ||
    (prev.outcome.any fun v => next.outcome != some v) ||
    (!next.submitterCorrupt &&
      next.outcome.any fun v => next.submitted.map some != some v) ||
    (next.released && next.outcome.isNone)

/-- Party-port transition of `fsubmitLatchGuard`: with `allowOverwrite = false` it matches
`SubmitLatchState.onInput`; with `allowOverwrite = true`, a repeat `submit m` from `submitter`
overwrites `submitted` while `outcome` is `none`. Every step updates `violated`. -/
@[expose] def SubmitLatchGuardState.onInput {n : ℕ} {M : Type} [DecidableEq M]
    (allowOverwrite : Bool) (submitter i : Fin n) (x : SubmitLatchInput M)
    (s : SubmitLatchGuardState M) :
    Option (SubmitLatchOutput M) × SubmitLatchGuardState M :=
  let step :=
    match allowOverwrite, x with
    | true, .submit m =>
      if i = submitter ∧ s.latch.outcome.isNone then
        (none, { s.latch with submitted := some m })
      else (none, s.latch)
    | _, _ => s.latch.onInput submitter i x
  (step.1, { latch := step.2, violated := s.violated || badTransition s.latch step.2 })

/-- Backdoor transition of `fsubmitLatchGuard`: runs `SubmitLatchState.onBackdoor` and updates
`violated`. -/
@[expose] def SubmitLatchGuardState.onBackdoor {M : Type} [DecidableEq M]
    (q : SubmitLatchBackQ M) (s : SubmitLatchGuardState M) :
    SubmitLatchBackR M × SubmitLatchGuardState M :=
  let step := s.latch.onBackdoor q
  (step.1, { latch := step.2, violated := s.violated || badTransition s.latch step.2 })

/-- `fsubmitLatch` instrumented with `SubmitLatchGuardState`. With `allowOverwrite = false` its
visible behavior is identical to `fsubmitLatch`; `allowOverwrite = true` drops the write-once
submission guard to witness non-vacuity of the violation predicate. -/
@[expose] def fsubmitLatchGuard (n : ℕ) (submitter : Fin n) (M : Type) [DecidableEq M]
    (allowOverwrite : Bool) :
    IdealFunctionality n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) where
  State := SubmitLatchGuardState M
  init _ C := pure { latch := { submitterCorrupt := decide (submitter ∈ C) } }
  onInput i x s := pure (s.onInput allowOverwrite submitter i x)
  onBackdoor q s := pure (s.onBackdoor q)

/-- Every activation of `fsubmitLatchGuard` has concrete call budget `0` for any corruption set
`C`. -/
theorem fsubmitLatchGuard_isBounded (n : ℕ) (submitter : Fin n) (M : Type) [DecidableEq M]
    (allowOverwrite : Bool) (κ : ℕ) (C : Finset (Fin n)) :
    ((fsubmitLatchGuard n submitter M allowOverwrite).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ 0

/-- Concrete one-sided latch-soundness game for `fsubmitLatchGuard`: initializes
`execMachine (fsubmitLatchGuard n submitter M allowOverwrite).toProtocol A κ test.corrupted`, runs
`test.env κ test.aux`, and outputs the final `violated` flag. -/
@[expose] noncomputable def submitLatchSoundnessGame (n : ℕ) (submitter : Fin n) (M : Type)
    [DecidableEq M] (allowOverwrite : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) AdvQ AdvR)
    (test : UCTest n (SubmitLatchInput M) (SubmitLatchOutput M) AdvQ AdvR) (κ : ℕ) : Game :=
  let MExec := execMachine (fsubmitLatchGuard n submitter M allowOverwrite).toProtocol A κ
    test.corrupted
  MExec.init.eval.bind fun st₀ =>
    (Machine.closeEval (MExec.runFrom (test.env κ test.aux) st₀)).map fun (_, _, sF) =>
      sF.violated

private def GuardSafe {M : Type} (s : SubmitLatchGuardState M) : Prop :=
  s.violated = false ∧
    (s.latch.submitterCorrupt = false →
      ∀ v, s.latch.outcome = some v → ∃ m, s.latch.submitted = some m ∧ v = some m) ∧
    (s.latch.released = true → s.latch.outcome.isSome = true)

private theorem badTransition_eq_false_of_step {M : Type} [DecidableEq M]
    {prev next : SubmitLatchState M} (hrel : LatchStepRel prev next)
    (hprev : prev.submitterCorrupt = false →
      ∀ v, prev.outcome = some v → ∃ m, prev.submitted = some m ∧ v = some m)
    (hrelPrev : prev.released = true → prev.outcome.isSome = true) :
    SubmitLatchGuardState.badTransition prev next = false := by
  have hsub : (prev.submitted.any fun m => next.submitted != some m) = false := by
    cases hm : prev.submitted with
    | none => rfl
    | some m => simp [hrel.1.submitted_mono m hm]
  have hout : (prev.outcome.any fun v => next.outcome != some v) = false := by
    cases hv : prev.outcome with
    | none => rfl
    | some v => simp [hrel.1.outcome_mono v hv]
  have hhon : (!next.submitterCorrupt &&
      next.outcome.any fun v => next.submitted.map some != some v) = false := by
    cases hc : next.submitterCorrupt with
    | true => rfl
    | false =>
      cases hv : next.outcome with
      | none => rfl
      | some v =>
        obtain ⟨m, hm, rfl⟩ :=
          hrel.1.honest_outcome (hrel.1.honest_iff.mp hc) (hprev (hrel.1.honest_iff.mp hc)) v hv
        simp [hm]
  have hrelease : (next.released && next.outcome.isNone) = false := by
    cases hr : next.released with
    | false => rfl
    | true =>
      have hs := hrel.2 hrelPrev hr
      cases ho : next.outcome <;> simp_all
  simp [SubmitLatchGuardState.badTransition, hsub, hout, hhon, hrelease]

private theorem guardSafe_step {M : Type} [DecidableEq M] {s : SubmitLatchGuardState M}
    {next : SubmitLatchState M} (hs : GuardSafe s) (hrel : LatchStepRel s.latch next) :
    GuardSafe (SubmitLatchGuardState.mk next
      (s.violated || SubmitLatchGuardState.badTransition s.latch next)) := by
  obtain ⟨hv, hhon, hrelPrev⟩ := hs
  refine ⟨?_, ?_, hrel.2 hrelPrev⟩
  · rw [hv, badTransition_eq_false_of_step hrel hhon hrelPrev]
    rfl
  · intro hc v hv'
    exact hrel.1.honest_outcome (hrel.1.honest_iff.mp hc) (hhon (hrel.1.honest_iff.mp hc)) v hv'

/-- **Unconditional latch soundness:** with write-once protection (`allowOverwrite = false`),
`submitLatchSoundnessGame` evaluates to `PMF.pure false` for every adversary `A`, every static
corruption set `test.corrupted` (including `submitter ∈ test.corrupted`), and every environment. -/
theorem submitLatchSoundnessGame_eq_pure_false (n : ℕ) (submitter : Fin n) (M : Type)
    [DecidableEq M] {AdvQ AdvR : Type}
    (A : ExecAdversary n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) AdvQ AdvR)
    (test : UCTest n (SubmitLatchInput M) (SubmitLatchOutput M) AdvQ AdvR) (κ : ℕ) :
    submitLatchSoundnessGame n submitter M false A test κ = PMF.pure false := by
  dsimp only [submitLatchSoundnessGame]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ => ?_
  refine PMF.map_eq_pure_iff.2 fun res hres => ?_
  have hinit : GuardSafe st₀.2 := by
    have hP := (mem_support_execMachine_init hst₀).2
    supp_cases hP [IdealFunctionality.toProtocol, fsubmitLatchGuard]
    rw [hP]
    exact ⟨rfl, (fun _ _ h => by cases h), (fun h => by cases h)⟩
  refine (execMachine_invariant_of_mem_support_runFrom
    (fsubmitLatchGuard n submitter M false).toProtocol A κ test.corrupted
    (fun a b => GuardSafe a → GuardSafe b) (fun _ h => h) (fun hab hbc h => hbc (hab h))
    (fun q s r hr hs => ?_) (test.env κ test.aux) st₀ hres hinit).1
  rcases q with ⟨i, x⟩ | bq
  · have hr1 := (PMF.mem_support_pure_iff _ _).mp
      ((congrArg (fun p : PMF (Option (SubmitLatchOutput M) × SubmitLatchGuardState M) =>
          (r.1, r.2) ∈ p.support)
        ((closeEval_toProtocol_inl (F := fsubmitLatchGuard n submitter M false)
          κ test.corrupted i x s).trans (ProbComp.eval_pure _))).mp hr)
    exact (Prod.mk.inj hr1).2 ▸ guardSafe_step hs (latchStepRel_onInput submitter i x s.latch)
  · have hr1 := (PMF.mem_support_pure_iff _ _).mp
      ((congrArg (fun p : PMF (SubmitLatchBackR M × SubmitLatchGuardState M) =>
          (r.1, r.2) ∈ p.support)
        ((closeEval_toProtocol_inr (F := fsubmitLatchGuard n submitter M false)
          κ test.corrupted bq s).trans (ProbComp.eval_pure _))).mp hr)
    exact (Prod.mk.inj hr1).2 ▸ guardSafe_step hs (latchStepRel_onBackdoor bq s.latch)

/-- **Concrete `0`-error latch soundness (`Game.SuccWithin`):** over arbitrary `{Resource : Type*}`
and `Within`, `submitLatchSoundnessGame n submitter M false A` achieves `Game.SuccWithin` error `0`
for every adversary `A`. -/
theorem succWithin_submitLatchSoundnessGame {Resource : Type*} (n : ℕ) (submitter : Fin n)
    (M : Type) [DecidableEq M] {AdvQ AdvR : Type}
    (A : ExecAdversary n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n (SubmitLatchInput M) (SubmitLatchOutput M) AdvQ AdvR → Prop) :
    Game.SuccWithin (submitLatchSoundnessGame n submitter M false A) Within (fun _ _ => 0) :=
  fun κ _ test _ => by simp [submitLatchSoundnessGame_eq_pure_false, Game.succProbability]

/-- Two-query non-vacuity environment: `submitter` submits `m₀`, then submits `m₁`, and returns
`true`. -/
@[expose] def submitLatchOverwriteEnv {n : ℕ} {M AdvQ AdvR : Type} (submitter : Fin n)
    (m₀ m₁ : M) : Environment n (SubmitLatchInput M) (SubmitLatchOutput M) AdvQ AdvR :=
  fun _ _ => do
    let _ ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) submitter (.submit m₀)
    let _ ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) submitter (.submit m₁)
    pure true

/-- `submitLatchOverwriteEnv` uses at most `2` total calls (`ucWithinCalls κ 2`). -/
theorem submitLatchOverwriteEnv_isQueryBounded {n : ℕ} {M AdvQ AdvR : Type} (submitter : Fin n)
    (m₀ m₁ : M) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (submitLatchOverwriteEnv (AdvQ := AdvQ) (AdvR := AdvR) submitter m₀ m₁ κ z) 2 := by
  dsimp only [submitLatchOverwriteEnv, queryParty]
  have h₁ : OracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := execSpec n (SubmitLatchInput M) (SubmitLatchOutput M)
        AdvQ AdvR) (.inl (submitter, .submit m₀))) 1 :=
    OracleComp.IsCostBounded.query _
  have h₂ : OracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := execSpec n (SubmitLatchInput M) (SubmitLatchOutput M)
        AdvQ AdvR) (.inl (submitter, .submit m₁))) 1 :=
    OracleComp.IsCostBounded.query _
  exact (h₁.bind fun _ => h₂.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- **Non-vacuity sharpness of `submitLatchSoundnessGame`:** once write-once submission protection
is removed (`allowOverwrite = true`), `submitLatchOverwriteEnv submitter m₀ m₁` raises `violated`
with exact probability `1` for **every adversary `A`** whenever `submitter ∉ C` and `m₀ ≠ m₁`. -/
theorem succProbability_submitLatchOverwrite_eq_one {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (submitter : Fin n) (A : ExecAdversary n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) AdvQ AdvR)
    {C : Finset (Fin n)} (hs : submitter ∉ C) {m₀ m₁ : M} (hne : m₀ ≠ m₁)
    (κ : ℕ) (z : List Bool) :
    Game.succProbability (submitLatchSoundnessGame n submitter M true A
      ⟨C, submitLatchOverwriteEnv submitter m₀ m₁, z⟩ κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  dsimp only [submitLatchSoundnessGame]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ => ?_
  rcases st₀ with ⟨sA, sF⟩
  have hP := (mem_support_execMachine_init hst₀).2
  supp_cases hP [IdealFunctionality.toProtocol, fsubmitLatchGuard]
  have hhandle : ∀ (m : M) (sF : SubmitLatchGuardState M),
      ((execMachine (fsubmitLatchGuard n submitter M true).toProtocol A κ C).handle
        (Sum.inl (submitter, .submit m))).run (sA, sF) =
        pure ((sF.onInput true submitter submitter (.submit m)).1,
          (sA, (sF.onInput true submitter submitter (.submit m)).2)) := by
    intro m sF
    rw [execMachine_handle_inl_of_notMem (fsubmitLatchGuard n submitter M true).toProtocol A κ C hs
      (.submit m) (sA, sF)]
    change _ <$> ProbOracleComp.sample
        (((fsubmitLatchGuard n submitter M true).onInput submitter (.submit m)).run sF) = _
    dsimp only [fsubmitLatchGuard, StateT.run]
    rw [ProbOracleComp.sample_pure]
    exact (map_pure _ _).trans rfl
  have hstep : ∀ (m : M) (sF : SubmitLatchGuardState M)
      (cont : (execSpec n (SubmitLatchInput M) (SubmitLatchOutput M) AdvQ AdvR)
          (Sum.inl (submitter, .submit m)) →
        ProbOracleComp (execSpec n (SubmitLatchInput M) (SubmitLatchOutput M) AdvQ AdvR) Bool),
      Machine.closeEval
          ((execMachine (fsubmitLatchGuard n submitter M true).toProtocol A κ C).runFrom
            (queryParty (AdvQ := AdvQ) (AdvR := AdvR) submitter (.submit m) >>= cont) (sA, sF)) =
        Machine.closeEval
          ((execMachine (fsubmitLatchGuard n submitter M true).toProtocol A κ C).runFrom
            (cont (sF.onInput true submitter submitter (.submit m)).1)
            (sA, (sF.onInput true submitter submitter (.submit m)).2)) :=
    fun m sF cont => Machine.closeEval_runFrom_query_pure
      (execMachine (fsubmitLatchGuard n submitter M true).toProtocol A κ C)
      (Sum.inl (submitter, .submit m)) (sA, sF) _ _ cont (congrArg Machine.closeEval (hhandle m sF))
  have hpure_end : ∀ (a : Bool) (sF : SubmitLatchGuardState M),
      Machine.closeEval
          ((execMachine (fsubmitLatchGuard n submitter M true).toProtocol A κ C).runFrom
            (pure a) (sA, sF)) =
        PMF.pure (a, (sA, sF)) :=
    fun a sF => (congrArg Machine.closeEval (Machine.runFrom_pure
      (execMachine (fsubmitLatchGuard n submitter M true).toProtocol A κ C) a (sA, sF))).trans
      (Machine.closeEval_pure _)
  dsimp only [submitLatchOverwriteEnv]
  simp only [decide_eq_false hs]
  rw [hstep m₀, hstep m₁, hpure_end]
  refine (PMF.pure_map _ _).trans (congrArg PMF.pure ?_)
  simp [SubmitLatchGuardState.onInput, SubmitLatchGuardState.badTransition, bne_iff_ne, hne.symm]

/-! ### Pre-finalization non-interference and post-finalize sharpness -/

/-- Party inputs of `fsubmitLatchChallenge`: `submitter` offers a challenge pair `(m₀, m₁)` and
any party queries `read`. -/
inductive SubmitLatchChallengeInput (M : Type) : Type
  | submitPair (m₀ m₁ : M)
  | read
  deriving DecidableEq, Repr

/-- Party-port transition of `fsubmitLatchChallenge`: `submitPair m₀ m₁` forwards `m₁` if `b` else
`m₀` into `SubmitLatchState.onInput`, and `read` delegates directly. -/
@[expose] def SubmitLatchState.challengeInput {n : ℕ} {M : Type} (submitter i : Fin n) (b : Bool)
    (x : SubmitLatchChallengeInput M) (s : SubmitLatchState M) :
    Option (SubmitLatchOutput M) × SubmitLatchState M :=
  match x with
  | .submitPair m₀ m₁ => s.onInput submitter i (.submit (if b then m₁ else m₀))
  | .read => s.onInput submitter i .read

/-- Left-or-right challenge wrapper around `fsubmitLatch`. When `finalizeEnabled = false`,
`.finalize` is withheld as a no-op (modelling the pre-finalization phase); when `finalizeEnabled =
true`, the backdoor matches `fsubmitLatch` verbatim. -/
@[expose] def fsubmitLatchChallenge (n : ℕ) (submitter : Fin n) (M : Type)
    (finalizeEnabled b : Bool) :
    IdealFunctionality n (SubmitLatchChallengeInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) where
  State := SubmitLatchState M
  init := (fsubmitLatch n submitter M).init
  onInput i x s := pure (s.challengeInput submitter i b x)
  onBackdoor q s := pure <| match finalizeEnabled, q with
    | false, .finalize => (.ack, s)
    | _, q => s.onBackdoor q

/-- Pre-finalization equivalence relation on `SubmitLatchState`: agrees on `submitterCorrupt`,
`submitted.isSome`, `outcome`, and `released`, ignoring the unfinalized value inside `submitted`. -/
private def LatchPreFinalizeRel {M : Type} (s₀ s₁ : SubmitLatchState M) : Prop :=
  s₀.submitterCorrupt = s₁.submitterCorrupt ∧ s₀.submitted.isSome = s₁.submitted.isSome ∧
    s₀.outcome = s₁.outcome ∧ s₀.released = s₁.released

private theorem latchPreFinalizeRel_input {n : ℕ} {M : Type} (submitter i : Fin n)
    (x : SubmitLatchChallengeInput M) {s₀ s₁ : SubmitLatchState M}
    (h : LatchPreFinalizeRel s₀ s₁) :
    (s₀.challengeInput submitter i false x).1 = (s₁.challengeInput submitter i true x).1 ∧
      LatchPreFinalizeRel (s₀.challengeInput submitter i false x).2
        (s₁.challengeInput submitter i true x).2 := by
  obtain ⟨c₀, sub₀, out₀, rel₀⟩ := s₀
  obtain ⟨c₁, sub₁, out₁, rel₁⟩ := s₁
  obtain ⟨rfl, hsub, rfl, rfl⟩ := h
  cases x with
  | submitPair m₀ m₁ =>
    rcases sub₀ with _ | a <;> rcases sub₁ with _ | b <;>
      simp only [SubmitLatchState.challengeInput, SubmitLatchState.onInput,
        Option.isSome_none, Option.isSome_some, Option.isNone_none, Option.isNone_some,
        LatchPreFinalizeRel] at hsub ⊢
    · split_ifs <;> simp
    · cases hsub
    · cases hsub
    · simp
  | read =>
    simp only [SubmitLatchState.challengeInput, SubmitLatchState.onInput, LatchPreFinalizeRel]
    split_ifs <;> simp [hsub]

private theorem latchPreFinalizeRel_backdoor {M : Type} (q : SubmitLatchBackQ M)
    {s₀ s₁ : SubmitLatchState M} (h : LatchPreFinalizeRel s₀ s₁) :
    (match q with | .finalize => (SubmitLatchBackR.ack, s₀) | q => s₀.onBackdoor q).1 =
      (match q with | .finalize => (SubmitLatchBackR.ack, s₁) | q => s₁.onBackdoor q).1 ∧
      LatchPreFinalizeRel
        (match q with | .finalize => (SubmitLatchBackR.ack, s₀) | q => s₀.onBackdoor q).2
        (match q with | .finalize => (SubmitLatchBackR.ack, s₁) | q => s₁.onBackdoor q).2 := by
  obtain ⟨c₀, sub₀, out₀, rel₀⟩ := s₀
  obtain ⟨c₁, sub₁, out₁, rel₁⟩ := s₁
  obtain ⟨rfl, hsub, rfl, rfl⟩ := h
  dsimp only at hsub
  cases q <;> simp only [SubmitLatchState.onBackdoor, LatchPreFinalizeRel] <;>
    (try split_ifs) <;> simp [hsub]

/-- **Pre-finalization non-interference:** when `.finalize` is held back
(`finalizeEnabled = false`), every adversary `A`, every static corruption set `C` (including
`submitter ∈ C`), and every environment `Z` yield identical UC executions in worlds `b = false` and
`b = true`. -/
theorem exec_fsubmitLatchChallenge_preFinalize_eq (n : ℕ) (submitter : Fin n) (M : Type)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SubmitLatchChallengeInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (SubmitLatchChallengeInput M) (SubmitLatchOutput M)
      AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fsubmitLatchChallenge n submitter M false false).toProtocol A C Z κ z =
      exec (fsubmitLatchChallenge n submitter M false true).toProtocol A C Z κ z := by
  rw [exec_eq_exec_dummy (fsubmitLatchChallenge n submitter M false false).toProtocol,
    exec_eq_exec_dummy (fsubmitLatchChallenge n submitter M false true).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, fsubmitLatchChallenge,
    fsubmitLatch, corruptRouter, ProbOracleComp.sample_pure, pure_bind]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine
    (corruptRouter C ((fsubmitLatchChallenge n submitter M false false).toProtocol κ C))
    (corruptRouter C ((fsubmitLatchChallenge n submitter M false true).toProtocol κ C))
    (fun _ => True) LatchPreFinalizeRel (absorbAdversary C A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (p := Sum.elim (fun _ => True) (fun _ => True))
      (fun q => by cases q <;> trivial) _)
    _ _ ⟨rfl, rfl, rfl, rfl⟩ _ _ (fun _ _ _ _ => rfl)
    fun q s₀ s₁ k₀ k₁ _ hrel hk => ?_
  have step : ∀ (m₀ : ProbOracleComp OracleSpec.empty _)
      (m₁ : ProbOracleComp OracleSpec.empty _) (p₀ p₁ : _ × SubmitLatchState M),
      m₀ = pure p₀ → m₁ = pure p₁ → p₀.1 = p₁.1 ∧ LatchPreFinalizeRel p₀.2 p₁.2 →
      (m₀ >>= k₀) = (m₁ >>= k₁) := by
    rintro _ _ ⟨r, a⟩ ⟨_, b⟩ rfl rfl ⟨rfl, hab⟩
    exact (pure_bind _ _).trans ((hk r a b hab).trans (pure_bind _ _).symm)
  have hl := fun b =>
    (fsubmitLatchChallenge n submitter M false b).corruptRouter_handle_inl_run_pure κ C
      (onIn := fun i x s => s.challengeInput submitter i b x) fun _ _ _ => rfl
  let onB : SubmitLatchBackQ M → SubmitLatchState M → SubmitLatchBackR M × SubmitLatchState M :=
    fun q s => match q with | .finalize => (.ack, s) | q => s.onBackdoor q
  have hr := fun b =>
    (fsubmitLatchChallenge n submitter M false b).corruptRouter_handle_inr_run_pure κ C
      (onIn := fun i x s => s.challengeInput submitter i b x) (onBack := onB)
      (fun _ _ _ => rfl) fun q _ => by cases q <;> rfl
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | bq
  · refine step _ _ _ _ (hl false i x s₀) (hl true i x s₁) ?_
    by_cases hi : i ∈ C
    · simp [hi, hrel]
    · simp [hi, latchPreFinalizeRel_input submitter i x hrel]
  · have hinl := fun (b : Bool) (s : SubmitLatchState M) => (hr b (.inl (i, x)) s).trans
      (congrArg pure (routedPure_inl C
        (fun i x s' => SubmitLatchState.challengeInput submitter i b x s') onB i x s))
    have h' := latchPreFinalizeRel_input submitter i x hrel
    refine step _ _ _ _ (hinl false s₀) (hinl true s₁) ?_
    by_cases hi : i ∈ C <;> simp [hi, h', hrel]
  · have hinr := fun (b : Bool) (s : SubmitLatchState M) => (hr b (.inr bq) s).trans
      (congrArg pure (routedPure_inr C
        (fun i x s' => SubmitLatchState.challengeInput submitter i b x s') onB bq s))
    have h' := latchPreFinalizeRel_backdoor bq hrel
    exact step _ _ _ _ (hinr false s₀) (hinr true s₁) ⟨congrArg Sum.inr h'.1, h'.2⟩

/-- **Concrete `0`-error pre-finalization non-interference:** over arbitrary `{Resource : Type*}`
and `Within`, `ucGame` executions of `fsubmitLatchChallenge n submitter M false false` and
`fsubmitLatchChallenge n submitter M false true` are concretely indistinguishable with error `0`
for every adversary `A` and every corruption set `test.corrupted`. -/
theorem indistinguishableWithin_fsubmitLatchChallenge_preFinalize {Resource : Type*} (n : ℕ)
    (submitter : Fin n) (M : Type) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SubmitLatchChallengeInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) AdvQ AdvR)
    (Within : ℕ → Resource →
      UCTest n (SubmitLatchChallengeInput M) (SubmitLatchOutput M) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (fsubmitLatchChallenge n submitter M false false).toProtocol A)
      (ucGame (fsubmitLatchChallenge n submitter M false true).toProtocol A)
      Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    dsimp only [ucGame]
    rw [exec_fsubmitLatchChallenge_preFinalize_eq n submitter M A test.corrupted test.env
      κ test.aux, Game.advantage_self]

/-- Three-query post-finalize distinguisher for `fsubmitLatchChallenge`: `submitter` submits
`(m₀, m₁)`, the adversary calls `finalize`, and then `poll` checks whether `outcome = some
(some m₀)`. -/
@[expose] def submitLatchFinalizeDist {n : ℕ} {M : Type} [DecidableEq M] (submitter : Fin n)
    (m₀ m₁ : M) :
    Environment n (SubmitLatchChallengeInput M) (SubmitLatchOutput M)
      (RoutedNetQ n (SubmitLatchChallengeInput M) (SubmitLatchBackQ M))
      (RoutedNetR (SubmitLatchOutput M) (SubmitLatchBackR M)) :=
  fun _ _ => do
    let _ ← queryParty submitter (.submitPair m₀ m₁)
    let _ ← queryAdv (.inr .finalize)
    let r ← queryAdv (.inr .poll)
    pure <| decide (r = .inr (.status true (some (some m₀)) false))

/-- `submitLatchFinalizeDist` uses at most `3` total calls (`ucWithinCalls κ 3`). -/
theorem submitLatchFinalizeDist_isQueryBounded {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) (m₀ m₁ : M) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (submitLatchFinalizeDist submitter m₀ m₁ κ z) 3 := by
  dsimp only [submitLatchFinalizeDist, queryParty, queryAdv]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem closeEval_corruptRouter_queryParty_pure {n : ℕ} {In Out BackQ BackR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {onIn : Fin n → In → F.State → Option Out × F.State}
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (i : Fin n) (x : In) (s : F.State)
    (cont : (protocolSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
      (Sum.inl (i, x)) → ProbOracleComp (protocolSpec n In Out (RoutedNetQ n In BackQ)
      (RoutedNetR Out BackR)) α) :
    Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
      (queryParty i x >>= cont) s) =
      Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
        (cont (if i ∈ C then (none, s) else onIn i x s).1)
        (if i ∈ C then (none, s) else onIn i x s).2) :=
  Machine.closeEval_runFrom_query_pure (corruptRouter C (F.toProtocol κ C))
    (Sum.inl (i, x)) s _ _ cont
    (congrArg Machine.closeEval (F.corruptRouter_handle_inl_run_pure κ C hIn i x s))

private theorem closeEval_corruptRouter_queryAdv_inr_pure {n : ℕ} {In Out BackQ BackR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {onIn : Fin n → In → F.State → Option Out × F.State}
    {onBack : BackQ → F.State → BackR × F.State}
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s))
    (bq : BackQ) (s : F.State)
    (cont : (protocolSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
      (Sum.inr (Sum.inr bq)) → ProbOracleComp (protocolSpec n In Out (RoutedNetQ n In BackQ)
      (RoutedNetR Out BackR)) α) :
    Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
      (queryAdv (Sum.inr bq) >>= cont) s) =
      Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
        (cont (.inr (onBack bq s).1)) (onBack bq s).2) := by
  refine Machine.closeEval_runFrom_query_pure (corruptRouter C (F.toProtocol κ C))
    (Sum.inr (Sum.inr bq)) s _ _ cont ?_
  rw [F.corruptRouter_handle_inr_run_pure κ C hIn hBack (Sum.inr bq) s]
  exact congrArg (fun p => Machine.closeEval (pure p)) (routedPure_inr C onIn onBack bq s)

private theorem map_fst_closeEval_corruptRouter_pure {n : ℕ} {In Out BackQ BackR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    (a : α) (s : F.State) :
    PMF.map Prod.fst
        (Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (pure a) s)) =
      PMF.pure a := by
  have h1 : Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (pure a) s) =
      PMF.pure (a, s) :=
    (congrArg Machine.closeEval
      (Machine.runFrom_pure (corruptRouter C (F.toProtocol κ C)) a s)).trans
      (Machine.closeEval_pure _)
  exact (congrArg (PMF.map Prod.fst) h1).trans (PMF.pure_map _ _)

/-- Exact evaluation of `submitLatchFinalizeDist` against `fsubmitLatchChallenge n submitter M true
b` and `dummyAdversary` for arbitrary corruption set `C`. When `submitter ∈ C`, `finalize` is a
no-op and both worlds output `PMF.pure false`; when `submitter ∉ C`, world `false` outputs `true`
and world `true` outputs `decide (m₀ = m₁)`. -/
theorem eval_exec_submitLatchFinalizeDist {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) (m₀ m₁ : M) (b : Bool) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (fsubmitLatchChallenge n submitter M true b).toProtocol (dummyAdversary n _ _) C
      (submitLatchFinalizeDist submitter m₀ m₁) κ z).eval =
      PMF.pure (decide (submitter ∉ C) && (!b || decide (m₀ = m₁))) := by
  let F := fsubmitLatchChallenge n submitter M true b
  let onIn := fun i x (s : SubmitLatchState M) => s.challengeInput submitter i b x
  let onBack := fun q (s : SubmitLatchState M) => s.onBackdoor q
  let s₀ : F.State := ({ submitterCorrupt := decide (submitter ∈ C) } : SubmitLatchState M)
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ (ProbComp.eval_pure s₀)]
  dsimp only [submitLatchFinalizeDist]
  rw [closeEval_corruptRouter_queryParty_pure F κ C (onIn := onIn) (fun _ _ _ => rfl),
    closeEval_corruptRouter_queryAdv_inr_pure F κ C (onIn := onIn) (onBack := onBack)
      (fun _ _ _ => rfl) (fun _ _ => rfl),
    closeEval_corruptRouter_queryAdv_inr_pure F κ C (onIn := onIn) (onBack := onBack)
      (fun _ _ _ => rfl) (fun _ _ => rfl)]
  refine (map_fst_closeEval_corruptRouter_pure F κ C _ _).trans ?_
  by_cases hs : submitter ∈ C <;> cases b <;> by_cases hm : m₀ = m₁ <;>
    simp [s₀, onIn, onBack, SubmitLatchState.challengeInput, SubmitLatchState.onInput,
      SubmitLatchState.onBackdoor, hs, hm, Ne.symm]

/-- **Post-finalize sharpness (`= 1`):** once `.finalize` is enabled (`finalizeEnabled = true`),
`submitLatchFinalizeDist` achieves exact distinguishing advantage `1` in `3` queries whenever
`submitter ∉ C` and `m₀ ≠ m₁`. -/
theorem advantage_fsubmitLatchChallenge_eq_one {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) {C : Finset (Fin n)} (hs : submitter ∉ C) {m₀ m₁ : M} (hne : m₀ ≠ m₁)
    (κ : ℕ) (z : List Bool) :
    advantage (fsubmitLatchChallenge n submitter M true false).toProtocol
      (fsubmitLatchChallenge n submitter M true true).toProtocol
      (dummyAdversary n _ _) (dummyAdversary n _ _) C
      (submitLatchFinalizeDist submitter m₀ m₁) κ z = 1 := by
  rw [advantage, eval_exec_submitLatchFinalizeDist, eval_exec_submitLatchFinalizeDist]
  simp only [hs, not_false_eq_true, decide_true, Bool.true_and,
    Bool.not_false, Bool.true_or, Bool.not_true, hne, decide_false, Bool.false_or]
  exact Game.advantage_pure_of_ne (by decide)

/-! ### Exact `= 1` sharpness separations: re-submission overwrite & release-before-submit -/

/-- Broken variant of `fsubmitLatch` that omits the `submitted.isNone` write-once guard on
`.submit`, allowing `submitter` to overwrite `submitted` while `outcome` is `none`. -/
@[expose] def fsubmitLatchOverwritable (n : ℕ) (submitter : Fin n) (M : Type) :
    IdealFunctionality n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) where
  State := SubmitLatchState M
  init := (fsubmitLatch n submitter M).init
  onInput i x s := pure <| match x with
    | .submit m =>
      if i = submitter ∧ s.outcome.isNone then (none, { s with submitted := some m })
      else (none, s)
    | .read => s.onInput submitter i .read
  onBackdoor := (fsubmitLatch n submitter M).onBackdoor

/-- Four-query distinguisher separating `fsubmitLatch` from `fsubmitLatchOverwritable`: `submitter`
submits `m₀`, then submits `m₁`, the adversary calls `finalize`, and `poll` tests whether the
latched outcome kept `m₀`. -/
@[expose] def submitLatchResubmitDist {n : ℕ} {M : Type} [DecidableEq M] (submitter : Fin n)
    (m₀ m₁ : M) :
    Environment n (SubmitLatchInput M) (SubmitLatchOutput M)
      (RoutedNetQ n (SubmitLatchInput M) (SubmitLatchBackQ M))
      (RoutedNetR (SubmitLatchOutput M) (SubmitLatchBackR M)) :=
  fun _ _ => do
    let _ ← queryParty submitter (.submit m₀)
    let _ ← queryParty submitter (.submit m₁)
    let _ ← queryAdv (.inr .finalize)
    let r ← queryAdv (.inr .poll)
    pure <| decide (r = .inr (.status true (some (some m₀)) false))

/-- `submitLatchResubmitDist` uses at most `4` total calls (`ucWithinCalls κ 4`). -/
theorem submitLatchResubmitDist_isQueryBounded {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) (m₀ m₁ : M) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (submitLatchResubmitDist submitter m₀ m₁ κ z) 4 := by
  dsimp only [submitLatchResubmitDist, queryParty, queryAdv]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem eval_exec_resubmitDist_pure {n : ℕ} {M : Type} [DecidableEq M]
    (F : IdealFunctionality n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M))
    (submitter : Fin n) (m₀ m₁ : M) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool)
    (s₀ : F.State)
    (onIn : Fin n → SubmitLatchInput M → F.State → Option (SubmitLatchOutput M) × F.State)
    (onBack : SubmitLatchBackQ M → F.State → SubmitLatchBackR M × F.State)
    (hInit : F.init κ C = pure s₀)
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s)) :
    (exec F.toProtocol (dummyAdversary n _ _) C
      (submitLatchResubmitDist submitter m₀ m₁) κ z).eval =
      let s₁ := if submitter ∈ C then s₀ else (onIn submitter (.submit m₀) s₀).2
      let s₂ := if submitter ∈ C then s₁ else (onIn submitter (.submit m₁) s₁).2
      let s₃ := (onBack .finalize s₂).2
      PMF.pure (decide ((onBack .poll s₃).1 = .status true (some (some m₀)) false)) := by
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _
    (ProbComp.eval_pure s₀ ▸ congrArg ProbComp.eval hInit)]
  dsimp only [submitLatchResubmitDist]
  rw [closeEval_corruptRouter_queryParty_pure F κ C hIn,
    closeEval_corruptRouter_queryParty_pure F κ C hIn,
    closeEval_corruptRouter_queryAdv_inr_pure F κ C hIn hBack,
    closeEval_corruptRouter_queryAdv_inr_pure F κ C hIn hBack]
  refine (map_fst_closeEval_corruptRouter_pure F κ C _ _).trans ?_
  by_cases hs : submitter ∈ C <;> simp [hs]

/-- Exact evaluation of `submitLatchResubmitDist` against `fsubmitLatch` and `dummyAdversary`:
outputs `PMF.pure (decide (submitter ∉ C))` (retaining `m₀` whenever `submitter ∉ C`). -/
theorem eval_exec_fsubmitLatch_resubmitDist {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) (m₀ m₁ : M) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (fsubmitLatch n submitter M).toProtocol (dummyAdversary n _ _) C
      (submitLatchResubmitDist submitter m₀ m₁) κ z).eval =
      PMF.pure (decide (submitter ∉ C)) := by
  rw [eval_exec_resubmitDist_pure (fsubmitLatch n submitter M) submitter m₀ m₁ C κ z
    { submitterCorrupt := decide (submitter ∈ C) }
    (fun i x s => s.onInput submitter i x) (fun q s => s.onBackdoor q)
    rfl (fun _ _ _ => rfl) (fun _ _ => rfl)]
  by_cases hs : submitter ∈ C <;>
    simp [SubmitLatchState.onInput, SubmitLatchState.onBackdoor, hs]

/-- Exact evaluation of `submitLatchResubmitDist` against `fsubmitLatchOverwritable` and
`dummyAdversary`: outputs `PMF.pure (decide (submitter ∉ C) && decide (m₁ = m₀))`. -/
theorem eval_exec_fsubmitLatchOverwritable_resubmitDist {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) (m₀ m₁ : M) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (fsubmitLatchOverwritable n submitter M).toProtocol (dummyAdversary n _ _) C
      (submitLatchResubmitDist submitter m₀ m₁) κ z).eval =
      PMF.pure (decide (submitter ∉ C) && decide (m₁ = m₀)) := by
  rw [eval_exec_resubmitDist_pure (fsubmitLatchOverwritable n submitter M) submitter m₀ m₁ C κ z
    { submitterCorrupt := decide (submitter ∈ C) }
    (fun i x s => match x with
      | .submit m =>
        if i = submitter ∧ s.outcome.isNone then (none, { s with submitted := some m })
        else (none, s)
      | .read => s.onInput submitter i .read)
    (fun q s => s.onBackdoor q) rfl (fun _ _ _ => rfl) (fun _ _ => rfl)]
  by_cases hs : submitter ∈ C <;> simp [SubmitLatchState.onBackdoor, hs]

/-- **Re-submission sharpness (`= 1`):** whenever `submitter ∉ C` and `m₀ ≠ m₁`,
`submitLatchResubmitDist` separates `fsubmitLatch` from `fsubmitLatchOverwritable` with exact
distinguishing advantage `1` in `4` queries. -/
theorem advantage_fsubmitLatch_vs_overwritable_eq_one {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) {C : Finset (Fin n)} (hs : submitter ∉ C) {m₀ m₁ : M} (hne : m₀ ≠ m₁)
    (κ : ℕ) (z : List Bool) :
    advantage (fsubmitLatch n submitter M).toProtocol
      (fsubmitLatchOverwritable n submitter M).toProtocol
      (dummyAdversary n _ _) (dummyAdversary n _ _) C
      (submitLatchResubmitDist submitter m₀ m₁) κ z = 1 := by
  rw [advantage, eval_exec_fsubmitLatch_resubmitDist,
    eval_exec_fsubmitLatchOverwritable_resubmitDist]
  simp only [hs, not_false_eq_true, decide_true, Bool.true_and, hne.symm, decide_false]
  exact Game.advantage_pure_of_ne (by decide)

/-- Broken variant of `fsubmitLatch` that omits the `s.outcome.isSome` guard on `.release`,
allowing `released := true` before any outcome is latched. -/
@[expose] def fsubmitLatchEarlyRelease (n : ℕ) (submitter : Fin n) (M : Type) :
    IdealFunctionality n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) where
  State := SubmitLatchState M
  init := (fsubmitLatch n submitter M).init
  onInput := (fsubmitLatch n submitter M).onInput
  onBackdoor q s := pure <| match q with
    | .release => (.ack, { s with released := true })
    | q => s.onBackdoor q

/-- Two-query distinguisher for the release-before-submit boundary: invokes `.release` before any
submission or finalization, then checks via `.poll` whether `released` became `true`. -/
@[expose] def submitLatchEarlyReleaseDist (n : ℕ) (M : Type) [DecidableEq M] :
    Environment n (SubmitLatchInput M) (SubmitLatchOutput M)
      (RoutedNetQ n (SubmitLatchInput M) (SubmitLatchBackQ M))
      (RoutedNetR (SubmitLatchOutput M) (SubmitLatchBackR M)) :=
  fun _ _ => do
    let _ ← queryAdv (.inr .release)
    let r ← queryAdv (.inr .poll)
    pure <| decide (r = .inr (.status false none true))

/-- `submitLatchEarlyReleaseDist` uses at most `2` total calls (`ucWithinCalls κ 2`). -/
theorem submitLatchEarlyReleaseDist_isQueryBounded (n : ℕ) (M : Type) [DecidableEq M]
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (submitLatchEarlyReleaseDist n M κ z) 2 := by
  dsimp only [submitLatchEarlyReleaseDist, queryAdv]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem eval_exec_earlyReleaseDist_pure {n : ℕ} {M : Type} [DecidableEq M]
    (F : IdealFunctionality n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M))
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) (s₀ : F.State)
    (onIn : Fin n → SubmitLatchInput M → F.State → Option (SubmitLatchOutput M) × F.State)
    (onBack : SubmitLatchBackQ M → F.State → SubmitLatchBackR M × F.State)
    (hInit : F.init κ C = pure s₀)
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s)) :
    (exec F.toProtocol (dummyAdversary n _ _) C
      (submitLatchEarlyReleaseDist n M) κ z).eval =
      PMF.pure (decide ((onBack .poll (onBack .release s₀).2).1 = .status false none true)) := by
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _
    (ProbComp.eval_pure s₀ ▸ congrArg ProbComp.eval hInit)]
  dsimp only [submitLatchEarlyReleaseDist]
  rw [closeEval_corruptRouter_queryAdv_inr_pure F κ C hIn hBack,
    closeEval_corruptRouter_queryAdv_inr_pure F κ C hIn hBack]
  refine (map_fst_closeEval_corruptRouter_pure F κ C _ _).trans ?_
  simp

/-- **Release-before-submit sharpness (`= 1`):** for **every** corruption set `C : Finset (Fin n)`,
`submitLatchEarlyReleaseDist` separates `fsubmitLatch` from `fsubmitLatchEarlyRelease` with exact
distinguishing advantage `1` in `2` queries. -/
theorem advantage_fsubmitLatch_vs_earlyRelease_eq_one {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    advantage (fsubmitLatch n submitter M).toProtocol
      (fsubmitLatchEarlyRelease n submitter M).toProtocol
      (dummyAdversary n _ _) (dummyAdversary n _ _) C
      (submitLatchEarlyReleaseDist n M) κ z = 1 := by
  rw [advantage,
    eval_exec_earlyReleaseDist_pure (fsubmitLatch n submitter M) C κ z
      { submitterCorrupt := decide (submitter ∈ C) }
      (fun i x s => s.onInput submitter i x) (fun q s => s.onBackdoor q)
      rfl (fun _ _ _ => rfl) (fun _ _ => rfl),
    eval_exec_earlyReleaseDist_pure (fsubmitLatchEarlyRelease n submitter M) C κ z
      { submitterCorrupt := decide (submitter ∈ C) }
      (fun i x s => s.onInput submitter i x)
      (fun q s => match q with
        | .release => (.ack, { s with released := true })
        | q => s.onBackdoor q)
      rfl (fun _ _ _ => rfl) (fun _ _ => rfl)]
  simp only [SubmitLatchState.onBackdoor, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    decide_true]
  exact Game.advantage_pure_of_ne (by simp)

end Cslib.Crypto.Protocols.UC
