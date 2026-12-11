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
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Call Budgets, Latch Soundness, and Pre-Finalization Non-Interference for `SubmitLatch`

This module is **original library infrastructure** (no cited theorem) building on the shared
honest-submitter write-once latch relation `SubmitLatchRel`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/SubmitLatch.lean`). It packages the canonical
one-shot submit-latch ideal functionality `fsubmitLatch` in the static-corruption pull-based UC
execution model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`) and establishes three concrete
properties over arbitrary static corruption sets `C : Finset (Fin n)` and `{Resource : Type*}`-
polymorphic resource predicates `Within`:

1. **Zero-call concrete machine budget & execution invariant (`fsubmitLatch_isBounded`,
   `fsubmitLatch_rel_of_mem_support_execMachine`, `fsubmitLatch_honest_read_eq_submitted`).**
   Every activation of `fsubmitLatch` has call budget `0`, preserves `SubmitLatchRel` and
   `released = true → outcome.isSome` across arbitrary `execMachine` runs, and ensures that when
   `submitter ∉ C` every `read` output equals `.latched (some m)` for the recorded submission.
2. **Concrete latch-immutability soundness (`submitLatchSoundnessGame_eq_pure_false`,
   `succWithin_submitLatchSoundnessGame`).** `fsubmitLatchGuard` instruments `fsubmitLatch` with a
   `violated` flag checking all four latch-safety clauses (`SubmitLatchGuardState.badTransition`:
   submission immutability, outcome immutability, honest-submitter outcome validity, and no release
   before latching). With write-once protection enabled (`allowOverwrite = false`),
   `submitLatchSoundnessGame` evaluates to `PMF.pure false` for every adversary `A` and corruption
   set `C`, giving `Game.SuccWithin ... 0`; setting `allowOverwrite = true` drops the write-once
   submission guard so callers can exercise non-vacuity of `badTransition`.
3. **Pre-finalization non-interference (`exec_fsubmitLatchChallenge_preFinalize_eq`,
   `indistinguishableWithin_fsubmitLatchChallenge_preFinalize`).** In the left-or-right wrapper
   `fsubmitLatchChallenge`, holding back `.finalize` (`finalizeEnabled = false`) yields identical
   executions across worlds `b = false` and `b = true` for every adversary `A` and every corruption
   set `C` (including `submitter ∈ C`), giving concrete `0`-error indistinguishability over
   arbitrary `{Resource : Type*}` and `Within`.

## Scope and model conventions

All statements live in the statistical, unbounded-local-computation, fixed-`n`-party,
static-corruption, pull-only UC port model (#6043, #11047). Concrete zero-error bounds hold for all
adversaries, environments, and `{Resource : Type*}`-indexed predicates `Within`, and carry no
running-time assumptions.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SubmitLatchInput`, `Cslib.Crypto.Protocols.UC.SubmitLatchOutput`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchBackQ`, `Cslib.Crypto.Protocols.UC.SubmitLatchBackR`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchState`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchState.onInput`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchState.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.fsubmitLatch`: ports, state, transitions, and canonical one-shot
  submit-latch ideal functionality.
* `Cslib.Crypto.Protocols.UC.SubmitLatchGuardState`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchGuardState.badTransition`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchGuardState.onInput`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchGuardState.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.fsubmitLatchGuard`,
  `Cslib.Crypto.Protocols.UC.submitLatchSoundnessGame`: instrumented latch-safety monitor and
  concrete one-sided soundness game.
* `Cslib.Crypto.Protocols.UC.SubmitLatchChallengeInput`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchState.challengeInput`,
  `Cslib.Crypto.Protocols.UC.fsubmitLatchChallenge`: left-or-right pre-finalization wrapper.

## Main results

* `Cslib.Crypto.Protocols.UC.fsubmitLatch_isBounded`,
  `Cslib.Crypto.Protocols.UC.fsubmitLatchGuard_isBounded`: exact `0`-call concrete machine budgets.
* `Cslib.Crypto.Protocols.UC.fsubmitLatch_rel_of_mem_support_execMachine`,
  `Cslib.Crypto.Protocols.UC.fsubmitLatch_honest_read_eq_submitted`: multi-step `SubmitLatchRel`
  and honest-submitter validity across arbitrary `execMachine` executions.
* `Cslib.Crypto.Protocols.UC.submitLatchSoundnessGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.succWithin_submitLatchSoundnessGame`: concrete `0`-error latch
  soundness over arbitrary `{Resource : Type*}`.
* `Cslib.Crypto.Protocols.UC.exec_fsubmitLatchChallenge_preFinalize_eq`,
  `Cslib.Crypto.Protocols.UC.indistinguishableWithin_fsubmitLatchChallenge_preFinalize`:
  pre-finalization non-interference (`0` error, arbitrary `C`).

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
  · uc_norm [IdealFunctionality.toProtocol, fsubmitLatch, StateT.run] at hr
    supp_cases hr
    exact latchStepRel_onInput submitter i x s
  · uc_norm [IdealFunctionality.toProtocol, fsubmitLatch, StateT.run] at hr
    supp_cases hr
    exact latchStepRel_onBackdoor bq s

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

/-! ### Concrete latch-immutability soundness (`Game.SuccWithin`) -/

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
  · uc_norm [IdealFunctionality.toProtocol, fsubmitLatchGuard, StateT.run] at hr
    supp_cases hr
    exact guardSafe_step hs (latchStepRel_onInput submitter i x s.latch)
  · uc_norm [IdealFunctionality.toProtocol, fsubmitLatchGuard, StateT.run] at hr
    supp_cases hr
    exact guardSafe_step hs (latchStepRel_onBackdoor bq s.latch)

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

/-! ### Pre-finalization non-interference -/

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

end Cslib.Crypto.Protocols.UC
