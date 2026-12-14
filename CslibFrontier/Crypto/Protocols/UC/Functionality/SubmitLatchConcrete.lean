/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SubmitLatch
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import CslibFrontier.Crypto.Protocols.UC.RuntimeCompositionConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Security, Execution Lifting, Runtime Bounds, and Separations for `SubmitLatchRel`

Original library infrastructure (no cited theorem) extending `SubmitLatchRel`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/SubmitLatch.lean`) with algebraic/indexed
composition helpers, UC activation and call-budget lifting, finite-control PTM runtime equivalence
via `ExecReplyBoundedOn`, `0`-error concrete `Game.SuccWithin` monitors, and `1`- and `3`-query
sharpness separations in the static-corruption pull-based UC model (`#6043`, `#11047`):

1. **Monotonicity and composition helpers (`SubmitLatchRel.*`):** honest pre-submitted pinning
   (`honest_outcome_eq_of_submitted`), post-latch branching agreement (`outcome_eq_of_branch`),
   contravariant state pullback (`comap`), indexed `Function.update` composition (`update`), and
   finite trace folding (`foldl`).
2. **UC activation lifting and call-budget bounds:** generic multi-step invariance through
   `corruptRouter` and `execMachine` (`corruptRouter_submitLatchRel_of_mem_support_runFrom`,
   `execMachine_submitLatchRel_of_mem_support_runFrom`,
   `execMachine_submitLatchRel_honest_outcome`),
   together with concrete total-call execution budgets (`isQueryBounded_exec`,
   `isQueryBounded_exec_of_zero`) built on `isBounded_execMachine`.
3. **Computable latch monitors and `0`-error `Game.SuccWithin`:** boolean safety/step monitors
   (`latchOutcomeViolation`, `latchStepViolation`), concrete UC games (`submitLatchOutcomeGame`,
   `submitLatchStepGame`), unconditional `0`-error bounds (`submitLatchOutcome_succWithin`,
   `submitLatchStep_succWithin`), and instantiation on `fbc` (`BroadcastStepRel`).
4. **Finite-control runtime bounds (`WithinEnvControlTime`, `WithinRuntime`):** binary `WordPort`
   presentation (`broadcastBoolInputPort`, `broadcastBoolPartyPort`), `ExecReplyBoundedOn` for
   `fbc`, and runtime-to-`ucWithinCalls` equivalence (`submitLatch_withinEnvControlTime_eq`,
   `fbc_submitLatch_withinRuntime`).
5. **Concrete sharpness / separation witnesses:** minimal `1`- and `3`-query breaks under
   `ucWithinCalls` and `Game.SuccWithin.not_of_lt` establishing the necessity of each condition in
   `SubmitLatchRel`: sender honesty (`corruptSubmitAttackEnv` at `C = {0}`), unlatched pre-state
   before honest finalization (`preemptLatchF`, `preemptLatchAttackEnv` at `C = ∅`), and
   write-once `submitted` (`overwriteSubmitF`, `overwriteLatchAttackEnv` at `C = ∅`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.latchOutcomeViolation`,
  `Cslib.Crypto.Protocols.UC.latchStepViolation`: decidable latch outcome and step-transition
  violation monitors.
* `Cslib.Crypto.Protocols.UC.submitLatchOutcomeGame`,
  `Cslib.Crypto.Protocols.UC.submitLatchStepGame`: concrete UC `Game`s evaluating latch violation
  monitors on final execution states of an `IdealFunctionality`.
* `Cslib.Crypto.Protocols.UC.broadcastBoolInputPort`,
  `Cslib.Crypto.Protocols.UC.broadcastBoolPartyPort`: total polynomial-time `WordPort`
  presentations for Boolean `fbc`.
* `Cslib.Crypto.Protocols.UC.corruptSubmitAttackEnv`, `Cslib.Crypto.Protocols.UC.preemptLatchF`,
  `Cslib.Crypto.Protocols.UC.preemptLatchAttackEnv`, `Cslib.Crypto.Protocols.UC.overwriteSubmitF`,
  `Cslib.Crypto.Protocols.UC.overwriteLatchAttackEnv`: `1`- and `3`-query separation witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.honest_outcome_eq_of_submitted`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchRel.outcome_eq_of_branch`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchRel.comap`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchRel.update`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchRel.foldl`: algebraic and structural latch combinators.
* `Cslib.Crypto.Protocols.UC.execMachine_submitLatchRel_of_mem_support_runFrom`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_exec`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_exec_of_zero`: UC activation lifting and concrete call
  budgets.
* `Cslib.Crypto.Protocols.UC.submitLatchOutcome_succWithin`,
  `Cslib.Crypto.Protocols.UC.submitLatchStep_succWithin`,
  `Cslib.Crypto.Protocols.UC.fbc_submitLatchOutcome_succWithin`,
  `Cslib.Crypto.Protocols.UC.fbc_submitLatchStep_succWithin`: `0`-error concrete `Game.SuccWithin`
  latch guarantees.
* `Cslib.Crypto.Protocols.UC.Computational.execReplyBoundedOn_fbc_bool`,
  `Cslib.Crypto.Protocols.UC.Computational.submitLatch_withinEnvControlTime_eq`,
  `Cslib.Crypto.Protocols.UC.Computational.fbc_submitLatch_withinRuntime`: concrete runtime
  bridges for `SubmitLatchRel` and `fbc`.
* `Cslib.Crypto.Protocols.UC.not_corruptSubmit_outcome_succWithin_lt`,
  `Cslib.Crypto.Protocols.UC.not_preemptLatch_outcome_succWithin_lt`,
  `Cslib.Crypto.Protocols.UC.not_overwriteSubmit_step_succWithin_lt`: `< 1` sharpness separations
  refuting weakened honesty, pre-emption, and overwrite variants under `ucWithinCalls`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Monotonicity and composition helpers for `SubmitLatchRel` -/

namespace SubmitLatchRel

/-- If `s₁` is honest, unlatched (`outcome s₁ = none`), and has recorded `submitted s₁ = some m`,
then any `SubmitLatchRel`-reachable state `s₂` with `outcome s₂ = some v` preserves
`submitted s₂ = some m` and latches `v = some m`. -/
theorem honest_outcome_eq_of_submitted {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ : S} {m : M} {v : Option M}
    (hrel : SubmitLatchRel honest submitted outcome s₁ s₂) (hhon : honest s₁)
    (hnone : outcome s₁ = none) (hsub : submitted s₁ = some m) (hv : outcome s₂ = some v) :
    submitted s₂ = some m ∧ v = some m := by
  have hsub₂ := hrel.submitted_mono m hsub
  obtain ⟨m', hm', rfl⟩ := hrel.honest_outcome_of_none hhon hnone hv
  rw [hsub₂] at hm'
  exact ⟨hsub₂, congrArg some (Option.some.inj hm'.symm)⟩

/-- Once `outcome s₁ = some v`, any two states `s₂` and `s₃` reachable from `s₁` via
`SubmitLatchRel` agree on `outcome`. -/
theorem outcome_eq_of_branch {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ s₃ : S} {v : Option M}
    (hout : outcome s₁ = some v)
    (h₁₂ : SubmitLatchRel honest submitted outcome s₁ s₂)
    (h₁₃ : SubmitLatchRel honest submitted outcome s₁ s₃) :
    outcome s₂ = outcome s₃ :=
  (h₁₂.outcome_mono v hout).trans (h₁₃.outcome_mono v hout).symm

/-- Contravariant pullback of `SubmitLatchRel` along a state projection `f : T → S`. -/
theorem comap {S T M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} (f : T → S) {t₁ t₂ : T}
    (h : SubmitLatchRel honest submitted outcome (f t₁) (f t₂)) :
    SubmitLatchRel (fun t => honest (f t)) (fun t => submitted (f t))
      (fun t => outcome (f t)) t₁ t₂ :=
  ⟨h.honest_iff, h.submitted_mono, h.outcome_mono, h.honest_outcome⟩

/-- Pointwise `Function.update` preserves an indexed family of `SubmitLatchRel` invariants. -/
theorem update {ι S M : Type} [DecidableEq ι] {honest : S → Prop}
    {submitted : S → Option M} {outcome : S → Option (Option M)} (f : ι → S) (i : ι) {s' : S}
    (h : SubmitLatchRel honest submitted outcome (f i) s') :
    ∀ j, SubmitLatchRel honest submitted outcome (f j) (Function.update f i s' j) := by
  intro j
  by_cases hj : j = i
  · subst hj; simpa [Function.update_self] using h
  · simp [Function.update_of_ne hj, SubmitLatchRel.refl]

/-- Folding a list of `SubmitLatchRel`-preserving transitions preserves `SubmitLatchRel`. -/
theorem foldl {α S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} (step : α → S → S)
    (hstep : ∀ a s, SubmitLatchRel honest submitted outcome s (step a s))
    (as : List α) (s : S) :
    SubmitLatchRel honest submitted outcome s (as.foldl (fun acc a => step a acc) s) := by
  induction as generalizing s with
  | nil => exact SubmitLatchRel.refl _ _ _ _
  | cons a as ih => exact (hstep a s).trans (ih (step a s))

end SubmitLatchRel

/-! ### 2. UC activation lifting and concrete call-budget bounds -/

/-- Lifts single-activation `SubmitLatchRel` preservation of a protocol machine `P` through
`corruptRouter C P` and any multi-step `runFrom` execution. -/
theorem corruptRouter_submitLatchRel_of_mem_support_runFrom
    {n : ℕ} {In Out NetQ NetR M α : Type}
    (C : Finset (Fin n)) (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (honest : P.State → Prop) (submitted : P.State → Option M)
    (outcome : P.State → Option (Option M))
    (hsingle : ∀ q s r, r ∈ (Machine.closeEval ((P.handle q).run s)).support →
      SubmitLatchRel honest submitted outcome s r.2)
    (prog : ProbOracleComp
      (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) α)
    (s : P.State) {x : α × P.State}
    (hx : x ∈ (Machine.closeEval ((corruptRouter C P).runFrom prog s)).support) :
    SubmitLatchRel honest submitted outcome s x.2 :=
  corruptRouter_invariant_of_mem_support_runFrom C P (SubmitLatchRel honest submitted outcome)
    (SubmitLatchRel.refl _ _ _) (fun hab hbc => hab.trans hbc) hsingle prog s hx

/-- Lifts single-activation `SubmitLatchRel` preservation of `π κ C` through `execMachine π A κ C`
and any multi-step `runFrom` execution, for every adversary `A`. -/
theorem execMachine_submitLatchRel_of_mem_support_runFrom
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR M α : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (honest : (π κ C).State → Prop) (submitted : (π κ C).State → Option M)
    (outcome : (π κ C).State → Option (Option M))
    (hsingle : ∀ q s r, r ∈ (Machine.closeEval (((π κ C).handle q).run s)).support →
      SubmitLatchRel honest submitted outcome s r.2)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (st₀ : (execMachine π A κ C).State) {a : α} {st₁ : (execMachine π A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval ((execMachine π A κ C).runFrom prog st₀)).support) :
    SubmitLatchRel honest submitted outcome st₀.2 st₁.2 :=
  execMachine_invariant_of_mem_support_runFrom π A κ C (SubmitLatchRel honest submitted outcome)
    (SubmitLatchRel.refl _ _ _) (fun hab hbc => hab.trans hbc) hsingle prog st₀ hx

/-- If `st₀.2` is honest and unlatched (`outcome st₀.2 = none`) and every activation of `π κ C`
preserves `SubmitLatchRel`, then every reachable state `st₁.2` preserves `honest` and ensures any
latched outcome equals `some m` for `submitted st₁.2 = some m`. -/
theorem execMachine_submitLatchRel_honest_outcome
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR M α : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (honest : (π κ C).State → Prop) (submitted : (π κ C).State → Option M)
    (outcome : (π κ C).State → Option (Option M))
    (hsingle : ∀ q s r, r ∈ (Machine.closeEval (((π κ C).handle q).run s)).support →
      SubmitLatchRel honest submitted outcome s r.2)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (st₀ : (execMachine π A κ C).State)
    (hhon : honest st₀.2) (hnone : outcome st₀.2 = none)
    {a : α} {st₁ : (execMachine π A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval ((execMachine π A κ C).runFrom prog st₀)).support) :
    honest st₁.2 ∧ ∀ v, outcome st₁.2 = some v → ∃ m, submitted st₁.2 = some m ∧ v = some m := by
  have hrel := execMachine_submitLatchRel_of_mem_support_runFrom
    π A κ C honest submitted outcome hsingle prog st₀ hx
  exact ⟨hrel.honest_iff.mpr hhon, fun v hv => hrel.honest_outcome_of_none hhon hnone hv⟩

/-- Concrete total-call budget for `exec π A C Z κ z` under `ucWithinCalls κ qZ`, built on the
tight per-activation bound `max (qπ + qA) (qA * max 1 qπ)` from `isBounded_execMachine`. -/
theorem isQueryBounded_exec {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR}
    {κ qπ qA qZ : ℕ} {z : List Bool}
    (hπ : (π κ C).IsBounded qπ) (hA : (A κ C).IsBounded qA)
    (hZ : ucWithinCalls κ qZ ⟨C, Z, z⟩) :
    let t := max (qπ + qA) (qA * max 1 qπ)
    (exec π A C Z κ z).IsQueryBounded (t + qZ * (t + 1)) := by
  dsimp only [ucWithinCalls] at hZ
  exact Machine.isQueryBounded_closeProgram
    (Machine.isQueryBounded_link (isBounded_execMachine hπ hA) hZ)

/-- Specialization of `isQueryBounded_exec` for `0`-call ideal functionalities (`qπ = 0`): total
calls are bounded by `qA + qZ * (qA + 1)`. -/
theorem isQueryBounded_exec_of_zero {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR}
    {κ qA qZ : ℕ} {z : List Bool}
    (hπ : (π κ C).IsBounded 0) (hA : (A κ C).IsBounded qA)
    (hZ : ucWithinCalls κ qZ ⟨C, Z, z⟩) :
    (exec π A C Z κ z).IsQueryBounded (qA + qZ * (qA + 1)) :=
  (isQueryBounded_exec hπ hA hZ).mono (by simp)

/-! ### 3. Computable latch monitors, games, and `0`-error `Game.SuccWithin` -/

/-- Decidable monitor flagging `true` iff `honest s = true` and `outcome s = some v` does not
equal `some m` for the recorded `submitted s = some m`. -/
@[expose] def latchOutcomeViolation {S M : Type} [DecidableEq M]
    (honest : S → Bool) (submitted : S → Option M) (outcome : S → Option (Option M))
    (s : S) : Bool :=
  match outcome s with
  | none => false
  | some v =>
    honest s &&
      match submitted s, v with
      | some m, some m' => decide (m' ≠ m)
      | _, _ => true

/-- Characterization of `latchOutcomeViolation ... s = false`. -/
theorem latchOutcomeViolation_eq_false_iff {S M : Type} [DecidableEq M]
    (honest : S → Bool) (submitted : S → Option M) (outcome : S → Option (Option M)) (s : S) :
    latchOutcomeViolation honest submitted outcome s = false ↔
      (honest s = true → ∀ v, outcome s = some v → ∃ m, submitted s = some m ∧ v = some m) := by
  dsimp only [latchOutcomeViolation]
  cases ho : outcome s <;> cases hh : honest s <;> cases hs : submitted s
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · case some.true.some v m =>
    simp only [ne_eq, decide_not, Bool.true_and, Option.some.injEq, exists_eq_left',
      forall_eq', forall_const]
    cases v with
    | none => simp
    | some m' =>
      by_cases hm : m' = m
      · subst hm; simp
      · simp [hm]

/-- Decidable step monitor checking `honest` invariance, write-once `submitted` and `outcome`,
and honest outcome safety when transitioning from an unlatched `s₁` (`outcome s₁ = none`) to `s₂`.
-/
@[expose] def latchStepViolation {S M : Type} [DecidableEq M]
    (honest : S → Bool) (submitted : S → Option M) (outcome : S → Option (Option M))
    (s₁ s₂ : S) : Bool :=
  (honest s₂ != honest s₁) ||
    (match submitted s₁ with
    | some m => decide (submitted s₂ ≠ some m)
    | none => false) ||
    (match outcome s₁ with
    | some v => decide (outcome s₂ ≠ some v)
    | none => false) ||
    (match outcome s₁ with
    | none => latchOutcomeViolation honest submitted outcome s₂
    | some _ => false)

/-- Any transition satisfying `SubmitLatchRel` passes `latchStepViolation`. -/
theorem latchStepViolation_eq_false_of_rel {S M : Type} [DecidableEq M]
    {honest : S → Bool} {submitted : S → Option M} {outcome : S → Option (Option M)}
    {s₁ s₂ : S} (hrel : SubmitLatchRel (fun s => honest s = true) submitted outcome s₁ s₂) :
    latchStepViolation honest submitted outcome s₁ s₂ = false := by
  have hhon : honest s₂ = honest s₁ := Bool.eq_iff_iff.mpr hrel.honest_iff
  have hsub : (match submitted s₁ with
      | some m => decide (submitted s₂ ≠ some m)
      | none => false) = false := by
    cases hs : submitted s₁ with
    | none => rfl
    | some m =>
      have := hrel.submitted_mono m hs
      simp [this]
  have hout : (match outcome s₁ with
      | some v => decide (outcome s₂ ≠ some v)
      | none => false) = false := by
    cases ho : outcome s₁ with
    | none => rfl
    | some v =>
      have := hrel.outcome_mono v ho
      simp [this]
  have hpost : (match outcome s₁ with
      | none => latchOutcomeViolation honest submitted outcome s₂
      | some _ => false) = false := by
    cases ho : outcome s₁ with
    | some _ => rfl
    | none =>
      exact (latchOutcomeViolation_eq_false_iff honest submitted outcome s₂).mpr
        (fun hh₂ v hv => hrel.honest_outcome_of_none (hhon ▸ hh₂) ho hv)
  dsimp only [latchStepViolation]
  rw [hhon, hsub, hout, hpost]
  simp

/-- Concrete UC `Game` executing `F` with adversary `A` and test `test`, returning
`latchOutcomeViolation honest submitted outcome` on the final state. -/
@[expose] noncomputable def submitLatchOutcomeGame
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (Machine.closeProgram
    (ProbOracleComp.sample (execMachine F.toProtocol A κ test.corrupted).init >>= fun st₀ =>
      (fun (_, (_, st₁)) => latchOutcomeViolation honest submitted outcome st₁) <$>
        (execMachine F.toProtocol A κ test.corrupted).runFrom (test.env κ test.aux) st₀)).eval

/-- Concrete UC `Game` executing `F` with adversary `A` and test `test`, returning
`latchStepViolation honest submitted outcome` between initial and final state. -/
@[expose] noncomputable def submitLatchStepGame
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (Machine.closeProgram
    (ProbOracleComp.sample (execMachine F.toProtocol A κ test.corrupted).init >>= fun st₀ =>
      (fun (_, (_, st₁)) => latchStepViolation honest submitted outcome st₀.2 st₁) <$>
        (execMachine F.toProtocol A κ test.corrupted).runFrom (test.env κ test.aux) st₀)).eval

private theorem submitLatchGame_eq_pure_false_of_forall
    {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ)
    (obs : F.State → F.State → Bool)
    (hobs : ∀ st₀ ∈ (execMachine F.toProtocol A κ test.corrupted).init.eval.support,
      ∀ (a : Bool) (st₁ : (execMachine F.toProtocol A κ test.corrupted).State),
        (a, st₁) ∈ (Machine.closeEval
          ((execMachine F.toProtocol A κ test.corrupted).runFrom
            (test.env κ test.aux) st₀)).support →
        obs st₀.2 st₁.2 = false) :
    (Machine.closeProgram
      (ProbOracleComp.sample (execMachine F.toProtocol A κ test.corrupted).init >>= fun st₀ =>
        (fun (_, (_, st₁)) => obs st₀.2 st₁) <$>
          (execMachine F.toProtocol A κ test.corrupted).runFrom
            (test.env κ test.aux) st₀)).eval = PMF.pure false := by
  change Machine.closeEval _ = PMF.pure false
  rw [Machine.closeEval_bind, Machine.closeEval_sample]
  refine PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ => ?_
  rw [Machine.closeEval_map]
  refine PMF.map_eq_pure_iff.2 ?_
  rintro ⟨a, sA, st₁⟩ hrun
  exact hobs st₀ hst₀ a (sA, st₁) hrun

/-- Exact `PMF.pure false` evaluation for `submitLatchOutcomeGame` whenever initial states start
unlatched (`outcome s₀ = none`) and every activation of `F` preserves `SubmitLatchRel` at
`(κ, test.corrupted)`. -/
theorem submitLatchOutcomeGame_eq_pure_false
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ)
    (hInit : ∀ s₀, s₀ ∈ (F.init κ test.corrupted).eval.support → outcome s₀ = none)
    (hStep : ∀ q s r,
      r ∈ (Machine.closeEval (((F.toProtocol κ test.corrupted).handle q).run s)).support →
      SubmitLatchRel (fun st => honest st = true) submitted outcome s r.2) :
    submitLatchOutcomeGame F honest submitted outcome A test κ = PMF.pure false := by
  refine submitLatchGame_eq_pure_false_of_forall F A test κ
    (fun _ s₁ => latchOutcomeViolation honest submitted outcome s₁) ?_
  intro st₀ hst₀ a st₁ hrun
  have hst₀' := (mem_support_execMachine_init hst₀).2
  change st₀.2 ∈ (F.init κ test.corrupted).eval.support at hst₀'
  have hrel := execMachine_submitLatchRel_of_mem_support_runFrom F.toProtocol A κ test.corrupted
    (fun st => honest st = true) submitted outcome hStep
    (test.env κ test.aux) st₀ hrun
  exact (latchOutcomeViolation_eq_false_iff honest submitted outcome st₁.2).mpr
    (fun hh₁ v hv => hrel.honest_outcome_of_none (hrel.honest_iff.mp hh₁)
      (hInit st₀.2 hst₀') hv)

/-- Unconditional `0`-error concrete `Game.SuccWithin` outcome safety for any
`SubmitLatchRel`-preserving ideal functionality `F`. -/
theorem submitLatchOutcome_succWithin
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} {Resource : Type*} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (hInit : ∀ κ C s₀, s₀ ∈ (F.init κ C).eval.support → outcome s₀ = none)
    (hStep : ∀ κ C q s r,
      r ∈ (Machine.closeEval (((F.toProtocol κ C).handle q).run s)).support →
      SubmitLatchRel (fun st => honest st = true) submitted outcome s r.2)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop) :
    Game.SuccWithin (submitLatchOutcomeGame F honest submitted outcome A) Within
      (fun _ _ => 0) :=
  fun κ _ test _ => (Game.succProbability_eq_zero_iff.mpr
    (submitLatchOutcomeGame_eq_pure_false F honest submitted outcome A test κ
      (hInit κ test.corrupted) (hStep κ test.corrupted))).le

/-- Exact `PMF.pure false` evaluation for `submitLatchStepGame` whenever every activation of `F`
preserves `SubmitLatchRel` at `(κ, test.corrupted)`. -/
theorem submitLatchStepGame_eq_pure_false
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ)
    (hStep : ∀ q s r,
      r ∈ (Machine.closeEval (((F.toProtocol κ test.corrupted).handle q).run s)).support →
      SubmitLatchRel (fun st => honest st = true) submitted outcome s r.2) :
    submitLatchStepGame F honest submitted outcome A test κ = PMF.pure false :=
  submitLatchGame_eq_pure_false_of_forall F A test κ
    (latchStepViolation honest submitted outcome) fun st₀ _ _ _ hrun =>
      latchStepViolation_eq_false_of_rel (execMachine_submitLatchRel_of_mem_support_runFrom
        F.toProtocol A κ test.corrupted (fun st => honest st = true) submitted outcome
        hStep (test.env κ test.aux) st₀ hrun)

/-- Unconditional `0`-error concrete `Game.SuccWithin` transition safety for any
`SubmitLatchRel`-preserving ideal functionality `F`. -/
theorem submitLatchStep_succWithin
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} {Resource : Type*} [DecidableEq M]
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (hStep : ∀ κ C q s r,
      r ∈ (Machine.closeEval (((F.toProtocol κ C).handle q).run s)).support →
      SubmitLatchRel (fun st => honest st = true) submitted outcome s r.2)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop) :
    Game.SuccWithin (submitLatchStepGame F honest submitted outcome A) Within (fun _ _ => 0) :=
  fun κ _ test _ => (Game.succProbability_eq_zero_iff.mpr
    (submitLatchStepGame_eq_pure_false F honest submitted outcome A test κ
      (hStep κ test.corrupted))).le

/-! ### 4. Instantiation on `fbc` (`BroadcastStepRel`) -/

private theorem bool_not_eq_true_iff (b : Bool) : (!b = true) ↔ (b = false) := by
  cases b <;> simp

private theorem fbc_handle_submitLatchRel {n : ℕ} {M : Type} (sender : Fin n) (κ : ℕ)
    (C : Finset (Fin n)) (q : (Fin n × BroadcastInput M) ⊕ BroadcastBackQ n M)
    (s : BroadcastState n M)
    {r : protocolSpec n (BroadcastInput M) (BroadcastOutput M)
        (BroadcastBackQ n M) (BroadcastBackR n M) q × BroadcastState n M}
    (hr : r ∈ (Machine.closeEval ((((fbc n sender M).toProtocol κ C).handle q).run s)).support) :
    SubmitLatchRel (fun st => !st.senderCorrupt = true)
      BroadcastState.submitted BroadcastState.outcome s r.2 := by
  have hrel : BroadcastStepRel s r.2 := by
    rcases q with ⟨i, x⟩ | bq
    · change r ∈ (Machine.closeEval
        (ProbOracleComp.sample (pure (s.onInput sender i x)))).support at hr
      rw [ProbOracleComp.sample_pure, Machine.mem_support_closeEval_pure] at hr
      subst hr
      exact broadcastStepRel_onInput sender i x s
    · change r ∈ (Machine.closeEval
        (ProbOracleComp.sample (pure (s.onBackdoor bq)))).support at hr
      rw [ProbOracleComp.sample_pure, Machine.mem_support_closeEval_pure] at hr
      subst hr
      exact broadcastStepRel_onBackdoor bq s
  exact ⟨(bool_not_eq_true_iff r.2.senderCorrupt).trans
      (hrel.honest_iff.trans (bool_not_eq_true_iff s.senderCorrupt).symm),
    hrel.submitted_mono, hrel.outcome_mono,
    fun h => hrel.honest_outcome ((bool_not_eq_true_iff s.senderCorrupt).mp h)⟩

/-- Multi-step execution of `fbc n sender M` with any adversary `A`, corruption set `C`, and
program `prog` preserves `BroadcastStepRel` on every reachable state. -/
theorem execMachine_fbc_submitLatchRel {n : ℕ} {M AdvQ AdvR α : Type} (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) α)
    (st₀ : (execMachine (fbc n sender M).toProtocol A κ C).State)
    {a : α} {st₁ : (execMachine (fbc n sender M).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fbc n sender M).toProtocol A κ C).runFrom prog st₀)).support) :
    BroadcastStepRel st₀.2 st₁.2 := by
  have hrel := execMachine_submitLatchRel_of_mem_support_runFrom (fbc n sender M).toProtocol A κ C
    (fun st => !st.senderCorrupt = true) BroadcastState.submitted BroadcastState.outcome
    (fbc_handle_submitLatchRel sender κ C) prog st₀ hx
  exact ⟨(bool_not_eq_true_iff st₁.2.senderCorrupt).symm.trans
      (hrel.honest_iff.trans (bool_not_eq_true_iff st₀.2.senderCorrupt)),
    hrel.submitted_mono, hrel.outcome_mono,
    fun h => hrel.honest_outcome ((bool_not_eq_true_iff st₀.2.senderCorrupt).mpr h)⟩

/-- Concrete call-budget bound for `execMachine (fbc n sender M).toProtocol A κ C`: every
activation of `fbc` makes `0` calls (`fbc_polyBounded`), so `execMachine` inherits the exact
per-activation call budget `qA` of `A κ C`. -/
theorem fbc_execMachine_isBounded {n : ℕ} {M AdvQ AdvR : Type} (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) {qA : ℕ} (hA : (A κ C).IsBounded qA) :
    (execMachine (fbc n sender M).toProtocol A κ C).IsBounded qA := by
  have hfbc : ((fbc n sender M).toProtocol κ C).IsBounded 0 := by
    simpa only [Polynomial.eval_zero] using fbc_polyBounded n sender M κ C
  simpa using isBounded_execMachine hfbc hA

/-- `fbc` never triggers `latchOutcomeViolation` (`PMF.pure false`) for any adversary `A` and
test `test`. -/
theorem fbc_submitLatchOutcomeGame_eq_pure_false {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) :
    submitLatchOutcomeGame (fbc n sender M) (fun st => !st.senderCorrupt)
      BroadcastState.submitted BroadcastState.outcome A test κ = PMF.pure false :=
  submitLatchOutcomeGame_eq_pure_false (fbc n sender M) (fun st => !st.senderCorrupt)
    BroadcastState.submitted BroadcastState.outcome A test κ
    (fun s₀ hs₀ => by
      simp only [fbc, ProbComp.eval_pure, PMF.support_pure] at hs₀
      subst hs₀
      rfl)
    (fun q s _ hr => fbc_handle_submitLatchRel sender κ test.corrupted q s hr)

/-- Unconditional `0`-error concrete `Game.SuccWithin` latch outcome safety for `fbc` over
arbitrary adversary `A`, `{Resource}`, and `Within`. -/
theorem fbc_submitLatchOutcome_succWithin {n : ℕ} {M AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq M] (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (submitLatchOutcomeGame (fbc n sender M) (fun st => !st.senderCorrupt)
        BroadcastState.submitted BroadcastState.outcome A)
      Within (fun _ _ => 0) :=
  fun _ _ _ _ => (Game.succProbability_eq_zero_iff.mpr
    (fbc_submitLatchOutcomeGame_eq_pure_false sender A _ _)).le

/-- `fbc` never triggers `latchStepViolation` (`PMF.pure false`) for any adversary `A` and
test `test` (including when `sender ∈ test.corrupted`). -/
theorem fbc_submitLatchStepGame_eq_pure_false {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) :
    submitLatchStepGame (fbc n sender M) (fun st => !st.senderCorrupt)
      BroadcastState.submitted BroadcastState.outcome A test κ = PMF.pure false :=
  submitLatchStepGame_eq_pure_false (fbc n sender M) (fun st => !st.senderCorrupt)
    BroadcastState.submitted BroadcastState.outcome A test κ
    (fun q s _ hr => fbc_handle_submitLatchRel sender κ test.corrupted q s hr)

/-- Unconditional `0`-error concrete `Game.SuccWithin` latch transition safety for `fbc` over
arbitrary adversary `A`, `{Resource}`, `Within`, and static corruption set `C`. -/
theorem fbc_submitLatchStep_succWithin {n : ℕ} {M AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq M] (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (submitLatchStepGame (fbc n sender M) (fun st => !st.senderCorrupt)
        BroadcastState.submitted BroadcastState.outcome A)
      Within (fun _ _ => 0) :=
  fun _ _ _ _ => (Game.succProbability_eq_zero_iff.mpr
    (fbc_submitLatchStepGame_eq_pure_false sender A _ _)).le

/-! ### 5. Finite-control PTM runtime bounds for `SubmitLatchRel` and `fbc` -/

open Turing.MultiTapeTM

/-- Equivalence between `BroadcastInput Bool` and `Option Bool` (`poll` ↦ `none`,
`broadcast m` ↦ `some m`). -/
port_equiv BroadcastInput.equivOption : BroadcastInput Bool ≃ Option Bool where
  | .poll <=> none
  | .broadcast m <=> some m

/-- Equivalence between `BroadcastOutput Bool` and `Option Bool` (`delivered m` ↦ `m`). -/
port_equiv BroadcastOutput.equivOption : BroadcastOutput Bool ≃ Option Bool where
  | .delivered m <=> m

/-- Total polynomial-time `WordPort` for Boolean `fbc` per-party inputs and outputs. -/
@[expose] def broadcastBoolInputPort : WordPort (BroadcastInput Bool) (BroadcastOutput Bool) :=
  .ofDecoder ((Decoder.option .bool).mapEquiv BroadcastInput.equivOption)
    ((Decoder.option .bool).mapEquiv BroadcastOutput.equivOption)

/-- Total polynomial-time `WordPort` for `n`-party Boolean `fbc` party queries and replies. -/
@[expose] def broadcastBoolPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × BroadcastInput Bool) (Option (BroadcastOutput Bool)) :=
  WordPort.party broadcastBoolInputPort

/-- Every `broadcastBoolPartyPort` reply encodes in at most `3` bits. -/
theorem broadcastBoolPartyPort_reply_length_le (n : ℕ) [NeZero n]
    (r : Option (BroadcastOutput Bool)) :
    ((broadcastBoolPartyPort n).reply r).length ≤ 3 := by
  dsimp only [broadcastBoolPartyPort, WordPort.party, broadcastBoolInputPort, WordPort.ofDecoder]
  rcases r with _ | ⟨_ | b⟩
  · decide
  · decide
  · cases b <;> decide

namespace Computational

/-- Whenever `control : WordPort AdvQ AdvR` replies fit within `rcCtl` bits,
`execMachine (fbc n sender Bool).toProtocol A κ C` satisfies `ExecReplyBoundedOn` with reply bound
`max 3 rcCtl`. -/
theorem execReplyBoundedOn_fbc_bool {n : ℕ} [NeZero n] {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR} {rcCtl : ℕ}
    (hCtl : ∀ r : AdvR, (control.reply r).length ≤ rcCtl)
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput Bool) (BroadcastOutput Bool)
      (BroadcastBackQ n Bool) (BroadcastBackR n Bool) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) :
    ExecReplyBoundedOn (broadcastBoolPartyPort n) control
      (fbc n sender Bool).toProtocol A κ C (max 3 rcCtl) := by
  refine execReplyBoundedOn_of_forall (fbc n sender Bool).toProtocol A κ C fun q r => ?_
  rcases q with ⟨i, x⟩ | aq
  · change ((broadcastBoolPartyPort n).reply r).length ≤ max 3 rcCtl
    exact (broadcastBoolPartyPort_reply_length_le n r).trans (le_max_left 3 rcCtl)
  · change (control.reply r).length ≤ max 3 rcCtl
    exact (hCtl r).trans (le_max_right 3 rcCtl)

/-- Uniform finite-control runtime bridge for any `IdealFunctionality F` preserving
`SubmitLatchRel`: from `WithinEnvControlTime party control κ replyCap auxLen b Z` with
`rc ≤ replyCap` and `ExecReplyBoundedOn`, extract a `(2 * b.steps)`-call-bounded environment
`Z'` (`ucWithinCalls κ (2 * b.steps)`) with exact `exec` equality whose `submitLatchOutcomeGame`
still evaluates to `PMF.pure false`. -/
theorem submitLatch_withinEnvControlTime_eq
    {n : ℕ} {In Out BackQ BackR M AdvQ AdvR : Type} [DecidableEq M]
    {party : WordPort (Fin n × In) (Option Out)} {control : WordPort AdvQ AdvR}
    {κ replyCap auxLen rc : ℕ} {b : StageControlBudget}
    {Z : Environment n In Out AdvQ AdvR}
    (F : IdealFunctionality n In Out BackQ BackR)
    (honest : F.State → Bool) (submitted : F.State → Option M)
    (outcome : F.State → Option (Option M))
    (hInit : ∀ C' s₀, s₀ ∈ (F.init κ C').eval.support → outcome s₀ = none)
    (hStep : ∀ C' q s r,
      r ∈ (Machine.closeEval (((F.toProtocol κ C').handle q).run s)).support →
      SubmitLatchRel (fun st => honest st = true) submitted outcome s r.2)
    (hZ : WithinEnvControlTime party control κ replyCap auxLen b Z) (hrc : rc ≤ replyCap) :
    ∃ Z' : Environment n In Out AdvQ AdvR,
      (∀ C' z', ucWithinCalls κ (2 * b.steps) ⟨C', Z', z'⟩) ∧
      (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.steps) ∧
      ∀ (C : Finset (Fin n)) (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
        (z : List Bool),
        z.length ≤ auxLen →
        ExecReplyBoundedOn party control F.toProtocol A κ C rc →
        (exec F.toProtocol A C Z κ z).eval = (exec F.toProtocol A C Z' κ z).eval ∧
          submitLatchOutcomeGame F honest submitted outcome A ⟨C, Z', z⟩ κ = PMF.pure false := by
  obtain ⟨Z', hCalls, hExt, hEq⟩ := exists_ucWithinCalls_equiv_of_withinEnvControlTime hZ hrc
  refine ⟨Z', hCalls, hExt, fun C A z hz hbd => ⟨hEq C F.toProtocol A z hz hbd, ?_⟩⟩
  exact submitLatchOutcomeGame_eq_pure_false F honest submitted outcome A ⟨C, Z', z⟩ κ
    (hInit C) (hStep C)

/-- Concrete `WithinRuntime` latch security and `exec` equivalence for `fbc n sender Bool`
against finite-control multi-tape PTM environments halting in `b.env.steps` steps. -/
theorem fbc_submitLatch_withinRuntime
    {n : ℕ} [NeZero n] {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR} {rcCtl : ℕ}
    (hCtl : ∀ r : AdvR, (control.reply r).length ≤ rcCtl)
    {κ : ℕ} {b : RuntimeBudget}
    {Z : Environment n (BroadcastInput Bool) (BroadcastOutput Bool) AdvQ AdvR}
    {draw : Sampler}
    (hRun : WithinRuntime (broadcastBoolPartyPort n) control κ b Z draw)
    (hrc : max 3 rcCtl ≤ b.replyCap) (sender : Fin n) :
    ∃ Z' : Environment n (BroadcastInput Bool) (BroadcastOutput Bool) AdvQ AdvR,
      (∀ C' z', ucWithinCalls κ (2 * b.env.steps) ⟨C', Z', z'⟩) ∧
      ∀ (C : Finset (Fin n))
        (A : ExecAdversary n (BroadcastInput Bool) (BroadcastOutput Bool)
          (BroadcastBackQ n Bool) (BroadcastBackR n Bool) AdvQ AdvR)
        (z : List Bool),
        z ∈ (draw κ).eval.support →
        (exec (fbc n sender Bool).toProtocol A C Z κ z).eval =
          (exec (fbc n sender Bool).toProtocol A C Z' κ z).eval ∧
          submitLatchOutcomeGame (fbc n sender Bool) (fun st => !st.senderCorrupt)
            BroadcastState.submitted BroadcastState.outcome A ⟨C, Z', z⟩ κ = PMF.pure false ∧
          submitLatchOutcomeGame (fbc n sender Bool) (fun st => !st.senderCorrupt)
            BroadcastState.submitted BroadcastState.outcome A ⟨C, Z, z⟩ κ = PMF.pure false := by
  obtain ⟨Z', hCalls, _, hEq⟩ := exists_ucWithinCalls_equiv_of_withinEnvControlTime hRun.1 hrc
  refine ⟨Z', hCalls, fun C A z hz => ?_⟩
  have hzLen : z.length ≤ b.auxLen := hRun.2.2 z hz
  refine ⟨hEq C (fbc n sender Bool).toProtocol A z hzLen
      (execReplyBoundedOn_fbc_bool hCtl sender A κ C),
    fbc_submitLatchOutcomeGame_eq_pure_false sender A ⟨C, Z', z⟩ κ,
    fbc_submitLatchOutcomeGame_eq_pure_false sender A ⟨C, Z, z⟩ κ⟩

end Computational

/-! ### 6. Concrete sharpness and separation witnesses -/

private theorem submitLatchGame_dummyAdversary
    {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (obs : F.State → F.State → Bool) (s₀ : F.State)
    (C : Finset (Fin n)) (κ : ℕ)
    (hFinit : (F.init κ C).eval = PMF.pure s₀)
    (env : Environment n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
    (aux : List Bool) :
    (Machine.closeProgram
      (ProbOracleComp.sample (execMachine F.toProtocol (dummyAdversary n _ _) κ C).init >>=
        fun st₀ =>
          (fun (_, (_, st₁)) => obs st₀.2 st₁) <$>
            (execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom
              (env κ aux) st₀)).eval =
      (Machine.closeEval
        ((corruptRouter C (F.toProtocol κ C)).runFrom (env κ aux) s₀)).map
        (fun res => obs s₀ res.2) := by
  have hcomp (M : Machine (protocolSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
      (execSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)))
      (hM : M = Machine.id _) :
      (Machine.closeProgram
        (ProbOracleComp.sample (M.comp (corruptRouter C (F.toProtocol κ C))).init >>=
          fun st₀ =>
            (fun (_, (_, st₁)) => obs st₀.2 st₁) <$>
              (M.comp (corruptRouter C (F.toProtocol κ C))).runFrom (env κ aux) st₀)).eval =
        (Machine.closeEval
          ((corruptRouter C (F.toProtocol κ C)).runFrom (env κ aux) s₀)).map
          (fun res => obs s₀ res.2) := by
    subst hM
    change Machine.closeEval _ = _
    rw [Machine.closeEval_bind, Machine.closeEval_sample]
    have hinit : ((Machine.id _).comp (corruptRouter C (F.toProtocol κ C))).init.eval =
        PMF.pure ((PUnit.unit, s₀) :
          ((Machine.id _).comp (corruptRouter C (F.toProtocol κ C))).State) := by
      simp only [Machine.comp, Machine.id, corruptRouter, IdealFunctionality.toProtocol,
        ProbComp.eval_bind, ProbComp.eval_pure, hFinit, PMF.pure_bind]
    rw [hinit]
    erw [PMF.pure_bind, Machine.runFrom_comp, Machine.runFrom_id, Machine.runFrom_map,
      Functor.map_map, Functor.map_map, Machine.closeEval_map]
    rfl
  exact hcomp _ (Machine.liftRight_id _)

private theorem not_succWithin_of_pure_true
    {n : ℕ} {In Out AdvQ AdvR : Type} {G : UCTest n In Out AdvQ AdvR → ℕ → Game}
    {κ q : ℕ} {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ q < 1)
    (test : UCTest n In Out AdvQ AdvR) (hcall : ucWithinCalls κ q test)
    (hgame : G test κ = PMF.pure true) :
    ¬ Game.SuccWithin G ucWithinCalls ε :=
  Game.SuccWithin.not_of_lt κ q test hcall (by rw [hgame]; simpa [Game.succProbability] using hε)

/-- Concrete transition witness proving `honest` cannot be dropped from `SubmitLatchRel`:
against `BroadcastState` with `senderCorrupt = true` and `submitted = some true`,
`.corruptBroadcast (some false)` preserves `BroadcastStepRel`, yet violates
`SubmitLatchRel (fun _ => true)` and triggers `latchOutcomeViolation (fun _ => true) = true`. -/
theorem fbc_corruptLatch_step_not_honestSubmitLatchRel :
    let s₁ : BroadcastState 1 Bool := { senderCorrupt := true, submitted := some true }
    let s₂ := (s₁.onBackdoor (.corruptBroadcast (some false))).2
    BroadcastStepRel s₁ s₂ ∧
      ¬ SubmitLatchRel (fun _ => true) BroadcastState.submitted BroadcastState.outcome s₁ s₂ ∧
      latchOutcomeViolation (fun _ => true) BroadcastState.submitted BroadcastState.outcome s₂ =
        true := by
  intro s₁ s₂
  refine ⟨broadcastStepRel_onBackdoor (.corruptBroadcast (some false)) s₁, fun hrel => ?_, ?_⟩
  · have := hrel.honest_outcome rfl (fun _ hv => by simp [s₁] at hv) (some false) (by
      simp [s₂, BroadcastState.onBackdoor, s₁])
    simp [s₂, BroadcastState.onBackdoor, s₁] at this
  · decide

/-- `1`-query UC attack environment against `fbc 1 0 Bool` at `C = {0}` latching `some (some false)`
when no honest submission exists. -/
@[expose] def corruptSubmitAttackEnv :
    Environment 1 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 1 (BroadcastInput Bool) (BroadcastBackQ 1 Bool))
      (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR 1 Bool)) :=
  fun _ _ => do
    let _ ← queryAdv (Sum.inr (.corruptBroadcast (some false)))
    return false

/-- `corruptSubmitAttackEnv` makes at most `1` call (`ucWithinCalls κ 1`). -/
theorem corruptSubmitAttackEnv_ucWithinCalls (κ : ℕ) (C : Finset (Fin 1)) (aux : List Bool) :
    ucWithinCalls κ 1 ⟨C, corruptSubmitAttackEnv, aux⟩ :=
  (OracleComp.IsCostBounded.query _).bind (fun _ => OracleComp.IsCostBounded.pure _ 0)

/-- Against `fbc 1 0 Bool` at `C = {0}` with weakened predicate `fun _ => true`,
`corruptSubmitAttackEnv` wins `submitLatchOutcomeGame` with probability `1`, refuting any
`Game.SuccWithin` bound `< 1` at `1` call under `ucWithinCalls`. -/
theorem not_corruptSubmit_outcome_succWithin_lt (κ : ℕ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 1 < 1) :
    ¬ Game.SuccWithin
        (submitLatchOutcomeGame (fbc 1 0 Bool) (fun _ => true)
          BroadcastState.submitted BroadcastState.outcome (dummyAdversary 1 _ _))
        ucWithinCalls ε := by
  refine not_succWithin_of_pure_true hε ⟨{0}, corruptSubmitAttackEnv, []⟩
    (corruptSubmitAttackEnv_ucWithinCalls κ {0} []) ?_
  refine (submitLatchGame_dummyAdversary (fbc 1 0 Bool)
    (fun _ s₁ => latchOutcomeViolation (fun _ => true)
      BroadcastState.submitted BroadcastState.outcome s₁)
    { senderCorrupt := true } {0} κ (by simp [fbc]) corruptSubmitAttackEnv []).trans ?_
  uc_norm [corruptSubmitAttackEnv, queryAdv, corruptRouter, routeNet,
    IdealFunctionality.toProtocol, fbc, BroadcastState.onBackdoor, StateT.run,
    latchOutcomeViolation, Finset.mem_singleton, Option.isNone_none]

/-- Pre-emptive faulty broadcast functionality whose `.finalize` backdoor can latch
`outcome := some none` even when `submitted = none` and `sender ∉ C`. -/
@[expose] def preemptLatchF (n : ℕ) (sender : Fin n) (M : Type) :
    IdealFunctionality n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) :=
  { fbc n sender M with
    onBackdoor := fun q s =>
      match q with
      | .finalize =>
        if s.outcome.isNone then pure (.ack, { s with outcome := some none }) else pure (.ack, s)
      | _ => pure (s.onBackdoor q) }

/-- A single `.finalize` step on `preemptLatchF` from the honest initial state violates
`SubmitLatchRel`. -/
theorem preemptStep_not_submitLatchRel :
    let s₀ : BroadcastState 1 Bool := { senderCorrupt := false }
    let s₁ : BroadcastState 1 Bool := { senderCorrupt := false, outcome := some none }
    ¬ SubmitLatchRel (fun st => !st.senderCorrupt = true)
      BroadcastState.submitted BroadcastState.outcome s₀ s₁ := by
  intro s₀ s₁ hrel
  have := hrel.honest_outcome rfl (fun _ hv => by simp [s₀] at hv) none rfl
  simp [s₁] at this

/-- `1`-query honest-sender attack environment pre-empting `preemptLatchF` via `.finalize`. -/
@[expose] def preemptLatchAttackEnv :
    Environment 1 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 1 (BroadcastInput Bool) (BroadcastBackQ 1 Bool))
      (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR 1 Bool)) :=
  fun _ _ => do
    let _ ← queryAdv (Sum.inr .finalize)
    return false

/-- `preemptLatchAttackEnv` makes at most `1` call (`ucWithinCalls κ 1`). -/
theorem preemptLatchAttackEnv_ucWithinCalls (κ : ℕ) (C : Finset (Fin 1)) (aux : List Bool) :
    ucWithinCalls κ 1 ⟨C, preemptLatchAttackEnv, aux⟩ :=
  (OracleComp.IsCostBounded.query _).bind (fun _ => OracleComp.IsCostBounded.pure _ 0)

/-- Against `preemptLatchF 1 0 Bool` at `C = ∅`, `preemptLatchAttackEnv` wins
`submitLatchOutcomeGame` with probability `1`, refuting any `Game.SuccWithin` bound `< 1` at `1`
call under `ucWithinCalls`. -/
theorem not_preemptLatch_outcome_succWithin_lt (κ : ℕ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 1 < 1) :
    ¬ Game.SuccWithin
        (submitLatchOutcomeGame (preemptLatchF 1 0 Bool) (fun st => !st.senderCorrupt)
          BroadcastState.submitted BroadcastState.outcome (dummyAdversary 1 _ _))
        ucWithinCalls ε := by
  refine not_succWithin_of_pure_true hε ⟨∅, preemptLatchAttackEnv, []⟩
    (preemptLatchAttackEnv_ucWithinCalls κ ∅ []) ?_
  refine (submitLatchGame_dummyAdversary (preemptLatchF 1 0 Bool)
    (fun _ s₁ => latchOutcomeViolation (fun st => !st.senderCorrupt)
      BroadcastState.submitted BroadcastState.outcome s₁)
    { senderCorrupt := false } ∅ κ (by simp [preemptLatchF, fbc])
    preemptLatchAttackEnv []).trans ?_
  uc_norm [preemptLatchAttackEnv, queryAdv, corruptRouter, routeNet,
    IdealFunctionality.toProtocol, preemptLatchF, fbc, StateT.run,
    latchOutcomeViolation, Option.isNone_none, ↓reduceIte, ProbComp.eval_pure]

/-- Overwriting faulty broadcast functionality that drops both the write-once
`submitted.isNone` guard and the `outcome.isNone` guard on honest `.broadcast`. -/
@[expose] def overwriteSubmitF (n : ℕ) (sender : Fin n) (M : Type) :
    IdealFunctionality n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) :=
  { fbc n sender M with
    onInput := fun i x s =>
      match x with
      | .broadcast m =>
        if i = sender then pure (none, { s with submitted := some m })
        else pure (none, s)
      | .poll => pure (s.onInput sender i .poll) }

/-- Overwriting `submitted := some false` after `submitted = some true` violates
`SubmitLatchRel.submitted_mono`. -/
theorem overwriteStep_not_submitLatchRel :
    let s₁ : BroadcastState 1 Bool := { senderCorrupt := false, submitted := some true }
    let s₂ : BroadcastState 1 Bool := { senderCorrupt := false, submitted := some false }
    ¬ SubmitLatchRel (fun st => !st.senderCorrupt = true)
      BroadcastState.submitted BroadcastState.outcome s₁ s₂ := by
  intro s₁ s₂ hrel
  have := hrel.submitted_mono true rfl
  simp [s₂] at this

/-- `3`-query honest-sender environment submitting `true`, finalizing, then overwriting
`submitted` with `false`. -/
@[expose] def overwriteLatchAttackEnv :
    Environment 1 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 1 (BroadcastInput Bool) (BroadcastBackQ 1 Bool))
      (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR 1 Bool)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.broadcast true)
    let _ ← queryAdv (Sum.inr .finalize)
    let _ ← queryParty 0 (.broadcast false)
    return false

/-- `overwriteLatchAttackEnv` makes at most `3` calls (`ucWithinCalls κ 3`). -/
theorem overwriteLatchAttackEnv_ucWithinCalls (κ : ℕ) (C : Finset (Fin 1)) (aux : List Bool) :
    ucWithinCalls κ 3 ⟨C, overwriteLatchAttackEnv, aux⟩ :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0

/-- Against `overwriteSubmitF 1 0 Bool` at `C = ∅`, `overwriteLatchAttackEnv` wins
`submitLatchStepGame` with probability `1`, refuting any `Game.SuccWithin` bound `< 1` at `3`
calls under `ucWithinCalls`. -/
theorem not_overwriteSubmit_step_succWithin_lt (κ : ℕ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 3 < 1) :
    ¬ Game.SuccWithin
        (submitLatchStepGame (overwriteSubmitF 1 0 Bool) (fun st => !st.senderCorrupt)
          BroadcastState.submitted BroadcastState.outcome (dummyAdversary 1 _ _))
        ucWithinCalls ε := by
  refine not_succWithin_of_pure_true hε ⟨∅, overwriteLatchAttackEnv, []⟩
    (overwriteLatchAttackEnv_ucWithinCalls κ ∅ []) ?_
  refine (submitLatchGame_dummyAdversary (overwriteSubmitF 1 0 Bool)
    (latchStepViolation (fun st => !st.senderCorrupt)
      BroadcastState.submitted BroadcastState.outcome)
    { senderCorrupt := false } ∅ κ (by simp [overwriteSubmitF, fbc])
    overwriteLatchAttackEnv []).trans ?_
  uc_norm [overwriteLatchAttackEnv, queryParty, queryAdv, corruptRouter, routeNet,
    IdealFunctionality.toProtocol, overwriteSubmitF, fbc, BroadcastState.onBackdoor,
    StateT.run, latchStepViolation, latchOutcomeViolation, Finset.notMem_empty,
    Option.isNone_none, ↓reduceIte, ProbOracleComp.sample_pure, Machine.closeEval_pure]

end Cslib.Crypto.Protocols.UC
