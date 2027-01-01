/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.DuplexChannel.Defs
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Ideal
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Ideal-World Zero-Acceptance Theorems for Plain-Model `fauthDuplex` Impossibility

This module proves exact ideal-world `PMF.pure false` theorems against `fauthDuplex dom` at
`C = empty` for every simulator `Sim` (even computationally unbounded), reusing the polymorphic
pure-functionality engine
(`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain/Ideal.lean`).

Also includes closed non-vacuous `private example` witnesses showing that `fauthDuplex (fun _ _ =>
true)` with an explicit simulator achieves `PMF.pure true` on honest two-party `honestEnv` runs in
both directions (`0 -> 1` and `1 -> 0`).

## Main results

* `Cslib.Crypto.Protocols.UC.DuplexChannel.eval_exec_fauthDuplex_forgeEnv_eq_pure_false`:
  single-session forgery (`forgeEnv`, `(sc k).pred none = false`) always outputs `false` against
  `fauthDuplex dom`.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.eval_exec_fauthDuplex_mitmEnv_eq_pure_false`:
  two-session MITM message substitution (`mitmEnv`, `scA` commits `owner` at most to `w0`, `scB`
  rejects `none` and `some w0` at `target`) always outputs `false` against `fauthDuplex dom`
  (without needing `dom k w0 = true`).
-/

namespace Cslib.Crypto.Protocols.UC.DuplexChannel

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain
open Cslib.Probability

/-! ### `fauthDuplex`-specific invariant helpers -/

private theorem fin2_one_sub_ne (t : Fin 2) : 1 - t ≠ t := by
  fin_cases t <;> decide

private theorem duplexSlot_onBackdoor_msg (owner : Fin 2) (bq : DuplexBackdoor)
    (s : DuplexState) : ((DuplexState.backdoor bq s).2.get owner).msg = (s.get owner).msg := by
  cases bq with
  | leak _ => rfl
  | release j =>
    by_cases hj : j = owner
    · subst hj
      simp [DuplexState.backdoor, AuthSlot.release_msg]
    · simp [DuplexState.backdoor, DuplexState.get_set_of_ne _ (Ne.symm hj)]

private theorem duplexSlot_onInput_ne (dom : ℕ → List Bool → Bool) {i j : Fin 2} (hne : i ≠ j)
    (x : AuthInput) (s : DuplexState) :
    ((DuplexState.input dom i x s).2.get j).msg = (s.get j).msg := by
  cases x with
  | recv => rfl
  | send _ => exact congrArg AuthSlot.msg (DuplexState.get_set_of_ne s hne.symm _)

private theorem duplexSlotInv_onInput_owner (dom : ℕ → List Bool → Bool) (owner : Fin 2)
    (w₀ : List Bool) {x : AuthInput} (hx : DuplexCommittedTo w₀ x) {s : DuplexState}
    (hs : (s.get owner).msg = none ∨ (s.get owner).msg = some w₀) :
    ((DuplexState.input dom owner x s).2.get owner).msg = none ∨
      ((DuplexState.input dom owner x s).2.get owner).msg = some w₀ := by
  cases x with
  | recv => exact hs
  | send v =>
    obtain rfl := hx
    simp only [DuplexState.input, DuplexState.get_set_self]
    rcases AuthSlot.submit_cases (dom s.secParam) v (s.get owner) with ⟨_, heq⟩ | ⟨_, _, heq⟩
    · rwa [heq]
    · rw [heq]
      exact Or.inr rfl

/-! ### Main ideal-world zero-acceptance theorems -/

/-- Exact ideal-world single-session forgery theorem: against `fauthDuplex dom` at `C = empty`,
whenever `(sc k).pred none = false`, every simulator `Sim` (even computationally unbounded) makes
`forgeEnv` output `false` with probability `1`. -/
public theorem eval_exec_fauthDuplex_forgeEnv_eq_pure_false (dom : ℕ → List Bool → Bool)
    {S Msg : Type} (P : PlainDuplexProtocol S Msg) (sc : ℕ → DuplexScenario)
    (Sim : DuplexAdv Msg) (κ : ℕ) (z : List Bool) (hpred : (sc κ).pred none = false) :
    (exec (fauthDuplex dom).toProtocol Sim ∅ (forgeEnv P sc) κ z).eval = PMF.pure false := by
  refine exec_ideal_forgeEnv_eq_pure_false_of_pure (fauthDuplex dom) P sc Sim κ z
    { secParam := κ } rfl (DuplexState.input dom) DuplexState.backdoor
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun s => (s.get (1 - (sc κ).target)).msg = none) (fun _ => True)
    (by generalize (sc κ).target = t; fin_cases t <;> rfl)
    (fun p _ _ s hs =>
      (duplexSlot_onInput_ne dom (fin2_one_sub_ne (sc κ).target).symm p.2 s).trans hs)
    (fun bq s hs => (duplexSlot_onBackdoor_msg (1 - (sc κ).target) bq s).trans hs)
    (fun s hs _ => by
      cases hp : (sc κ).poll with
      | send _ => exact hpred
      | recv =>
        dsimp only [DuplexState.input]
        rw [AuthSlot.read, hs]
        simp [hpred])
    (fun _ _ _ _ _ _ => trivial)

/-- Exact ideal-world two-session MITM substitution theorem: against `fauthDuplex dom` at
`C = empty`, when Session A's inputs at `owner` (and final poll if `(scA k).target = owner`) satisfy
`DuplexCommittedTo w0`, and `(scB k).pred` rejects both `none` and `some w0` at `target`, every
simulator `Sim` (even unbounded) makes `mitmEnv` output `false` with probability `1` (without
requiring `dom k w0 = true`). -/
public theorem eval_exec_fauthDuplex_mitmEnv_eq_pure_false (dom : ℕ → List Bool → Bool)
    {S Msg : Type} (P : PlainDuplexProtocol S Msg) (owner target : Fin 2)
    (scA scB : ℕ → DuplexScenario) (w₀ : List Bool) (Sim : DuplexAdv Msg)
    (κ : ℕ) (z : List Bool) (htB : (scB κ).target = target)
    (hpredB0 : (scB κ).pred none = false) (hpredB1 : (scB κ).pred (some w₀) = false)
    (hA : ∀ q ∈ (scA κ).inputs, q.1 = owner → DuplexCommittedTo w₀ q.2)
    (hPollA : (scA κ).target = owner → DuplexCommittedTo w₀ (scA κ).poll) :
    (exec (fauthDuplex dom).toProtocol Sim ∅ (mitmEnv P owner target scA scB) κ z).eval =
      PMF.pure false := by
  let Inv (s : DuplexState) : Prop :=
    (s.get (1 - target)).msg = none ∨ (s.get (1 - target)).msg = some w₀
  refine exec_ideal_mitmEnv_eq_pure_false_of_pure (fauthDuplex dom) P owner target scA scB Sim κ z
    htB { secParam := κ } rfl (DuplexState.input dom) DuplexState.backdoor
    (fun _ _ _ => rfl) (fun _ _ => rfl) Inv (fun _ => True)
    (Or.inl (by fin_cases target <;> rfl))
    (fun p hp hi s hs => by
      dsimp only [Inv] at hs ⊢
      by_cases h : owner = 1 - target
      · rw [← h] at hs ⊢
        exact duplexSlotInv_onInput_owner dom owner w₀ (hA p hp hi) hs
      · rw [duplexSlot_onInput_ne dom h p.2 s]
        exact hs)
    (fun htA s hs => by
      dsimp only [Inv] at hs ⊢
      by_cases h : owner = 1 - target
      · rw [← h] at hs ⊢
        exact duplexSlotInv_onInput_owner dom owner w₀ (hPollA htA) hs
      · rw [duplexSlot_onInput_ne dom h (scA κ).poll s]
        exact hs)
    (fun p _ _ s hs => by
      dsimp only [Inv] at hs ⊢
      rw [duplexSlot_onInput_ne dom (fin2_one_sub_ne target).symm p.2 s]
      exact hs)
    (fun bq s hs => by
      dsimp only [Inv] at hs ⊢
      rw [duplexSlot_onBackdoor_msg (1 - target) bq s]
      exact hs)
    (fun s hs _ => by
      cases hp : (scB κ).poll with
      | send _ => exact hpredB0
      | recv =>
        simp only [DuplexState.input, AuthSlot.read]
        rcases hs with h | h <;> cases hrel : (s.get (1 - target)).released <;>
          simp [h, hpredB0, hpredB1])
    (fun _ _ _ _ _ _ => trivial)

/-! ### Non-degenerate ideal-world honesty witness -/

private def idealDeliverSim (dir : Fin 2) :
    ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (PlainDuplexNetQ Unit))
      (RoutedNetR (List Bool) (Option Unit)) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun _ _ => do
        let _ ← queryNet (.inr (.release dir))
        pure (.inr none, ()) }

private noncomputable abbrev idealDeliverM (dir : Fin 2) :=
  execMachine (fauthDuplex (fun _ _ => true)).toProtocol (idealDeliverSim dir) 0 ∅

private noncomputable abbrev idealDeliverSt (dir : Fin 2) (s : DuplexState) :
    (idealDeliverM dir).State := ((), s)

private theorem idealDeliver_stepIn {α : Type} (dir i : Fin 2) (x : AuthInput)
    (s : DuplexState) (k : Option (List Bool) → ProbOracleComp _ α) :
    (idealDeliverM dir).runFrom (queryParty i x >>= k) (idealDeliverSt dir s) =
      (idealDeliverM dir).runFrom (k (DuplexState.input (fun _ _ => true) i x s).1)
        (idealDeliverSt dir (DuplexState.input (fun _ _ => true) i x s).2) := by
  have hIn : ((idealDeliverM dir).handle (.inl (i, x))).run (idealDeliverSt dir s) =
      pure ((DuplexState.input (fun _ _ => true) i x s).1,
        idealDeliverSt dir (DuplexState.input (fun _ _ => true) i x s).2) :=
    execMachine_ideal_handle_inl_of_pure (fauthDuplex (fun _ _ => true)) (idealDeliverSim dir) 0 ∅
      (Finset.notMem_empty i) x (idealDeliverSt dir s) rfl
  rw [queryParty, Machine.runFrom_bind, Machine.runFrom_query, hIn, pure_bind]

private theorem idealDeliver_stepAdv {α : Type} (dir : Fin 2)
    (q : RoutedNetQ 2 AuthInput (PlainDuplexNetQ Unit)) (s : DuplexState)
    (k : RoutedNetR (List Bool) (Option Unit) → ProbOracleComp _ α) :
    (idealDeliverM dir).runFrom (queryAdv q >>= k) (idealDeliverSt dir s) =
      (idealDeliverM dir).runFrom (k (.inr none))
        (idealDeliverSt dir (DuplexState.backdoor (.release dir) s).2) := by
  have hAdv : ((idealDeliverM dir).handle (.inr q)).run (idealDeliverSt dir s) =
      pure (.inr none, idealDeliverSt dir (DuplexState.backdoor (.release dir) s).2) := by
    refine (execMachine_handle_inr (fauthDuplex (fun _ _ => true)).toProtocol
      (idealDeliverSim dir) 0 ∅ q (idealDeliverSt dir s)).trans ?_
    uc_norm [idealDeliverSim, queryNet, liftNet, corruptRouter_handle_inr_inr, fauthDuplex,
      IdealFunctionality.toProtocol, idealDeliverSt]
  rw [queryAdv, Machine.runFrom_bind, Machine.runFrom_query, hAdv, pure_bind]

-- Closed non-vacuous ideal-world witness: in both directions `dir : Fin 2`, when honest sender
-- `dir` submits `[true]` and `idealDeliverSim dir` releases slot `dir`, `honestEnv` outputs `true`
-- with probability `1`.
private example (dir : Fin 2) :
    (exec (fauthDuplex (fun _ _ => true)).toProtocol (idealDeliverSim dir) ∅
      (honestEnv Unit fun _ =>
        { preSched := []
          inputs := [(dir, .send [true])]
          postSched := [(dir, 1 - dir)]
          target := 1 - dir
          poll := .recv
          pred := fun o => decide (o = some [true]) }) 0 []).eval = PMF.pure true := by
  have hInit : (idealDeliverM dir).init = pure (idealDeliverSt dir { secParam := 0 }) :=
    execMachine_ideal_init_of_pure_pair (fauthDuplex (fun _ _ => true)) (idealDeliverSim dir)
      0 ∅ rfl rfl
  rw [exec, Machine.run, Machine.link]
  change (Machine.closeProgram (ProbOracleComp.sample (idealDeliverM dir).init >>= fun st =>
    Prod.fst <$> (idealDeliverM dir).runFrom _ st)).eval = PMF.pure true
  rw [hInit, ProbOracleComp.sample_pure, pure_bind]
  simp only [honestEnv, runHonestSched, runHonestInputs, bind_assoc, pure_bind]
  rw [idealDeliver_stepIn, idealDeliver_stepAdv]
  dsimp only
  rw [pure_bind, idealDeliver_stepIn, Machine.runFrom_pure]
  fin_cases dir <;> simp [DuplexState.input, DuplexState.backdoor, AuthSlot.submit,
    AuthSlot.release, AuthSlot.read]

end Cslib.Crypto.Protocols.UC.DuplexChannel
