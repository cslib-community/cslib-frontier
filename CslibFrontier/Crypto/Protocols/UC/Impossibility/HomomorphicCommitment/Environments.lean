/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.HomomorphicCommitment.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Attack Environments and Pre-Open Hiding View for `fHCom 0 cap`

Defines the bit-independent pre-open hiding view `hcomPreOpenView`, extracted simulator helpers
`simHComCommit` and `simHComOpen`, the honest completeness environment `honestHComEnv`, and the
Canetti-Fischlin attack environments `corruptReceiverEnv` (`C = {1}`) and `corruptCommitterEnv`
(`C = {0}`) together with their total and external-only query-budget bounds.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComImpossibility.hcomPreOpenState`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.hcomOpenedState`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.hcomPreOpenStep`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.hcomPreOpenView`: pre-open and post-open states of
  `fHCom 0 cap` and the bit-independent corrupted-receiver view machine.
* `Cslib.Crypto.Protocols.UC.HComImpossibility.simHComCommit`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.simHComOpen`: pre-open commit and post-open
  opening simulations extracted from a corrupted-receiver simulator `S1`.
* `Cslib.Crypto.Protocols.UC.HComImpossibility.honestHComEnv`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.corruptReceiverEnv`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.corruptCommitterPrefix`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.corruptCommitterSuffix`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.corruptCommitterEnv`: honest completeness,
  corrupted-receiver, and corrupted-committer attack environments.

## Main results

* `Cslib.Crypto.Protocols.UC.HComImpossibility.runFrom_fHCom_committed`: pre-open hiding
  factorization of `fHCom 0 cap` at `C = {1}` through `hcomPreOpenView`.
* `Cslib.Crypto.Protocols.UC.HComImpossibility.isQueryBounded_corruptReceiverEnv`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.isExtQueryBounded_corruptReceiverEnv`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.corruptReceiverEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.isQueryBounded_corruptCommitterEnv`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.isExtQueryBounded_corruptCommitterEnv`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.corruptCommitterEnv_polyBounded`: total and
  external-only call-budget bounds for both attack environments.
-/

namespace Cslib.Crypto.Protocols.UC.HComImpossibility

/-! ### Pre-open hiding of `fHCom 0 cap` under `C = {1}` -/

/-- State of `fHCom 0 cap` after committer `0` commits `b` at slot `id < c`, with receipt-delivery
flag `recDel` and abort flag `aborted`, before any opening is submitted. -/
@[expose] public def hcomPreOpenState (c id : ℕ) (b recDel aborted : Bool) : HComState where
  cap := c
  bits := Function.update (fun _ => none) id (some b)
  comDelivered := fun j => (j == id) && recDel
  opened := fun _ => none
  openDelivered := fun _ => false
  aborted := aborted

/-- State of `fHCom 0 cap` after committer `0` commits `b` at slot `id < c` and submits
`.openLin [id]`, before any opening is delivered to receiver `1`. -/
@[expose] public def hcomOpenedState (c id : ℕ) (b recDel aborted : Bool) : HComState where
  cap := c
  bits := Function.update (fun _ => none) id (some b)
  comDelivered := fun j => (j == id) && recDel
  opened := Function.update (fun _ => none) [id] (some b)
  openDelivered := fun _ => false
  aborted := aborted

/-- Pure single-step transition of `hcomPreOpenView id`, tracking only `(recDel, aborted)`. -/
@[expose] public def hcomPreOpenStep (id : ℕ)
    (q : RoutedNetQ 2 HComInput HComBackdoor) (st : Bool × Bool) :
    RoutedNetR HComOutput (Option HComOutput) × (Bool × Bool) :=
  let recDel := st.1
  let ab := st.2
  match q with
  | .inl (i, x) =>
    if i = 1 then
      match x with
      | .queryCommit j =>
        (.inl (if j == id && recDel then some (.committed j)
          else if ab then some .aborted else none), st)
      | .queryOpen _ => (.inl (if ab then some .aborted else none), st)
      | .commit _ _ | .openLin _ => (.inl none, st)
    else (.inl none, st)
  | .inr (.queryCommit j) =>
    (.inr (if j == id then some (.committed j)
      else if ab then some .aborted else none), st)
  | .inr (.queryOpen _) => (.inr (if ab then some .aborted else none), st)
  | .inr (.deliverCommit j) => (.inr none, ((!ab && (j == id)) || recDel, ab))
  | .inr (.deliverOpen _) => (.inr none, st)
  | .inr .abort => (.inr none, (recDel, true))

/-- Bit-independent machine modeling the corrupted-receiver (`C = {1}`) view of
`corruptRouter {1} ((fHCom 0 cap).toProtocol kappa {1})` while slot `id` is committed and
unopened. -/
@[expose] public def hcomPreOpenView (id : ℕ) :
    Machine OracleSpec.empty
      (netSpec (RoutedNetQ 2 HComInput HComBackdoor)
        (RoutedNetR HComOutput (Option HComOutput))) where
  State := Bool × Bool
  init := pure (false, false)
  handle q st := pure (hcomPreOpenStep id q st)

private theorem comDelivered_update_id (id : ℕ) (recDel : Bool) :
    Function.update (fun j => (j == id) && recDel) id true = fun j => (j == id) && true := by
  funext j
  by_cases hj : j = id
  · subst hj
    simp
  · rw [Function.update_of_ne hj]
    simp [hj]

private theorem handle_corruptRouter_fHCom_committed (cap : ℕ → ℕ) (κ id : ℕ) (b : Bool)
    (q : RoutedNetQ 2 HComInput HComBackdoor) (st : Bool × Bool) :
    ((corruptRouter ({1} : Finset (Fin 2)) ((fHCom 0 cap).toProtocol κ {1})).handle (.inr q)).run
      (hcomPreOpenState (cap κ) id b st.1 st.2) =
      Prod.map _root_.id (fun st' => hcomPreOpenState (cap κ) id b st'.1 st'.2) <$>
        ((hcomPreOpenView id).handle q).run st := by
  rcases st with ⟨recDel, ab⟩
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · rfl
    · cases x <;> cases recDel <;> cases ab <;> rfl
  · cases bq with
    | queryCommit j =>
      rw [corruptRouter_handle_inr_inr]
      by_cases hj : j = id
      · subst hj
        cases ab <;> simp [Functor.map, StateT.map, fHCom, IdealFunctionality.toProtocol,
          hcomPreOpenState, hcomPreOpenView, hcomPreOpenStep, HComState.stepBackdoor, StateT.run]
          <;> rfl
      · cases ab <;> simp [Functor.map, StateT.map, fHCom, IdealFunctionality.toProtocol,
          hcomPreOpenState, hcomPreOpenView, hcomPreOpenStep, HComState.stepBackdoor, StateT.run,
          hj] <;> rfl
    | queryOpen ids => cases ab <;> rfl
    | deliverCommit j =>
      rw [corruptRouter_handle_inr_inr]
      by_cases hj : j = id
      · subst hj
        cases ab
        · simp only [Functor.map, StateT.map, fHCom, IdealFunctionality.toProtocol,
            hcomPreOpenState, hcomPreOpenView, hcomPreOpenStep, HComState.stepBackdoor, StateT.run,
            Bool.not_false, Bool.true_and, Option.isSome_some, Function.update_self,
            beq_self_eq_true, Bool.true_or, ↓reduceIte]
          rw [comDelivered_update_id j recDel]
          simp only [ProbOracleComp.sample_pure, pure_bind]
          change pure _ = Prod.map _ _ <$> pure _
          rw [map_pure]
          rfl
        · cases recDel <;> simp [Functor.map, StateT.map, fHCom, IdealFunctionality.toProtocol,
            hcomPreOpenState, hcomPreOpenView, hcomPreOpenStep, HComState.stepBackdoor, StateT.run]
            <;> rfl
      · cases ab <;> cases recDel <;> simp [Functor.map, StateT.map, fHCom,
          IdealFunctionality.toProtocol, hcomPreOpenState, hcomPreOpenView, hcomPreOpenStep,
          HComState.stepBackdoor, StateT.run, hj, beq_false_of_ne] <;> rfl
    | deliverOpen ids => cases ab <;> rfl
    | abort => rfl

/-- **Pre-open hiding of `fHCom 0 cap` at `C = {1}`:** running any network program against
`corruptRouter {1} ((fHCom 0 cap).toProtocol kappa {1})` from `hcomPreOpenState` factors through
the bit-independent machine `hcomPreOpenView id`. -/
public theorem runFrom_fHCom_committed (cap : ℕ → ℕ) (κ id : ℕ) (b : Bool) {α : Type}
    (program : ProbOracleComp
      (netSpec (RoutedNetQ 2 HComInput HComBackdoor)
        (RoutedNetR HComOutput (Option HComOutput))) α)
    (st : Bool × Bool) :
    (corruptRouter ({1} : Finset (Fin 2)) ((fHCom 0 cap).toProtocol κ {1})).runFrom
      (liftNet program) (hcomPreOpenState (cap κ) id b st.1 st.2) =
      Prod.map _root_.id (fun st' => hcomPreOpenState (cap κ) id b st'.1 st'.2) <$>
        (hcomPreOpenView id).runFrom program st :=
  runFrom_liftNet_map_state
    (corruptRouter ({1} : Finset (Fin 2)) ((fHCom 0 cap).toProtocol κ {1}))
    (hcomPreOpenView id) (fun st' => hcomPreOpenState (cap κ) id b st'.1 st'.2)
    (handle_corruptRouter_fHCom_committed cap κ id b) program st

/-! ### Simulator extraction helpers -/

/-- Run simulator `S1`'s pre-open commit activation on `.inr (.readCommit id)` against the
bit-independent view `hcomPreOpenView id`. -/
@[expose] public def simHComCommit {CommitMsg OpenMsg : Type}
    (S₁ : HComSim CommitMsg OpenMsg) (κ id : ℕ) :
    ProbComp ((RoutedNetR HComOutput (PlainHComNetR CommitMsg OpenMsg) × (S₁ κ {1}).State) ×
      (Bool × Bool)) := do
  let st₀ ← (S₁ κ {1}).init
  Machine.closeProgram
    ((hcomPreOpenView id).runFrom (((S₁ κ {1}).handle (.inr (.readCommit id))).run st₀)
      (false, false))

/-- Run simulator `S1`'s post-open activation on `.inr (.readOpen [id])` for bit `b` from the
saved state `(st1, recDel1, ab1)`. -/
@[expose] public def simHComOpen {CommitMsg OpenMsg : Type}
    (S₁ : HComSim CommitMsg OpenMsg) (cap : ℕ → ℕ) (b : Bool) (κ id : ℕ)
    (st₁ : (S₁ κ {1}).State) (recDel₁ ab₁ : Bool) :
    ProbComp (RoutedNetR HComOutput (PlainHComNetR CommitMsg OpenMsg)) :=
  (Prod.fst ∘ Prod.fst) <$> Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2)) ((fHCom 0 cap).toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr (.readOpen [id]))).run st₁))
      (hcomOpenedState (cap κ) id b recDel₁ ab₁))

private theorem isQueryBounded_hcomPreOpenView (id : ℕ) :
    (hcomPreOpenView id).IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem isQueryBounded_fHCom_router (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C ((fHCom 0 cap).toProtocol κ C)).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | rq
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi]
      exact OracleComp.IsCostBounded.pure _ 0
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
      exact OracleComp.IsCostBounded.pure _ 0
  · rcases rq with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
        exact OracleComp.IsCostBounded.pure _ 0
      · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
        exact OracleComp.IsCostBounded.pure _ 0
    · rw [corruptRouter_handle_inr_inr]
      exact OracleComp.IsCostBounded.pure _ 0

private theorem isQueryBounded_simHComCommit {CommitMsg OpenMsg : Type}
    {S₁ : HComSim CommitMsg OpenMsg} {κ id t : ℕ} (hS : (S₁ κ {1}).IsBounded t) :
    (simHComCommit S₁ κ id).IsQueryBounded (2 * t) :=
  (hS.1.bind fun st₀ =>
    (Machine.isQueryBounded_closeProgram
      (Machine.isQueryBounded_runFrom (isQueryBounded_hcomPreOpenView id)
        (hS.2 (.inr (.readCommit id)) st₀) (false, false))).mono (by rw [Nat.mul_one])).mono
    (by omega)

private theorem isQueryBounded_simHComOpen {CommitMsg OpenMsg : Type}
    {S₁ : HComSim CommitMsg OpenMsg} {cap : ℕ → ℕ} {κ id t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (b : Bool)
    (st₁ : (S₁ κ {1}).State) (recDel₁ ab₁ : Bool) :
    (simHComOpen S₁ cap b κ id st₁ recDel₁ ab₁).IsQueryBounded t :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
    (Machine.isQueryBounded_closeProgram
      (Machine.isQueryBounded_runFrom (isQueryBounded_fHCom_router cap κ {1})
        (Machine.isQueryBounded_liftRightProgram _ (hS.2 (.inr (.readOpen [id])) st₁))
        (hcomOpenedState (cap κ) id b recDel₁ ab₁))).mono (by rw [Nat.mul_one])

/-! ### Attack environments and call budgets -/

/-- Honest completeness environment (`C = empty`) driving `dummyAdversary` to commit `b` at slot
`id`, deliver the commitment, open `[id]`, deliver the opening, and check the receiver output. -/
@[expose] public def honestHComEnv {CommitMsg OpenMsg : Type} (id : ℕ) (b : Bool) :
    Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (PlainHComNetQ CommitMsg OpenMsg))
      (RoutedNetR HComOutput (PlainHComNetR CommitMsg OpenMsg)) := fun _ _ => do
  let _ ← queryParty 0 (.commit id b)
  let r₁ ← queryAdv (.inr (.readCommit id))
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let _ ← queryAdv (.inr (.deliverCommit id c))
    let _ ← queryParty 0 (.openLin [id])
    let r₂ ← queryAdv (.inr (.readOpen [id]))
    match r₂ with
    | .inr (.openMsg (some o)) =>
      let _ ← queryAdv (.inr (.deliverOpen [id] o))
      let out ← queryParty 1 (.queryOpen [id])
      return decide (out = some (.openedLin [id] b))
    | _ => return false
  | _ => return false

/-- Corrupted-receiver attack environment (`C = {1}`): honest committer `0` commits `b` at slot
`id`, the environment reads `c`, honest committer `0` opens `[id]`, the environment reads `o`, and
the environment runs `scheme.verifyLin kappa [id] [c] o` locally to test `res = some b`. -/
@[expose] public def corruptReceiverEnv {CommitMsg Decom OpenMsg : Type}
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (id : ℕ) (b : Bool) :
    Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (PlainHComNetQ CommitMsg OpenMsg))
      (RoutedNetR HComOutput (PlainHComNetR CommitMsg OpenMsg)) := fun κ _ => do
  let _ ← queryParty 0 (.commit id b)
  let r₁ ← queryAdv (.inr (.readCommit id))
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let _ ← queryParty 0 (.openLin [id])
    let r₂ ← queryAdv (.inr (.readOpen [id]))
    match r₂ with
    | .inr (.openMsg (some o)) =>
      let res ← ProbOracleComp.sample (scheme.verifyLin κ [id] [c] o)
      return decide (res = some b)
    | _ => return false
  | _ => return false

/-- Prefix of `corruptCommitterEnv`: run `simHComCommit S1 kappa id` and deliver any resulting
commitment message for slot `id` to honest receiver `1`. -/
@[expose] public def corruptCommitterPrefix {CommitMsg OpenMsg : Type}
    (S₁ : HComSim CommitMsg OpenMsg) (κ id : ℕ) :
    ProbOracleComp
      (execSpec 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput (PlainHComNetQ CommitMsg OpenMsg))
        (RoutedNetR HComOutput (PlainHComNetR CommitMsg OpenMsg)))
      (Option ((S₁ κ {1}).State × Bool × Bool)) := do
  let ((r₁, st₁), (recDel₁, ab₁)) ← ProbOracleComp.sample (simHComCommit S₁ κ id)
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let _ ← queryAdv (.inr (.deliverCommit id c))
    return some (st₁, recDel₁, ab₁)
  | _ => return none

/-- Suffix of `corruptCommitterEnv`: verify honest receiver `1` outputs `some (.committed id)`,
run `simHComOpen S1 cap b kappa id`, deliver any opening message for `[id]`, and check whether
honest receiver `1` outputs `some (.openedLin [id] b)`. -/
@[expose] public def corruptCommitterSuffix {CommitMsg OpenMsg : Type}
    (S₁ : HComSim CommitMsg OpenMsg) (cap : ℕ → ℕ) (b : Bool) (κ id : ℕ)
    (pre : Option ((S₁ κ {1}).State × Bool × Bool)) :
    ProbOracleComp
      (execSpec 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput (PlainHComNetQ CommitMsg OpenMsg))
        (RoutedNetR HComOutput (PlainHComNetR CommitMsg OpenMsg)))
      Bool := do
  match pre with
  | none => return false
  | some (st₁, recDel₁, ab₁) =>
    let recOut ← queryParty 1 (.queryCommit id)
    if recOut = some (.committed id) then
      let r₂ ← ProbOracleComp.sample (simHComOpen S₁ cap b κ id st₁ recDel₁ ab₁)
      match r₂ with
      | .inr (.openMsg (some o)) =>
        let _ ← queryAdv (.inr (.deliverOpen [id] o))
        let out ← queryParty 1 (.queryOpen [id])
        return decide (out = some (.openedLin [id] b))
      | _ => return false
    else return false

/-- Corrupted-committer equivocation environment (`C = {0}`) built from a corrupted-receiver
simulator `S1`. -/
@[expose] public def corruptCommitterEnv {CommitMsg OpenMsg : Type}
    (S₁ : HComSim CommitMsg OpenMsg) (cap : ℕ → ℕ) (b : Bool) (id : ℕ) :
    Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (PlainHComNetQ CommitMsg OpenMsg))
      (RoutedNetR HComOutput (PlainHComNetR CommitMsg OpenMsg)) := fun κ _ => do
  let pre ← corruptCommitterPrefix S₁ κ id
  corruptCommitterSuffix S₁ cap b κ id pre

/-- Total call bound `pV + 4` for `corruptReceiverEnv` when `verifyLin` uses at most `pV` calls. -/
public theorem isQueryBounded_corruptReceiverEnv {CommitMsg Decom OpenMsg : Type}
    {scheme : PlainHComScheme CommitMsg Decom OpenMsg} {κ id pV : ℕ}
    (hV : ∀ c o, (scheme.verifyLin κ [id] [c] o).IsQueryBounded pV) (b : Bool) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptReceiverEnv scheme id b κ z) (pV + 4) := by
  dsimp only [corruptReceiverEnv]
  rw [show pV + 4 = 1 + (1 + (1 + (1 + pV))) by omega]
  refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
  refine (OracleComp.IsCostBounded.query _).bind fun r₁ => ?_
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩
  · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _
  · refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
    refine (OracleComp.IsCostBounded.query _).bind fun r₂ => ?_
    rcases r₂ with _ | ⟨_ | (_ | o) | _⟩
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    · exact (Machine.isQueryBounded_sample (hV c o)).bind_pure
    · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _

/-- External-query bound `4` for `corruptReceiverEnv`, independent of `verifyLin`'s private
sampling cost. -/
public theorem isExtQueryBounded_corruptReceiverEnv {CommitMsg Decom OpenMsg : Type}
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (κ id : ℕ) (b : Bool) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptReceiverEnv scheme id b κ z) 4 := by
  dsimp only [corruptReceiverEnv]
  rw [show (4 : ℕ) = 1 + (1 + (1 + (1 + 0))) by omega]
  refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
  refine (OracleComp.IsCostBounded.query _).bind fun r₁ => ?_
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩
  · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _
  · refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
    refine (OracleComp.IsCostBounded.query _).bind fun r₂ => ?_
    rcases r₂ with _ | ⟨_ | (_ | o) | _⟩
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    · exact (ProbOracleComp.IsQueryBounded.sample _).bind_pure
    · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _

/-- Polynomial call bound `pV + 4` for `corruptReceiverEnv`. -/
public theorem corruptReceiverEnv_polyBounded {CommitMsg Decom OpenMsg : Type}
    {scheme : PlainHComScheme CommitMsg Decom OpenMsg} {id : ℕ} {pV : Polynomial ℕ}
    (hV : ∀ κ c o, (scheme.verifyLin κ [id] [c] o).IsQueryBounded (pV.eval κ)) (b : Bool) :
    (corruptReceiverEnv scheme id b).PolyBounded (pV + 4) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
    isQueryBounded_corruptReceiverEnv (hV κ) b z

/-- Total call bound `3 * t + 4` for `corruptCommitterEnv` when `S1 kappa {1}` is `t`-bounded. -/
public theorem isQueryBounded_corruptCommitterEnv {CommitMsg OpenMsg : Type}
    {S₁ : HComSim CommitMsg OpenMsg} {cap : ℕ → ℕ} {κ id t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (b : Bool) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptCommitterEnv S₁ cap b id κ z) (3 * t + 4) := by
  dsimp only [corruptCommitterEnv, corruptCommitterPrefix]
  rw [show 3 * t + 4 = (2 * t + 1) + (1 + (t + (1 + 1))) by omega]
  refine ((Machine.isQueryBounded_sample (isQueryBounded_simHComCommit hS)).bind fun x => ?_).bind
    fun pre => ?_
  · rcases x with ⟨⟨r₁, _⟩, _⟩
    rcases r₁ with _ | ⟨(_ | c) | _ | _⟩
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    · exact (OracleComp.IsCostBounded.query _).bind_pure
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
  · rcases pre with _ | ⟨st₁, recDel₁, ab₁⟩
    · exact OracleComp.IsCostBounded.pure _ _
    · dsimp only [corruptCommitterSuffix]
      refine (OracleComp.IsCostBounded.query _).bind fun recOut => ?_
      split_ifs
      · refine (Machine.isQueryBounded_sample
          (isQueryBounded_simHComOpen hS b st₁ recDel₁ ab₁)).bind fun r₂ => ?_
        rcases r₂ with _ | ⟨_ | (_ | o) | _⟩
        · exact OracleComp.IsCostBounded.pure _ _
        · exact OracleComp.IsCostBounded.pure _ _
        · exact OracleComp.IsCostBounded.pure _ _
        · exact (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind_pure
        · exact OracleComp.IsCostBounded.pure _ _
      · exact OracleComp.IsCostBounded.pure _ _

/-- External-query bound `4` for `corruptCommitterEnv`, independent of simulator private
sampling. -/
public theorem isExtQueryBounded_corruptCommitterEnv {CommitMsg OpenMsg : Type}
    (S₁ : HComSim CommitMsg OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ) (b : Bool) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptCommitterEnv S₁ cap b id κ z) 4 := by
  dsimp only [corruptCommitterEnv, corruptCommitterPrefix]
  rw [show (4 : ℕ) = 1 + (1 + (1 + 1)) by omega]
  refine (ProbOracleComp.isCostBounded_sample_bind fun x => ?_).bind fun pre => ?_
  · rcases x with ⟨⟨r₁, _⟩, _⟩
    rcases r₁ with _ | ⟨(_ | c) | _ | _⟩
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    · exact (OracleComp.IsCostBounded.query _).bind_pure
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
  · rcases pre with _ | ⟨st₁, recDel₁, ab₁⟩
    · exact OracleComp.IsCostBounded.pure _ _
    · dsimp only [corruptCommitterSuffix]
      refine (OracleComp.IsCostBounded.query _).bind fun recOut => ?_
      split_ifs
      · refine ProbOracleComp.isCostBounded_sample_bind fun r₂ => ?_
        rcases r₂ with _ | ⟨_ | (_ | o) | _⟩
        · exact OracleComp.IsCostBounded.pure _ _
        · exact OracleComp.IsCostBounded.pure _ _
        · exact OracleComp.IsCostBounded.pure _ _
        · exact (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind_pure
        · exact OracleComp.IsCostBounded.pure _ _
      · exact OracleComp.IsCostBounded.pure _ _

/-- Polynomial call bound `3 * pS + 4` for `corruptCommitterEnv`. -/
public theorem corruptCommitterEnv_polyBounded {CommitMsg OpenMsg : Type}
    {S₁ : HComSim CommitMsg OpenMsg} {cap : ℕ → ℕ} {id : ℕ} {pS : Polynomial ℕ}
    (hS : ∀ κ, (S₁ κ {1}).IsBounded (pS.eval κ)) (b : Bool) :
    (corruptCommitterEnv S₁ cap b id).PolyBounded (3 * pS + 4) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using
    isQueryBounded_corruptCommitterEnv (hS κ) b z

end Cslib.Crypto.Protocols.UC.HComImpossibility
