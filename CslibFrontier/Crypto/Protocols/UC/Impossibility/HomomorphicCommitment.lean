/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.HomomorphicCommitment.Environments
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Impossibility of UC XOR-Homomorphic Bit Commitment

This module adapts the Canetti-Fischlin plain-model impossibility argument
([CanettiFischlin2001], Theorem 6) to the unidirectional XOR-homomorphic bit-commitment
functionality `fHCom 0 cap`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/HomomorphicCommitment.lean`) and multi-slot
plain-model schemes `PlainHComScheme`
(`CslibFrontier/Crypto/Protocols/UC/Impossibility/HomomorphicCommitment/Defs.lean`).

Scope relative to the source theorem:
- `PlainHComScheme` models a plain-model multi-slot commitment and linear-opening protocol with
  no setup and no shared state between committer `0` and receiver `1`;
- the asymptotic impossibility `not_realizes_fHCom` requires a slot `id` with `id < cap kappa`
  eventually and honest single-slot acceptance probabilities summing to at least `1 + c` for a
  constant `c > 0` (when `cap kappa = 0`, `fHCom 0 cap` accepts no commitments and is trivially
  realizable);
- `Realizes` fixes one simulator family `S` before the environment is chosen (the static
  corruption set is passed to `S`, so separate simulators for `C = {1}` and `C = {0}` appear in
  the concrete trade-off `acceptProb_add_le_one_add_advantage`);
- `PolyBounded` counts oracle calls and allows unbounded local computation between them.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComImpossibility.simulatedTranscriptGame`: common closed experiment
  equating ideal corrupted-receiver (`C = {1}`) and real corrupted-committer (`C = {0}`) runs.

## Main results

* `Cslib.Crypto.Protocols.UC.HComImpossibility.eval_exec_honestHComEnv`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.eval_exec_real_corruptReceiverEnv`: real-world
  completeness equalities matching `PlainHComScheme.acceptGame`.
* `Cslib.Crypto.Protocols.UC.HComImpossibility.exec_fHCom_corruptReceiverEnv_eq`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.exec_real_corruptCommitterEnv_eq`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.exec_real_corruptCommitterEnv_eq_exec_fcom`:
  man-in-the-middle equivocation identity between real `C = {0}` and ideal `C = {1}`.
* `Cslib.Crypto.Protocols.UC.HComImpossibility.succProbability_exec_fHCom_corruptCommitterEnv`:
  ideal-world binding inequality bounding the sum of `false` and `true` success probabilities by
  `1`.
* `Cslib.Crypto.Protocols.UC.HComImpossibility.acceptProb_add_le_one_add_advantage`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.acceptProb_add_le_of_indistinguishableWithin`:
  concrete quantitative trade-offs against arbitrary simulators and
  `Game.IndistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.HComImpossibility.not_emulatesDummyWithin_fHCom`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.not_realizesWithin_fHCom`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.not_realizes_fHCom`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.not_realizes_fHCom_of_perfectlyComplete`: concrete
  and asymptotic plain-model UC impossibility theorems for `fHCom 0 cap`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Theorem 6.
-/

namespace Cslib.Crypto.Protocols.UC.HComImpossibility

open scoped NNReal

/-! ### Real-world completeness and simulated transcript identities -/

private def plainState {CommitMsg Decom OpenMsg : Type} [DecidableEq CommitMsg]
    [DecidableEq OpenMsg] (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (s₁ : HComSenderState CommitMsg Decom OpenMsg) (s₂ : HComReceiverState CommitMsg) :
    (corruptRouter C (scheme.toProtocol cap κ C)).State := (s₁, s₂)

private theorem handle_plain_commit {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (hid : id < cap κ) (b : Bool)
    (s₂ : HComReceiverState CommitMsg) :
    ((corruptRouter C (scheme.toProtocol cap κ C)).handle (Sum.inl (0, .commit id b))).run
      (plainState scheme cap κ C { cap := cap κ } s₂) =
      (fun cd => (none, plainState scheme cap κ C
        { cap := cap κ, com := Function.update (fun _ => none) id (some cd) } s₂)) <$>
        ProbOracleComp.sample (scheme.commit κ id b) := by
  rw [corruptRouter_handle_inl_of_notMem C _ h0]
  uc_norm [PlainHComScheme.toProtocol, PlainHComScheme.stepSender, plainState, StateT.run, h0,
    hid, bind_pure_comp, Functor.map_map, ↓reduceIte, decide_true, Option.isNone_none,
    Bool.and_self]

private theorem handle_plain_openLin {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (cd : CommitMsg × Decom)
    (s₂ : HComReceiverState CommitMsg) :
    ((corruptRouter C (scheme.toProtocol cap κ C)).handle (Sum.inl (0, .openLin [id]))).run
      (plainState scheme cap κ C
        { cap := cap κ, com := Function.update (fun _ => none) id (some cd) } s₂) =
      (fun o => (none, plainState scheme cap κ C
        { cap := cap κ, com := Function.update (fun _ => none) id (some cd),
          openMsg := Function.update (fun _ => none) [id] (some o) } s₂)) <$>
        ProbOracleComp.sample (scheme.openLin κ [id] [cd]) := by
  have hmap : List.mapM (Function.update (fun _ => none) id (some cd)) [id] = some [cd] := by simp
  rw [corruptRouter_handle_inl_of_notMem C _ h0]
  uc_norm [PlainHComScheme.toProtocol, PlainHComScheme.stepSender, plainState, StateT.run, h0,
    bind_pure_comp, Functor.map_map, ↓reduceIte, hmap]

private theorem handle_plain_readCommit {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ)
    (C : Finset (Fin 2)) (cd : CommitMsg × Decom) (s₂ : HComReceiverState CommitMsg) :
    ((corruptRouter C (scheme.toProtocol cap κ C)).handle (Sum.inr (.inr (.readCommit id)))).run
      (plainState scheme cap κ C
        { cap := cap κ, com := Function.update (fun _ => none) id (some cd) } s₂) =
      pure (.inr (.commitMsg (some cd.1)), plainState scheme cap κ C
        { cap := cap κ, com := Function.update (fun _ => none) id (some cd) } s₂) := by
  rw [corruptRouter_handle_inr_inr]
  simp only [Functor.map, StateT.map, PlainHComScheme.toProtocol, plainState, StateT.run,
    Function.update_self, bind_pure_comp]
  rfl

private theorem handle_plain_readOpen {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ)
    (C : Finset (Fin 2)) (cd : CommitMsg × Decom) (o : OpenMsg)
    (s₂ : HComReceiverState CommitMsg) :
    ((corruptRouter C (scheme.toProtocol cap κ C)).handle (Sum.inr (.inr (.readOpen [id])))).run
      (plainState scheme cap κ C
        { cap := cap κ, com := Function.update (fun _ => none) id (some cd),
          openMsg := Function.update (fun _ => none) [id] (some o) } s₂) =
      pure (.inr (.openMsg (some o)), plainState scheme cap κ C
        { cap := cap κ, com := Function.update (fun _ => none) id (some cd),
          openMsg := Function.update (fun _ => none) [id] (some o) } s₂) := by
  rw [corruptRouter_handle_inr_inr]
  simp only [Functor.map, StateT.map, PlainHComScheme.toProtocol, plainState, StateT.run,
    Function.update_self, bind_pure_comp]
  rfl

private theorem handle_plain_deliverCommit {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ)
    (C : Finset (Fin 2)) (hid : id < cap κ)
    (s₁ : HComSenderState CommitMsg Decom OpenMsg) (c : CommitMsg)
    (hmatch : (0 : Fin 2) ∈ C ∨ ∃ d, s₁.com id = some (c, d)) :
    ((corruptRouter C (scheme.toProtocol cap κ C)).handle
      (Sum.inr (.inr (.deliverCommit id c)))).run
      (plainState scheme cap κ C s₁ { cap := cap κ }) =
      pure (.inr .ack, plainState scheme cap κ C s₁
        { cap := cap κ, com := Function.update (fun _ => none) id (some c) }) := by
  rw [corruptRouter_handle_inr_inr]
  rcases hmatch with h0 | ⟨d, hd⟩
  · simp [Functor.map, StateT.map, PlainHComScheme.toProtocol, PlainHComScheme.deliverCommit,
      plainState, StateT.run, hid, h0]
    rfl
  · simp [Functor.map, StateT.map, PlainHComScheme.toProtocol, PlainHComScheme.deliverCommit,
      plainState, StateT.run, hid, hd]
    rfl

private theorem sample_map_freeM {Query : Type} {spec : Query → Type} {α β : Type}
    (f : α → β) (p : ProbComp α) :
    ProbOracleComp.sample (spec := spec) (f <$> p) =
      f <$> ProbOracleComp.sample (spec := spec) p := by
  induction p using OracleComp.induction with
  | pure a => rfl
  | query_bind u k ih =>
    simp only [ProbOracleComp.sample, OracleComp.substitute_bind, OracleComp.substitute_query]
    exact congrArg _ (funext ih)

private theorem handle_plain_deliverOpen {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ)
    (C : Finset (Fin 2)) (s₁ : HComSenderState CommitMsg Decom OpenMsg) (c : CommitMsg)
    (o : OpenMsg) (hmatch : (0 : Fin 2) ∈ C ∨ s₁.openMsg [id] = some o) :
    ((corruptRouter C (scheme.toProtocol cap κ C)).handle
      (Sum.inr (.inr (.deliverOpen [id] o)))).run
      (plainState scheme cap κ C s₁
        { cap := cap κ, com := Function.update (fun _ => none) id (some c) }) =
      (fun res => (.inr .ack, plainState scheme cap κ C s₁
        { cap := cap κ, com := Function.update (fun _ => none) id (some c),
          opened := match res with
            | some v => Function.update (fun _ => none) [id] (some v)
            | none => fun _ => none })) <$>
        ProbOracleComp.sample (scheme.verifyLin κ [id] [c] o) := by
  have hmap : List.mapM (Function.update (fun _ => none) id (some c)) [id] = some [c] := by simp
  have hd : PlainHComScheme.deliverOpen scheme κ C [id] o
      (s₁, { cap := cap κ, com := Function.update (fun _ => none) id (some c) }) =
      (fun res : Option Bool =>
        (PlainHComNetR.ack, (s₁, HComReceiverState.mk (cap κ)
          (Function.update (fun _ => none) id (some c))
          (match res with
            | some v => Function.update (fun _ => none) [id] (some v)
            | none => fun _ => none)))) <$> scheme.verifyLin κ [id] [c] o := by
    rcases hmatch with h0 | ho
    · simp only [PlainHComScheme.deliverOpen, hmap, h0, decide_true, Bool.true_or,
        Option.isNone_none, Bool.and_self, ↓reduceIte, bind_pure_comp]
      rfl
    · simp only [PlainHComScheme.deliverOpen, hmap, ho, beq_self_eq_true, Bool.or_true,
        Option.isNone_none, Bool.and_self, ↓reduceIte, bind_pure_comp]
      rfl
  rw [corruptRouter_handle_inr_inr]
  dsimp only [Functor.map, StateT.map, PlainHComScheme.toProtocol, plainState, StateT.run]
  rw [hd, sample_map_freeM, bind_map_left, ← map_eq_pure_bind]
  rfl

private theorem handle_plain_queryCommit {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ)
    (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C)
    (s₁ : HComSenderState CommitMsg Decom OpenMsg) (c : CommitMsg) :
    ((corruptRouter C (scheme.toProtocol cap κ C)).handle (Sum.inl (1, .queryCommit id))).run
      (plainState scheme cap κ C s₁
        { cap := cap κ, com := Function.update (fun _ => none) id (some c) }) =
      pure (some (.committed id), plainState scheme cap κ C s₁
        { cap := cap κ, com := Function.update (fun _ => none) id (some c) }) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [corruptRouter_handle_inl_of_notMem C _ h1]
  simp only [PlainHComScheme.toProtocol, PlainHComScheme.stepReceiver, plainState, StateT.run,
    h10, h1, ↓reduceIte, Function.update_self]
  rfl

private theorem handle_plain_queryOpen {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ)
    (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C)
    (s₁ : HComSenderState CommitMsg Decom OpenMsg) (c : CommitMsg) (res : Option Bool) :
    ((corruptRouter C (scheme.toProtocol cap κ C)).handle (Sum.inl (1, .queryOpen [id]))).run
      (plainState scheme cap κ C s₁
        { cap := cap κ, com := Function.update (fun _ => none) id (some c),
          opened := match res with
            | some v => Function.update (fun _ => none) [id] (some v)
            | none => fun _ => none }) =
      pure (res.map (.openedLin [id]), plainState scheme cap κ C s₁
        { cap := cap κ, com := Function.update (fun _ => none) id (some c),
          opened := match res with
            | some v => Function.update (fun _ => none) [id] (some v)
            | none => fun _ => none }) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [corruptRouter_handle_inl_of_notMem C _ h1]
  cases res <;>
    simp [PlainHComScheme.toProtocol, PlainHComScheme.stepReceiver, plainState, StateT.run,
      h10, h1] <;> rfl

/-- With no corruptions (`C = empty`) and `dummyAdversary`, running `honestHComEnv id b` against
`scheme.toProtocol cap` when `id < cap kappa` produces `scheme.acceptGame kappa id b`. -/
public theorem eval_exec_honestHComEnv {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ)
    {κ id : ℕ} (hid : id < cap κ) (b : Bool) (z : List Bool) :
    (exec (scheme.toProtocol cap) (dummyAdversary 2 _ _) ∅ (honestHComEnv id b) κ z).eval =
      scheme.acceptGame κ id b := by
  have hinit : (corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol cap κ ∅)).init =
      pure (plainState scheme cap κ ∅ { cap := cap κ } { cap := cap κ }) := rfl
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, honestHComEnv,
    PlainHComScheme.acceptGame, hinit,
    handle_plain_commit scheme cap κ id ∅ (Finset.notMem_empty 0) hid b,
    handle_plain_readCommit scheme cap κ id ∅]
  refine congrArg (PMF.bind _) (funext fun cd => ?_)
  have hdc := handle_plain_deliverCommit scheme cap κ id ∅ hid
    { cap := cap κ, com := Function.update (fun _ => none) id (some cd) } cd.1
    (Or.inr ⟨cd.2, by simp⟩)
  uc_norm [hdc, handle_plain_openLin scheme cap κ id ∅ (Finset.notMem_empty 0),
    handle_plain_readOpen scheme cap κ id ∅]
  refine congrArg (PMF.bind _) (funext fun o => ?_)
  have hdo := handle_plain_deliverOpen scheme cap κ id ∅
    { cap := cap κ, com := Function.update (fun _ => none) id (some cd),
      openMsg := Function.update (fun _ => none) [id] (some o) } cd.1 o
    (Or.inr (by simp))
  uc_norm [hdo, handle_plain_queryOpen scheme cap κ id ∅ (Finset.notMem_empty 1)]
  refine congrArg (PMF.bind _) (funext fun res => ?_)
  rcases res with _ | (_ | _) <;> cases b <;> simp

/-- In the real world with `C = {1}` and `dummyAdversary`, running `corruptReceiverEnv scheme id b`
when `id < cap kappa` produces `scheme.acceptGame kappa id b`. -/
public theorem eval_exec_real_corruptReceiverEnv {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ)
    {κ id : ℕ} (hid : id < cap κ) (b : Bool) (z : List Bool) :
    (exec (scheme.toProtocol cap) (dummyAdversary 2 _ _) {1}
      (corruptReceiverEnv scheme id b) κ z).eval = scheme.acceptGame κ id b := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hinit : (corruptRouter ({1} : Finset (Fin 2)) (scheme.toProtocol cap κ {1})).init =
      pure (plainState scheme cap κ {1} { cap := cap κ } { cap := cap κ }) := rfl
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptReceiverEnv,
    PlainHComScheme.acceptGame, hinit,
    handle_plain_commit scheme cap κ id {1} h0 hid b,
    handle_plain_readCommit scheme cap κ id {1},
    handle_plain_openLin scheme cap κ id {1} h0,
    handle_plain_readOpen scheme cap κ id {1}]

/-- Common closed probabilistic program matching both ideal `C = {1}` corrupted-receiver execution
and real `C = {0}` corrupted-committer execution. -/
@[expose] public def simulatedTranscriptGame {CommitMsg Decom OpenMsg : Type}
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (S₁ : HComSim CommitMsg OpenMsg)
    (cap : ℕ → ℕ) (b : Bool) (κ id : ℕ) : ProbComp Bool := do
  let ((r₁, st₁), (recDel₁, ab₁)) ← simHComCommit S₁ κ id
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let r₂ ← simHComOpen S₁ cap b κ id st₁ recDel₁ ab₁
    match r₂ with
    | .inr (.openMsg (some o)) =>
      let res ← scheme.verifyLin κ [id] [c] o
      return decide (res = some b)
    | _ => return false
  | _ => return false

private def fHComExecState {AdvQ AdvR : Type} (cap : ℕ → ℕ)
    (S : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (st : (S κ C).State) (s : HComState) :
    (execMachine (fHCom 0 cap).toProtocol S κ C).State := (st, s)

private def execReplyInr {AdvQ AdvR : Type} (q : AdvQ) (r : AdvR) :
    execSpec 2 HComInput HComOutput AdvQ AdvR (Sum.inr q) := r

private theorem init_execMachine_fHCom {AdvQ AdvR : Type} (cap : ℕ → ℕ)
    (S : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine (fHCom 0 cap).toProtocol S κ C).init =
      (fun sA => fHComExecState cap S κ C sA { cap := cap κ }) <$> (S κ C).init := by
  simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, fHCom,
    IdealFunctionality.toProtocol, fHComExecState, pure_bind, bind_pure_comp]

private theorem handle_execMachine_fHCom_commit {AdvQ AdvR : Type} (cap : ℕ → ℕ)
    (S₁ : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    {κ id : ℕ} (hid : id < cap κ) (b : Bool) (st₀ : (S₁ κ {1}).State) :
    ((execMachine (fHCom 0 cap).toProtocol S₁ κ {1}).handle (Sum.inl (0, .commit id b))).run
      (fHComExecState cap S₁ κ {1} st₀ { cap := cap κ }) =
      pure (none, fHComExecState cap S₁ κ {1} st₀
        (hcomPreOpenState (cap κ) id b false false)) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [execMachine_handle_inl_of_notMem _ _ _ _ h0]
  simp [fHCom, IdealFunctionality.toProtocol, HComState.stepInput, HComState.stepSender,
    hcomPreOpenState, fHComExecState, StateT.run, hid]

private theorem handle_execMachine_fHCom_openLin {AdvQ AdvR : Type} (cap : ℕ → ℕ)
    (S₁ : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (κ id : ℕ) (b recDel₁ ab₁ : Bool) (st₁ : (S₁ κ {1}).State) :
    ((execMachine (fHCom 0 cap).toProtocol S₁ κ {1}).handle (Sum.inl (0, .openLin [id]))).run
      (fHComExecState cap S₁ κ {1} st₁ (hcomPreOpenState (cap κ) id b recDel₁ ab₁)) =
      pure (none, fHComExecState cap S₁ κ {1} st₁
        (hcomOpenedState (cap κ) id b recDel₁ ab₁)) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [execMachine_handle_inl_of_notMem _ _ _ _ h0]
  simp [fHCom, IdealFunctionality.toProtocol, HComState.stepInput, HComState.stepSender,
    HComState.allCommitted, xorBits, hcomPreOpenState, hcomOpenedState, fHComExecState,
    StateT.run]

private def hcomViewState (id : ℕ) (st : Bool × Bool) : (hcomPreOpenView id).State := st
private def hcomViewVal (id : ℕ) (s : (hcomPreOpenView id).State) : Bool × Bool := s

private theorem handle_execMachine_fHCom_committed_inr {AdvQ AdvR : Type} (cap : ℕ → ℕ)
    (S₁ : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (κ id : ℕ) (b : Bool) (q : AdvQ) (st₀ : (S₁ κ {1}).State) (st : Bool × Bool) :
    ((execMachine (fHCom 0 cap).toProtocol S₁ κ {1}).handle (Sum.inr q)).run
      (fHComExecState cap S₁ κ {1} st₀ (hcomPreOpenState (cap κ) id b st.1 st.2)) =
      (fun x : (AdvR × (S₁ κ {1}).State) × (hcomPreOpenView id).State =>
        (execReplyInr q x.1.1, fHComExecState cap S₁ κ {1} x.1.2
          (hcomPreOpenState (cap κ) id b (hcomViewVal id x.2).1 (hcomViewVal id x.2).2))) <$>
        (hcomPreOpenView id).runFrom (((S₁ κ {1}).handle q).run st₀) (hcomViewState id st) := by
  let P := corruptRouter ({1} : Finset (Fin 2)) ((fHCom 0 cap).toProtocol κ {1})
  let g : (netSpec AdvQ AdvR q × (S₁ κ {1}).State) × P.State →
      (execSpec 2 HComInput HComOutput AdvQ AdvR (Sum.inr q)) ×
        (execMachine (fHCom 0 cap).toProtocol S₁ κ {1}).State :=
    fun x => (execReplyInr q x.1.1, fHComExecState cap S₁ κ {1} x.1.2 x.2)
  let h : (hcomPreOpenView id).State → P.State :=
    fun st' => hcomPreOpenState (cap κ) id b (hcomViewVal id st').1 (hcomViewVal id st').2
  let prog := (hcomPreOpenView id).runFrom (((S₁ κ {1}).handle q).run st₀) (hcomViewState id st)
  have h1 : ((execMachine (fHCom 0 cap).toProtocol S₁ κ {1}).handle (Sum.inr q)).run
      (fHComExecState cap S₁ κ {1} st₀ (hcomPreOpenState (cap κ) id b st.1 st.2)) =
      g <$> P.runFrom (liftNet (((S₁ κ {1}).handle q).run st₀))
        (hcomPreOpenState (cap κ) id b st.1 st.2) :=
    execMachine_handle_inr (fHCom 0 cap).toProtocol S₁ κ {1} q
      (fHComExecState cap S₁ κ {1} st₀ (hcomPreOpenState (cap κ) id b st.1 st.2))
  have h2 : P.runFrom (liftNet (((S₁ κ {1}).handle q).run st₀))
      (hcomPreOpenState (cap κ) id b st.1 st.2) =
      Prod.map _root_.id h <$> prog :=
    runFrom_fHCom_committed cap κ id b (((S₁ κ {1}).handle q).run st₀) st
  exact h1.trans ((congrArg (g <$> ·) h2).trans (Functor.map_map (Prod.map _root_.id h) g prog))

/-- Ideal-world `C = {1}` execution of `corruptReceiverEnv` against `fHCom 0 cap` equals
`simulatedTranscriptGame` whenever `id < cap kappa`. -/
public theorem exec_fHCom_corruptReceiverEnv_eq {CommitMsg Decom OpenMsg : Type}
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (S₁ : HComSim CommitMsg OpenMsg)
    (cap : ℕ → ℕ) {κ id : ℕ} (hid : id < cap κ) (b : Bool) (z : List Bool) :
    exec (fHCom 0 cap).toProtocol S₁ {1} (corruptReceiverEnv scheme id b) κ z =
      simulatedTranscriptGame scheme S₁ cap b κ id := by
  uc_norm [exec, Machine.run, Machine.link, init_execMachine_fHCom cap S₁,
    simulatedTranscriptGame, simHComCommit, simHComOpen]
  refine bind_congr (m := ProbComp) fun st₀ => ?_
  uc_norm [corruptReceiverEnv, handle_execMachine_fHCom_commit cap S₁ hid]
  rw [handle_execMachine_fHCom_committed_inr cap S₁ κ id b (.inr (.readCommit id)) st₀
    (false, false)]
  uc_norm [hcomViewVal, hcomViewState, Machine.closeProgram_map, bind_map_left]
  refine bind_congr (m := ProbComp) fun x => ?_
  rcases x with ⟨⟨r₁, st₁⟩, recDel₁, ab₁⟩
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩
  · rfl
  · rfl
  · uc_norm [execReplyInr, handle_execMachine_fHCom_openLin cap S₁]
    uc_norm! [fHComExecState, execMachine_handle_inr]
    refine bind_congr fun ⟨⟨r₂, st₂⟩, sP⟩ => ?_
    rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try rfl
    uc_norm [bind_pure_comp]
  · rfl
  · rfl

/-- Real-world `C = {0}` execution of `corruptCommitterEnv` against `scheme.toProtocol cap` with
`dummyAdversary` equals `simulatedTranscriptGame` whenever `id < cap kappa`. -/
public theorem exec_real_corruptCommitterEnv_eq {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (S₁ : HComSim CommitMsg OpenMsg)
    (cap : ℕ → ℕ) {κ id : ℕ} (hid : id < cap κ) (b : Bool) (z : List Bool) :
    exec (scheme.toProtocol cap) (dummyAdversary 2 _ _) {0}
      (corruptCommitterEnv S₁ cap b id) κ z =
      simulatedTranscriptGame scheme S₁ cap b κ id := by
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hinit : (corruptRouter ({0} : Finset (Fin 2)) (scheme.toProtocol cap κ {0})).init =
      pure (plainState scheme cap κ {0} { cap := cap κ } { cap := cap κ }) := rfl
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptCommitterEnv,
    corruptCommitterPrefix, simulatedTranscriptGame, hinit]
  refine bind_congr fun ⟨⟨r₁, st₁⟩, recDel₁, ab₁⟩ => ?_
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> try rfl
  uc_norm [handle_plain_deliverCommit scheme cap κ id {0} hid _ c (Or.inl (by decide)),
    corruptCommitterSuffix, handle_plain_queryCommit scheme cap κ id {0} h1, ↓reduceIte]
  refine bind_congr (m := ProbComp) fun r₂ => ?_
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try rfl
  uc_norm [handle_plain_deliverOpen scheme cap κ id {0} _ c o (Or.inl (by decide))]
  refine bind_congr (m := ProbComp) fun res => ?_
  uc_norm [handle_plain_queryOpen scheme cap κ id {0} h1]
  rcases res with _ | (_ | _) <;> cases b <;> simp

/-- **Plain-Model Man-in-the-Middle Equivocation Identity:** the real `C = {0}` execution of
`corruptCommitterEnv S1 cap b id` with `dummyAdversary` equals the ideal `C = {1}` execution of
`corruptReceiverEnv scheme id b` with simulator `S1` whenever `id < cap kappa`. -/
public theorem exec_real_corruptCommitterEnv_eq_exec_fcom {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (S₁ : HComSim CommitMsg OpenMsg)
    (cap : ℕ → ℕ) {κ id : ℕ} (hid : id < cap κ) (b : Bool) (z₁ z₂ : List Bool) :
    exec (scheme.toProtocol cap) (dummyAdversary 2 _ _) {0}
      (corruptCommitterEnv S₁ cap b id) κ z₁ =
      exec (fHCom 0 cap).toProtocol S₁ {1} (corruptReceiverEnv scheme id b) κ z₂ := by
  rw [exec_real_corruptCommitterEnv_eq scheme S₁ cap hid b z₁,
    exec_fHCom_corruptReceiverEnv_eq scheme S₁ cap hid b z₂]

/-! ### Ideal-world binding invariant for `fHCom 0 cap` -/

private def hcomSound (s : HComState) : Prop :=
  (∀ j, s.comDelivered j = true → (s.bits j).isSome = true) ∧
  (∀ id v, s.opened [id] = some v → s.bits id = some v)

private def hcomBitsMono (s s' : HComState) : Prop :=
  ∀ j b, s.bits j = some b → s'.bits j = some b

private def HComStepRel (s s' : HComState) : Prop :=
  (hcomSound s → hcomSound s') ∧ hcomBitsMono s s'

private theorem hcom_stepSender_rel (x : HComInput) (s : HComState) :
    HComStepRel s (s.stepSender x).2 := by
  cases x with
  | commit cid cb =>
    dsimp only [HComState.stepSender]
    split_ifs with h
    · have hnone : s.bits cid = none :=
        Option.isNone_iff_eq_none.mp (Bool.and_eq_true _ _ |>.mp h).2
      dsimp only
      refine ⟨fun ⟨hc, ho⟩ => ⟨fun j hj => ?_, fun id v hv => ?_⟩, fun j b hj => ?_⟩
      · by_cases hje : j = cid
        · subst hje
          simp
        · simpa [Function.update_of_ne hje] using hc j hj
      · exact update_option_mono hnone (ho id v hv)
      · exact update_option_mono hnone hj
    · exact ⟨id, fun _ _ h => h⟩
  | openLin ids =>
    dsimp only [HComState.stepSender]
    split_ifs with hall
    · dsimp only
      refine ⟨fun ⟨hc, ho⟩ => ⟨hc, fun id v hv => ?_⟩, fun _ _ h => h⟩
      by_cases hid : ids = [id]
      · subst hid
        simp only [Function.update_self, Option.some.injEq] at hv
        have hs := (List.all_eq_true.mp hall) id List.mem_cons_self
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
        simp only [xorBits, List.foldl_cons, List.foldl_nil, hb, Option.getD_some,
          Bool.false_xor] at hv
        exact hv ▸ hb
      · simp only [Function.update_of_ne (Ne.symm hid)] at hv
        exact ho id v hv
    · exact ⟨id, fun _ _ h => h⟩
  | queryCommit _ | queryOpen _ => exact ⟨id, fun _ _ h => h⟩

private theorem hcom_stepBackdoor_rel (q : HComBackdoor) (s : HComState) :
    HComStepRel s (s.stepBackdoor q).2 := by
  cases q with
  | queryCommit _ | queryOpen _ | abort => exact ⟨id, fun _ _ h => h⟩
  | deliverCommit cid =>
    dsimp only [HComState.stepBackdoor]
    split_ifs with h
    · have hsome : (s.bits cid).isSome = true := (Bool.and_eq_true _ _ |>.mp h).2
      dsimp only
      refine ⟨fun ⟨hc, ho⟩ => ⟨fun j hj => ?_, ho⟩, fun _ _ hb => hb⟩
      by_cases hje : j = cid
      · subst hje
        exact hsome
      · simp only [Function.update_of_ne hje] at hj
        exact hc j hj
    · exact ⟨id, fun _ _ h => h⟩
  | deliverOpen _ =>
    dsimp only [HComState.stepBackdoor]
    split_ifs <;> exact ⟨id, fun _ _ h => h⟩

private theorem hcom_single_step_rel (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q₀ : (Fin 2 × HComInput) ⊕ HComBackdoor) (s : HComState)
    (r : protocolSpec 2 HComInput HComOutput HComBackdoor (Option HComOutput) q₀ × HComState)
    (hr : r ∈ (Machine.closeEval ((((fHCom 0 cap).toProtocol κ C).handle q₀).run s)).support) :
    HComStepRel s r.2 := by
  cases q₀ with
  | inl ix =>
    rcases ix with ⟨i, x⟩
    change r ∈ (Machine.closeEval (pure (s.stepInput 0 i x))).support at hr
    rw [Machine.closeEval_pure] at hr
    supp_cases hr
    dsimp only [HComState.stepInput]
    split_ifs
    · exact hcom_stepSender_rel x s
    · cases x <;> exact ⟨id, fun _ _ h => h⟩
  | inr bq =>
    change r ∈ (Machine.closeEval (pure (s.stepBackdoor bq))).support at hr
    rw [Machine.closeEval_pure] at hr
    supp_cases hr
    exact hcom_stepBackdoor_rel bq s

private theorem execMachine_fHCom_rel {AdvQ AdvR α : Type} (cap : ℕ → ℕ)
    (S₀ : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 HComInput HComOutput AdvQ AdvR) α)
    (st₀ : (execMachine (fHCom 0 cap).toProtocol S₀ κ C).State) {a : α}
    {st₁ : (execMachine (fHCom 0 cap).toProtocol S₀ κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol S₀ κ C).runFrom prog st₀)).support) :
    HComStepRel st₀.2 st₁.2 :=
  execMachine_invariant_of_mem_support_runFrom (fHCom 0 cap).toProtocol S₀ κ C HComStepRel
    (fun _ => ⟨id, fun _ _ h => h⟩)
    (fun h1 h2 => ⟨h2.1 ∘ h1.1, fun j b hb => h2.2 j b (h1.2 j b hb)⟩)
    (hcom_single_step_rel cap κ C) prog st₀ hx

private theorem execMachine_fHCom_sound_of_init {AdvQ AdvR α : Type} (cap : ℕ → ℕ)
    (S₀ : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 HComInput HComOutput AdvQ AdvR) α)
    {a : α} {st₁ : (execMachine (fHCom 0 cap).toProtocol S₀ κ C).State}
    (hx : (a, st₁) ∈
      ((execMachine (fHCom 0 cap).toProtocol S₀ κ C).init >>= fun st₀ =>
        Machine.closeProgram
          ((execMachine (fHCom 0 cap).toProtocol S₀ κ C).runFrom prog st₀)).eval.support) :
    hcomSound st₁.2 := by
  rw [ProbComp.eval_bind] at hx
  supp_cases hx with ⟨st₀, hst₀, hx'⟩
  rw [init_execMachine_fHCom, ProbComp.eval_map] at hst₀
  supp_cases hst₀ with ⟨_, _, rfl⟩
  have hrel := execMachine_fHCom_rel cap S₀ κ C prog _ hx'
  exact hrel.1 ⟨fun _ h => absurd h Bool.false_ne_true, fun _ _ h => by
    simp [fHComExecState] at h⟩

private theorem queryOpen_not_eq_of_locked (s : HComState) (id : ℕ) (bStar : Bool)
    (hsnd : hcomSound s) (hbit : s.bits id = some bStar) :
    (s.stepReceiver (.queryOpen [id])).1 ≠ some (.openedLin [id] (!bStar)) := by
  dsimp only [HComState.stepReceiver]
  split_ifs
  · cases ho : s.opened [id] with
    | none => simp
    | some v =>
      have hv : v = bStar := by
        have h := hsnd.2 id v ho
        rw [hbit] at h
        exact Option.some.inj h.symm
      subst hv
      cases v <;> simp
  · simp
  · simp

private theorem handle_execMachine_fHCom_query_one {AdvQ AdvR : Type} (cap : ℕ → ℕ)
    (S₀ : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (κ : ℕ) (st : (S₀ κ {0}).State) (s : HComState) (x : HComInput) :
    ((execMachine (fHCom 0 cap).toProtocol S₀ κ {0}).handle (Sum.inl (1, x))).run
      (fHComExecState cap S₀ κ {0} st s) =
      pure ((s.stepReceiver x).1, fHComExecState cap S₀ κ {0} st s) := by
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  rw [execMachine_handle_inl_of_notMem _ _ _ _ h1]
  simp only [fHCom, IdealFunctionality.toProtocol, HComState.stepInput, fHComExecState, StateT.run]
  cases x <;> rfl

private theorem deliverOpen_queryOpen_locked_false {CommitMsg OpenMsg : Type}
    (S₀ : HComSim CommitMsg OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ) (bStar : Bool)
    (stS₀ : (S₀ κ {0}).State) (s : HComState) (o : OpenMsg)
    (hsnd : hcomSound s) (hbit : s.bits id = some bStar)
    {res : Bool} {stf : (execMachine (fHCom 0 cap).toProtocol S₀ κ {0}).State}
    (hres' : (res, stf) ∈ (Machine.closeProgram
      ((execMachine (fHCom 0 cap).toProtocol S₀ κ {0}).runFrom
        (do
          let _ ← queryAdv (.inr (.deliverOpen [id] o))
          let out ← queryParty 1 (.queryOpen [id])
          return decide (out = some (.openedLin [id] (!bStar))))
        (fHComExecState cap S₀ κ {0} stS₀ s))).eval.support) :
    res = false := by
  let M₀ := execMachine (fHCom 0 cap).toProtocol S₀ κ {0}
  rw [Machine.runFrom_bind, Machine.closeProgram_bind, ProbComp.eval_bind] at hres'
  supp_cases hres' with ⟨⟨_, ⟨stA, stP⟩⟩, hmid, htail⟩
  have hrel : HComStepRel s stP := execMachine_fHCom_rel cap S₀ κ {0} _ _ hmid
  have htail' : (res, stf) ∈ (Machine.closeProgram (M₀.runFrom
      (ProbOracleComp.query (Sum.inl (1, .queryOpen [id])) >>= fun out =>
        pure (decide (out = some (.openedLin [id] (!bStar)))))
      (fHComExecState cap S₀ κ {0} stA stP))).eval.support := htail
  rw [Machine.runFrom_bind, Machine.runFrom_query,
    handle_execMachine_fHCom_query_one cap S₀ κ stA stP (.queryOpen [id]),
    pure_bind, Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure] at htail'
  simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at htail'
  rw [htail'.1]
  exact decide_eq_false (queryOpen_not_eq_of_locked stP id bStar (hrel.1 hsnd)
    (hrel.2 id bStar hbit))

private theorem eval_corruptCommitterSuffix_locked_not {CommitMsg OpenMsg : Type}
    (S₁ S₀ : HComSim CommitMsg OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ) (bStar : Bool)
    (st₁ : (S₁ κ {1}).State) (recDel₁ ab₁ : Bool) (stS₀ : (S₀ κ {0}).State)
    (s : HComState) (hsnd : hcomSound s) (hbit : s.bits id = some bStar) :
    (Prod.fst <$> Machine.closeProgram
      ((execMachine (fHCom 0 cap).toProtocol S₀ κ {0}).runFrom
        (corruptCommitterSuffix S₁ cap (!bStar) κ id (some (st₁, recDel₁, ab₁)))
        (fHComExecState cap S₀ κ {0} stS₀ s))).eval = PMF.pure false := by
  uc_norm [corruptCommitterSuffix, handle_execMachine_fHCom_query_one cap S₀]
  by_cases hrc : (s.stepReceiver (.queryCommit id)).1 = some (.committed id)
  · simp only [hrc, ↓reduceIte]
    rw [← ProbComp.eval_map, ProbComp.eval_map, Probability.PMF.map_eq_pure_iff]
    rintro ⟨res, stf⟩ hres
    rw [Machine.runFrom_bind, Machine.closeProgram_bind, ProbComp.eval_bind] at hres
    supp_cases hres with ⟨⟨r₂, stm₀⟩, hmid0, hres'⟩
    rw [Machine.runFrom_sample, Machine.closeProgram_map, Machine.closeProgram_sample,
      ProbComp.eval_map] at hmid0
    supp_cases hmid0 with ⟨r₂', _, hr2⟩
    rcases hr2 with ⟨rfl, rfl⟩
    have hpure (st) (h : (res, stf) ∈ (Machine.closeProgram
        ((execMachine (fHCom 0 cap).toProtocol S₀ κ {0}).runFrom (pure false) st)).eval.support) :
        res = false :=
      (by simpa only [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure,
        PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] using h : res = false ∧ _).1
    rcases r₂' with _ | ⟨_ | (_ | o) | _⟩
    · exact hpure _ hres'
    · exact hpure _ hres'
    · exact hpure _ hres'
    · exact deliverOpen_queryOpen_locked_false S₀ cap κ id bStar stS₀ s o hsnd hbit hres'
    · exact hpure _ hres'
  · simp only [hrc, ↓reduceIte, Machine.runFrom_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, PMF.pure_map]

private theorem succProbability_corruptCommitterSuffix_add_le_one {CommitMsg OpenMsg : Type}
    (S₁ S₀ : HComSim CommitMsg OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ)
    (x : Option ((S₁ κ {1}).State × Bool × Bool) ×
      (execMachine (fHCom 0 cap).toProtocol S₀ κ {0}).State)
    (hsnd : hcomSound x.2.2) :
    Game.succProbability (Prod.fst <$> Machine.closeProgram
      ((execMachine (fHCom 0 cap).toProtocol S₀ κ {0}).runFrom
        (corruptCommitterSuffix S₁ cap false κ id x.1) x.2)).eval +
    Game.succProbability (Prod.fst <$> Machine.closeProgram
      ((execMachine (fHCom 0 cap).toProtocol S₀ κ {0}).runFrom
        (corruptCommitterSuffix S₁ cap true κ id x.1) x.2)).eval ≤ 1 := by
  rcases x with ⟨_ | ⟨st₁, recDel₁, ab₁⟩, st⟩
  · simp [corruptCommitterSuffix, Game.succProbability_pure_false]
  · obtain ⟨stS₀, sP, rfl⟩ : ∃ stS₀ sP, st = fHComExecState cap S₀ κ {0} stS₀ sP :=
      ⟨st.1, st.2, rfl⟩
    dsimp only [fHComExecState] at hsnd
    cases hbit : sP.bits id with
    | none =>
      have hcd : sP.comDelivered id = false := by
        cases h : sP.comDelivered id
        · rfl
        · exact absurd (hsnd.1 id h) (by rw [hbit]; simp)
      have hne : (sP.stepReceiver (.queryCommit id)).1 ≠ some (.committed id) := by
        dsimp only [HComState.stepReceiver]
        simp only [hcd, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp
      have hf (b : Bool) : (Prod.fst <$> Machine.closeProgram
          ((execMachine (fHCom 0 cap).toProtocol S₀ κ {0}).runFrom
            (corruptCommitterSuffix S₁ cap b κ id (some (st₁, recDel₁, ab₁)))
            (fHComExecState cap S₀ κ {0} stS₀ sP))).eval = PMF.pure false := by
        uc_norm [corruptCommitterSuffix, handle_execMachine_fHCom_query_one cap S₀, hne,
          Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]
        simp only [↓reduceIte, Machine.runFrom_pure, Machine.closeProgram_pure,
          ProbComp.eval_pure, PMF.pure_map]
      rw [hf false, hf true, Game.succProbability_pure_false]
      norm_num
    | some bStar =>
      have h := eval_corruptCommitterSuffix_locked_not S₁ S₀ cap κ id bStar st₁ recDel₁ ab₁
        stS₀ sP hsnd hbit
      cases bStar <;> simp only [Bool.not_false, Bool.not_true] at h <;>
        rw [h, Game.succProbability_pure_false] <;> simp [Game.succProbability_le_one]

/-- **Ideal-World Binding Inequality for `fHCom 0 cap`:** for every simulator `S0` (`C = {0}`) and
every simulator `S1` (`C = {1}`), the ideal success probabilities of `corruptCommitterEnv` on
`false` and `true` sum to at most `1`. -/
public theorem succProbability_exec_fHCom_corruptCommitterEnv {CommitMsg OpenMsg : Type}
    (S₁ S₀ : HComSim CommitMsg OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ) (z₁ z₂ : List Bool) :
    Game.succProbability (exec (fHCom 0 cap).toProtocol S₀ {0}
      (corruptCommitterEnv S₁ cap false id) κ z₁).eval +
    Game.succProbability (exec (fHCom 0 cap).toProtocol S₀ {0}
      (corruptCommitterEnv S₁ cap true id) κ z₂).eval ≤ 1 := by
  let M₀ := execMachine (fHCom 0 cap).toProtocol S₀ κ {0}
  let preDist : PMF (Option ((S₁ κ {1}).State × Bool × Bool) × M₀.State) :=
    (M₀.init >>= fun s₀ =>
      Machine.closeProgram (M₀.runFrom (corruptCommitterPrefix S₁ κ id) s₀)).eval
  let sufDist (b : Bool) (x : Option ((S₁ κ {1}).State × Bool × Bool) × M₀.State) : PMF Bool :=
    (Prod.fst <$>
      Machine.closeProgram (M₀.runFrom (corruptCommitterSuffix S₁ cap b κ id x.1) x.2)).eval
  have hexec (b : Bool) (z : List Bool) :
      (exec (fHCom 0 cap).toProtocol S₀ {0} (corruptCommitterEnv S₁ cap b id) κ z).eval =
        preDist.bind (sufDist b) := by
    uc_norm [exec, Machine.run, Machine.link, corruptCommitterEnv, preDist, sufDist, M₀]
  have hsum (b : Bool) : Summable (fun x => (preDist x).toReal * (sufDist b x true).toReal) :=
    Probability.PMF.summable_toReal_mul_of_abs_le preDist (f := fun x => (sufDist b x true).toReal)
      (C := 1) fun x _ => by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        simpa [Game.coe_succProbability] using
          NNReal.coe_le_coe.mpr (Game.succProbability_le_one (sufDist b x))
  have hle (x) (hx : x ∈ preDist.support) :
      (sufDist false x true).toReal + (sufDist true x true).toReal ≤ 1 := by
    have hsnd : hcomSound x.2.2 := execMachine_fHCom_sound_of_init cap S₀ κ {0}
      (corruptCommitterPrefix S₁ κ id) hx
    simpa only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability, sufDist, M₀] using
      NNReal.coe_le_coe.mpr
        (succProbability_corruptCommitterSuffix_add_le_one S₁ S₀ cap κ id x hsnd)
  rw [hexec false z₁, hexec true z₂, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability,
    Probability.PMF.bind_apply_toReal_tsum, ← (hsum false).tsum_add (hsum true)]
  refine (tsum_congr fun x => (mul_add _ _ _).symm).trans_le ?_
  exact Probability.PMF.tsum_toReal_mul_le_of_support preDist
    (by simpa only [mul_add] using (hsum false).add (hsum true))
    fun x hx => hle x hx

/-! ### Quantitative trade-offs and plain-model UC impossibility -/

private theorem acceptProb_le_ideal_add_advantage {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (S₁ S₀ : HComSim CommitMsg OpenMsg)
    (cap : ℕ → ℕ) {κ id : ℕ} (hid : id < cap κ) (b : Bool) (z₁ z₀ : List Bool) :
    scheme.acceptProb κ id b ≤
      Game.succProbability (exec (fHCom 0 cap).toProtocol S₀ {0}
        (corruptCommitterEnv S₁ cap b id) κ z₀).eval +
      advantage (scheme.toProtocol cap) (fHCom 0 cap).toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (corruptReceiverEnv scheme id b) κ z₁ +
      advantage (scheme.toProtocol cap) (fHCom 0 cap).toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (corruptCommitterEnv S₁ cap b id) κ z₀ := by
  simp only [PlainHComScheme.acceptProb,
    ← eval_exec_real_corruptReceiverEnv scheme cap hid b z₁, advantage]
  rw [exec_real_corruptCommitterEnv_eq_exec_fcom scheme S₁ cap hid b z₀ z₁, add_right_comm]
  refine (Game.succProbability_le_add_of_advantage_le
    (g₁ := (exec (fHCom 0 cap).toProtocol S₁ {1} (corruptReceiverEnv scheme id b) κ z₁).eval)
    le_rfl).trans ?_
  exact add_le_add (Game.succProbability_le_add_of_advantage_le le_rfl) le_rfl

/-- **Quantitative Trade-Off for `fHCom 0 cap`** (adapted from [CanettiFischlin2001], Theorem 6):
for every `scheme`, every `S1` (`C = {1}`), every `S0` (`C = {0}`), and every slot
`id < cap kappa`, the honest single-slot acceptance probabilities on `false` and `true` sum to at
most `1` plus the four dummy-adversary distinguishing advantages. -/
public theorem acceptProb_add_le_one_add_advantage {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (S₁ S₀ : HComSim CommitMsg OpenMsg)
    (cap : ℕ → ℕ) {κ id : ℕ} (hid : id < cap κ) (z : List Bool) :
    scheme.acceptProb κ id false + scheme.acceptProb κ id true ≤
      1 +
      advantage (scheme.toProtocol cap) (fHCom 0 cap).toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (corruptReceiverEnv scheme id false) κ z +
      advantage (scheme.toProtocol cap) (fHCom 0 cap).toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (corruptReceiverEnv scheme id true) κ z +
      advantage (scheme.toProtocol cap) (fHCom 0 cap).toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (corruptCommitterEnv S₁ cap false id) κ z +
      advantage (scheme.toProtocol cap) (fHCom 0 cap).toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (corruptCommitterEnv S₁ cap true id) κ z := by
  have hfalse := acceptProb_le_ideal_add_advantage scheme S₁ S₀ cap hid false z z
  have htrue := acceptProb_le_ideal_add_advantage scheme S₁ S₀ cap hid true z z
  have hideal := succProbability_exec_fHCom_corruptCommitterEnv S₁ S₀ cap κ id z z
  rw [← NNReal.coe_le_coe] at hfalse htrue hideal ⊢
  push_cast at hfalse htrue hideal ⊢
  linarith

/-- **Concrete `Game.IndistinguishableWithin` Lower Bound for `fHCom 0 cap`** at a single
`(kappa, id)` with `id < cap kappa`. -/
public theorem acceptProb_add_le_of_indistinguishableWithin {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainHComScheme CommitMsg Decom OpenMsg} {S₁ S₀ : HComSim CommitMsg OpenMsg}
    {cap : ℕ → ℕ} {κ id pV tS : ℕ} (hid : id < cap κ) (z : List Bool)
    (hV : ∀ c o, (scheme.verifyLin κ [id] [c] o).IsQueryBounded pV)
    (hS : (S₁ κ {1}).IsBounded tS) {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput (PlainHComNetQ CommitMsg OpenMsg))
        (RoutedNetR HComOutput (PlainHComNetR CommitMsg OpenMsg))) κ' =>
        (exec (scheme.toProtocol cap) (dummyAdversary 2 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec (fHCom 0 cap).toProtocol S₁ {1} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₁)
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput (PlainHComNetQ CommitMsg OpenMsg))
        (RoutedNetR HComOutput (PlainHComNetR CommitMsg OpenMsg))) κ' =>
        (exec (scheme.toProtocol cap) (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec (fHCom 0 cap).toProtocol S₀ {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₀) :
    scheme.acceptProb κ id false + scheme.acceptProb κ id true ≤
      1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4) := by
  have htr := acceptProb_add_le_one_add_advantage scheme S₁ S₀ cap hid z
  have hrF := h1 κ (pV + 4) _ (isQueryBounded_corruptReceiverEnv hV false z)
  have hrT := h1 κ (pV + 4) _ (isQueryBounded_corruptReceiverEnv hV true z)
  have hcF := h0 κ (3 * tS + 4) (corruptCommitterEnv S₁ cap false id)
    (isQueryBounded_corruptCommitterEnv hS false z)
  have hcT := h0 κ (3 * tS + 4) (corruptCommitterEnv S₁ cap true id)
    (isQueryBounded_corruptCommitterEnv hS true z)
  calc
    scheme.acceptProb κ id false + scheme.acceptProb κ id true ≤
        1 + ε₁ κ (pV + 4) + ε₁ κ (pV + 4) + ε₀ κ (3 * tS + 4) + ε₀ κ (3 * tS + 4) :=
      htr.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hrF) hrT) hcF) hcT)
    _ = 1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4) := by ring

/-- **Concrete Impossibility against the Dummy Adversary** for `fHCom 0 cap` at slot
`id < cap kappa`. -/
public theorem not_emulatesDummyWithin_fHCom {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainHComScheme CommitMsg Decom OpenMsg} {cap : ℕ → ℕ} {κ id : ℕ}
    (hid : id < cap κ) {pV : Polynomial ℕ}
    (hV : ∀ κ' c o, (scheme.verifyLin κ' [id] [c] o).IsQueryBounded (pV.eval κ'))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0)
    (hgap : 1 + 2 * ε (pV + 4) κ + 2 * ε (3 * pD + 4) κ <
      scheme.acceptProb κ id false + scheme.acceptProb κ id true) :
    ¬ EmulatesDummyWithin (scheme.toProtocol cap) (fHCom 0 cap).toProtocol pD ε := by
  rintro ⟨S, hS_poly, hadv⟩
  refine not_lt_of_ge ?_ hgap
  grw [acceptProb_add_le_one_add_advantage scheme S S cap hid [],
    hadv {1} _ _ (corruptReceiverEnv_polyBounded hV false) κ [],
    hadv {1} _ _ (corruptReceiverEnv_polyBounded hV true) κ [],
    hadv {0} _ _ (corruptCommitterEnv_polyBounded (fun κ' => hS_poly κ' {1}) false) κ [],
    hadv {0} _ _ (corruptCommitterEnv_polyBounded (fun κ' => hS_poly κ' {1}) true) κ []]
  exact le_of_eq (by ring)

/-- **Concrete Impossibility of UC `fHCom 0 cap` (`RealizesWithin`)** at slot `id < cap kappa`. -/
public theorem not_realizesWithin_fHCom {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainHComScheme CommitMsg Decom OpenMsg} {cap : ℕ → ℕ} {κ id : ℕ}
    (hid : id < cap κ) {pV : Polynomial ℕ}
    (hV : ∀ κ' c o, (scheme.verifyLin κ' [id] [c] o).IsQueryBounded (pV.eval κ'))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      1 + 2 * ε 1 (pV + 4) κ + 2 * ε 1 (3 * pD + 4) κ <
        scheme.acceptProb κ id false + scheme.acceptProb κ id true) :
    ¬ RealizesWithin (scheme.toProtocol cap) (fHCom 0 cap) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨hg, hd⟩ =>
    not_emulatesDummyWithin_fHCom hid hV pD (ε 1) (hgap pD hg) hd

/-- **Asymptotic Plain-Model Impossibility for `fHCom 0 cap`** (adapted from
[CanettiFischlin2001], Theorem 6): no `PlainHComScheme` with polynomial-call-bounded verification
at slot `id` (eventually `id < cap kappa`) and acceptance probabilities eventually summing to at
least `1 + c` (`c > 0`) UC-realizes `fHCom 0 cap`. -/
public theorem not_realizes_fHCom {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainHComScheme CommitMsg Decom OpenMsg} {cap : ℕ → ℕ} {id : ℕ}
    (hcap : ∀ᶠ κ in Filter.atTop, id < cap κ) {pV : Polynomial ℕ}
    (hV : ∀ κ c o, (scheme.verifyLin κ [id] [c] o).IsQueryBounded (pV.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      1 + c ≤ scheme.acceptProb κ id false + scheme.acceptProb κ id true) :
    ¬ Realizes (scheme.toProtocol cap) (fHCom 0 cap) := by
  intro hreal
  obtain ⟨S, pD, hS_poly, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (pV + 4)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (3 * pD + 4)
  have ht : Filter.Tendsto (fun κ => 2 * ε₁ κ + 2 * ε₀ κ) Filter.atTop (nhds 0) := by
    simpa using ((hε₁_neg.const_mul 2).add (hε₀_neg.const_mul 2)) 0
  obtain ⟨κ, ⟨hκ_cap, hκ_complete⟩, hκ_lt⟩ :=
    ((hcap.and hcomplete).and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ (add_lt_add_right hκ_lt 1)
  grw [hκ_complete, acceptProb_add_le_one_add_advantage scheme S S cap hκ_cap [],
    hε₁ {1} _ (corruptReceiverEnv_polyBounded hV false) κ [],
    hε₁ {1} _ (corruptReceiverEnv_polyBounded hV true) κ [],
    hε₀ {0} _ (corruptCommitterEnv_polyBounded (fun κ' => hS_poly κ' {1}) false) κ [],
    hε₀ {0} _ (corruptCommitterEnv_polyBounded (fun κ' => hS_poly κ' {1}) true) κ []]
  exact le_of_eq (by ring)

/-- **Plain-Model Impossibility for Perfectly Complete Schemes:** no perfectly complete
`PlainHComScheme` with polynomial-call-bounded verification can UC-realize `fHCom 0 cap` when
`cap kappa >= 1` eventually. -/
public theorem not_realizes_fHCom_of_perfectlyComplete {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainHComScheme CommitMsg Decom OpenMsg} {cap : ℕ → ℕ}
    (hcap : ∀ᶠ κ in Filter.atTop, 1 ≤ cap κ) {pV : Polynomial ℕ}
    (hV : ∀ κ c o, (scheme.verifyLin κ [0] [c] o).IsQueryBounded (pV.eval κ))
    (hcomplete : scheme.PerfectlyComplete cap) :
    ¬ Realizes (scheme.toProtocol cap) (fHCom 0 cap) := by
  refine not_realizes_fHCom (id := 0) hcap hV (c := 1) zero_lt_one ?_
  filter_upwards [hcap] with κ hκ
  rw [hcomplete κ 0 hκ false, hcomplete κ 0 hκ true]

/-! ### Closed non-vacuity witness -/

private def transparentHCom : PlainHComScheme Bool PUnit Bool where
  commit _ _ b := pure (b, .unit)
  openLin _ _ cds := pure (cds.foldl (fun acc cd => acc ^^ cd.1) false)
  verifyLin _ _ cs o := pure (let x := cs.foldl (fun acc c => acc ^^ c) false;
    if o = x then some x else none)

private example :
    ¬ Realizes (transparentHCom.toProtocol (fun _ => 2)) (fHCom 0 (fun _ => 2)) :=
  not_realizes_fHCom_of_perfectlyComplete
    (Filter.Eventually.of_forall fun _ => by decide)
    (pV := 0) (fun _ _ _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0)
    (fun κ id _ b => by
      simp only [PlainHComScheme.acceptProb, PlainHComScheme.acceptGame, transparentHCom]
      cases b <;> simp [Game.succProbability_pure_true])

private example :
    (transparentHCom.verifyLin 0 [0, 1] [true, true] false) = pure (some false) ∧
    (transparentHCom.verifyLin 0 [0, 1] [true, false] true) = pure (some true) :=
  ⟨rfl, rfl⟩

end Cslib.Crypto.Protocols.UC.HComImpossibility
