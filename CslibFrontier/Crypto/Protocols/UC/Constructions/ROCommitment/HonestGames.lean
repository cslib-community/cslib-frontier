/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle

/-!
# Honest-Committer Games `G₀` and `G₁` for the Random-Oracle Commitment

The proof that `roCommitProtocol` emulates `fcom` with the simulator `roCommitSim` when the
committer is honest (`0 ∉ C`) is a chain of games. This module defines the first two games, as
one step function `honestStep` with a Boolean parameter, and proves the first two links.

1. `G₀` (`honestStep true`) is the real execution, except that the oracle entry `((b, r), h)` of
   the honest committer waits in a side slot (`HonestStatus.pending`) until the opening is
   revealed, by `readOpen` or by `deliverOpen` to an honest receiver. An oracle query at `(b, r)`
   is answered with `h` all the same. `real_to_g0` shows that the real execution has the output
   distribution of `G₀`; its proof goes through an intermediate game in which the oracle is
   `RandomOracle.answer`, with a cache function instead of an association list.
2. `G₁` (`honestStep false`) samples the digest `h` afresh even if `(b, r)` is in the cache
   already, and answers an oracle query at the pair `(b, r)` in the side slot like a query at
   any other point: on a cache miss it draws a fresh sample instead of `h` and caches it, so
   that a repeated query gets the same answer. `g1_g0_identicalUntilBad` shows that `G₁` and
   `G₀` are identical until `badG`, the event that `(b, r)` is in the cache before the opening
   is revealed.

`HonestIdealGame.lean` continues the chain with the game `G₂`; `HonestCommitter.lean` bounds the
probability of `badG` and states the result. All statements here are about this library's
call-bounded execution model; see the scope and model notes of `ROCommitment.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HonestStatus`, `Cslib.Crypto.Protocols.UC.HonestState`: the state of
  `G₀` and `G₁`.
* `Cslib.Crypto.Protocols.UC.honestStep`: the step function of both games, with its
  random-oracle handler `Cslib.Crypto.Protocols.UC.honestROEval`.
* `Cslib.Crypto.Protocols.UC.badG`: the bad event, a decidable predicate on states.

## Main results

* `Cslib.Crypto.Protocols.UC.real_to_g0`: the real execution has the output distribution of `G₀`.
* `Cslib.Crypto.Protocols.UC.g1_g0_identicalUntilBad`: `G₁` and `G₀` are identical until `badG`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped ENNReal NNReal

/-! ### Hop 1: Function-table random oracle `RealFn` -/

/-- State of the function-table real game `RealFn`: the states of the two parties, and the
random oracle as a cache function of `RandomOracle.answer`. -/
private abbrev RealFnState : Type :=
  (CommitterState ℕ ROCommitQuery × ROReceiverState) × (ROCommitQuery → Option ℕ)

/-- One-step transition of the function-table real game `RealFn`. Its random oracle is
`RandomOracle.answer` with the digest distribution `dyadicSample outBits κ`. -/
private noncomputable def realFnStep (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : RealFnState) : PMF (ROExecSpec q × RealFnState) :=
  let (party, roFn) := s
  let (sC, sR) := party
  match q with
  | .inl (i, x) =>
    if i = 0 then
      match x, sC with
      | .commit b, .idle =>
        (dyadicSample saltBits κ).eval.bind fun r =>
          (RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) (b, r) roFn).map
            fun (h, roFn') => (none, ((.committed h (b, r), sR), roFn'))
      | .openCom, .committed h o =>
        PMF.pure (none, ((.opened h o, sR), roFn))
      | _, _ => PMF.pure (none, s)
    else
      if (1 : Fin 2) ∈ C then PMF.pure (none, s)
      else match x, sR with
        | .query, .committed _ => PMF.pure (some .receipt, s)
        | .query, .opened b => PMF.pure (some (.opened b), s)
        | _, _ => PMF.pure (none, s)
  | .inr (.inl _) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .readCommit)) =>
    match sC with
    | .idle => PMF.pure (.inr (.inl (.commitMsg none)), s)
    | .committed h _ | .opened h _ => PMF.pure (.inr (.inl (.commitMsg (some h))), s)
  | .inr (.inr (.inl .readOpen)) =>
    match sC with
    | .opened _ o => PMF.pure (.inr (.inl (.openMsg (some o))), s)
    | _ => PMF.pure (.inr (.inl (.openMsg none)), s)
  | .inr (.inr (.inl (.deliverCommit c))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match sR with
      | .waiting =>
        match sC with
        | .committed h _ | .opened h _ =>
          PMF.pure (.inr (.inl .ack),
            ((sC, if c = h then .committed c else .waiting), roFn))
        | .idle => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (.deliverOpen o))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match sR with
      | .committed h =>
        match sC with
        | .opened _ o' =>
          if o = o' then
            (RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) o roFn).map
              fun (v, roFn') =>
                (.inr (.inl .ack), ((sC, if v = h then .opened o.1 else .committed h), roFn'))
          else PMF.pure (.inr (.inl .ack), s)
        | _ => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, q)))) =>
    if i ∈ C then
      (RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) q roFn).map fun (v, roFn') =>
        (.inr (.inr (.inl (some v))), (party, roFn'))
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr q))) =>
    (RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) q roFn).map fun (v, roFn') =>
      (.inr (.inr (.inr v)), (party, roFn'))

/-- Replacing the random-oracle association list by its lookup function preserves the environment's
output distribution in the real execution when the committer is honest (`0 ∉ C`). -/
private theorem real_to_realFn (saltBits outBits : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C Z κ z).eval =
      (ProbOracleComp.runWith (realFnStep saltBits outBits κ C) (Z κ z)
        ((.idle, .waiting), fun _ => none)).map Prod.fst := by
  rw [exec_dummyAdversary,
    SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_real_init saltBits outBits κ C)]
  let rep : ((CommitterState ℕ ROCommitQuery × ROReceiverState) ×
      RandomOracleState ROCommitQuery ℕ) → RealFnState :=
    fun st => (st.1, RandomOracle.ofList st.2.cache)
  let inv : ((CommitterState ℕ ROCommitQuery × ROReceiverState) ×
      RandomOracleState ROCommitQuery ℕ) → Prop :=
    fun st => st.2.secParam = κ
  have hpres : ∀ q st, inv st →
      ∀ a st', (a, st') ∈ (Machine.closeEval (((corruptRouter C
        (roCommitProtocol saltBits outBits κ C)).handle q).run st)).support → inv st' := by
    intro q ⟨⟨sC, sR⟩, ro⟩ hsec a st' hm
    exact (roCommitProtocol_preserves_secParam saltBits outBits κ C q sC sR ro a st' hm).trans hsec
  have hstep : ∀ q st, inv st →
      (Machine.closeEval (((corruptRouter C
        (roCommitProtocol saltBits outBits κ C)).handle q).run st)).map
          (fun (a, st') => (a, rep st')) =
        realFnStep saltBits outBits κ C q (rep st) := by
    intro q ⟨⟨sC, sR⟩, ⟨secP, cache⟩⟩ hsec
    dsimp only [inv] at hsec
    subst secP
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · cases x with
        | commit b =>
          cases sC with
          | idle =>
            erw [closeEval_real_inl_commit saltBits outBits κ C h0 b sR
              { secParam := κ, cache := cache } rfl]
            simp only [realFnStep, rep, ↓reduceIte, PMF.map_bind]
            congr 1; funext r
            rw [← RandomOracle.memoize_map_ofList]; erw [PMF.map_comp, PMF.map_comp]; rfl
          | committed h o =>
            erw [closeEval_real_inl_pure saltBits outBits κ C h0 (.commit b)
              (.committed h o, sR) (.committed h o, sR) _ none
              (by simp [roCommitHybrid, h0, StateT.run])]
            simp only [realFnStep, rep, ↓reduceIte]; exact PMF.pure_map _ _
          | opened h o =>
            erw [closeEval_real_inl_pure saltBits outBits κ C h0 (.commit b)
              (.opened h o, sR) (.opened h o, sR) _ none
              (by simp [roCommitHybrid, h0, StateT.run])]
            simp only [realFnStep, rep, ↓reduceIte]; exact PMF.pure_map _ _
        | openCom =>
          cases sC with
          | idle =>
            erw [closeEval_real_inl_pure saltBits outBits κ C h0 .openCom
              (.idle, sR) (.idle, sR) _ none (by simp [roCommitHybrid, h0, StateT.run])]
            simp only [realFnStep, rep, ↓reduceIte]; exact PMF.pure_map _ _
          | committed h o =>
            erw [closeEval_real_inl_pure saltBits outBits κ C h0 .openCom
              (.committed h o, sR) (.opened h o, sR) _ none
              (by simp [roCommitHybrid, h0, StateT.run])]
            simp only [realFnStep, rep, ↓reduceIte]; exact PMF.pure_map _ _
          | opened h o =>
            erw [closeEval_real_inl_pure saltBits outBits κ C h0 .openCom
              (.opened h o, sR) (.opened h o, sR) _ none
              (by simp [roCommitHybrid, h0, StateT.run])]
            simp only [realFnStep, rep, ↓reduceIte]; exact PMF.pure_map _ _
        | query =>
          erw [closeEval_real_inl_pure saltBits outBits κ C h0 .query
            (sC, sR) (sC, sR) _ none (by cases sC <;> simp [roCommitHybrid, h0, StateT.run])]
          cases sC <;> (simp only [realFnStep, rep, ↓reduceIte]; exact PMF.pure_map _ _)
      · by_cases h1c : (1 : Fin 2) ∈ C
        · rw [corruptRouter_handle_inl_of_mem _ _ h1c]
          erw [StateT.run_pure, Machine.closeEval_pure]
          simp only [h1c, ↓reduceIte, realFnStep, rep, one_ne_zero]; exact PMF.pure_map _ _
        · cases x with
          | commit b =>
            erw [closeEval_real_inl_pure saltBits outBits κ C h1c (.commit b) (sC, sR) (sC, sR) _
              none (by cases sR <;> simp [roCommitHybrid, h1c, StateT.run])]
            cases sR <;> (simp only [h1c, ↓reduceIte, realFnStep, rep, one_ne_zero]
                          exact PMF.pure_map _ _)
          | openCom =>
            erw [closeEval_real_inl_pure saltBits outBits κ C h1c .openCom (sC, sR) (sC, sR) _
              none (by cases sR <;> simp [roCommitHybrid, h1c, StateT.run])]
            cases sR <;> (simp only [h1c, ↓reduceIte, realFnStep, rep, one_ne_zero]
                          exact PMF.pure_map _ _)
          | query =>
            cases sR with
            | waiting =>
              erw [closeEval_real_inl_pure saltBits outBits κ C h1c .query (sC, .waiting)
                (sC, .waiting) _ none (by simp [roCommitHybrid, h1c, StateT.run])]
              simp only [h1c, ↓reduceIte, realFnStep, rep, one_ne_zero]; exact PMF.pure_map _ _
            | committed h =>
              erw [closeEval_real_inl_pure saltBits outBits κ C h1c .query (sC, .committed h)
                (sC, .committed h) _ (some .receipt) (by simp [roCommitHybrid, h1c, StateT.run])]
              simp only [h1c, ↓reduceIte, realFnStep, rep, one_ne_zero]; exact PMF.pure_map _ _
            | opened b =>
              erw [closeEval_real_inl_pure saltBits outBits κ C h1c .query (sC, .opened b)
                (sC, .opened b) _ (some (.opened b)) (by simp [roCommitHybrid, h1c, StateT.run])]
              simp only [h1c, ↓reduceIte, realFnStep, rep, one_ne_zero]; exact PMF.pure_map _ _
    · erw [closeEval_real_inr_inl]
      simp only [realFnStep, rep]; exact PMF.pure_map _ _
    · cases q with
      | readCommit =>
        cases sC with
        | idle =>
          erw [closeEval_real_plainNet_pure saltBits outBits κ C .readCommit (.idle, sR)
            (.idle, sR) _ (.commitMsg none) (by simp [roCommitHybrid, StateT.run])]
          simp only [realFnStep, rep]; exact PMF.pure_map _ _
        | committed h o =>
          erw [closeEval_real_plainNet_pure saltBits outBits κ C .readCommit (.committed h o, sR)
            (.committed h o, sR) _ (.commitMsg (some h)) (by simp [roCommitHybrid, StateT.run])]
          simp only [realFnStep, rep]; exact PMF.pure_map _ _
        | opened h o =>
          erw [closeEval_real_plainNet_pure saltBits outBits κ C .readCommit (.opened h o, sR)
            (.opened h o, sR) _ (.commitMsg (some h)) (by simp [roCommitHybrid, StateT.run])]
          simp only [realFnStep, rep]; exact PMF.pure_map _ _
      | readOpen =>
        cases sC with
        | idle =>
          erw [closeEval_real_plainNet_pure saltBits outBits κ C .readOpen (.idle, sR)
            (.idle, sR) _ (.openMsg none) (by simp [roCommitHybrid, StateT.run])]
          simp only [realFnStep, rep]; exact PMF.pure_map _ _
        | committed h o =>
          erw [closeEval_real_plainNet_pure saltBits outBits κ C .readOpen (.committed h o, sR)
            (.committed h o, sR) _ (.openMsg none) (by simp [roCommitHybrid, StateT.run])]
          simp only [realFnStep, rep]; exact PMF.pure_map _ _
        | opened h o =>
          erw [closeEval_real_plainNet_pure saltBits outBits κ C .readOpen (.opened h o, sR)
            (.opened h o, sR) _ (.openMsg (some o)) (by simp [roCommitHybrid, StateT.run])]
          simp only [realFnStep, rep]; exact PMF.pure_map _ _
      | deliverCommit c =>
        by_cases h1c : (1 : Fin 2) ∈ C
        · erw [closeEval_real_plainNet_pure saltBits outBits κ C (.deliverCommit c)
            (sC, sR) (sC, sR) _ .ack (by simp [roCommitHybrid, h1c, StateT.run])]
          simp only [h1c, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
        · cases sR with
          | waiting =>
            cases sC with
            | idle =>
              erw [closeEval_real_plainNet_pure saltBits outBits κ C (.deliverCommit c)
                (.idle, .waiting) (.idle, .waiting) _ .ack
                (by simp [roCommitHybrid, h1c, h0, StateT.run])]
              simp only [h1c, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
            | committed h o =>
              erw [closeEval_real_plainNet_pure saltBits outBits κ C (.deliverCommit c)
                (.committed h o, .waiting)
                (.committed h o, if c = h then .committed c else .waiting) _ .ack
                (by simp [roCommitHybrid, h1c, h0, StateT.run])]
              simp only [h1c, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
            | opened h o =>
              erw [closeEval_real_plainNet_pure saltBits outBits κ C (.deliverCommit c)
                (.opened h o, .waiting)
                (.opened h o, if c = h then .committed c else .waiting) _ .ack
                (by simp [roCommitHybrid, h1c, h0, StateT.run])]
              simp only [h1c, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
          | committed h =>
            erw [closeEval_real_plainNet_pure saltBits outBits κ C (.deliverCommit c)
              (sC, .committed h) (sC, .committed h) _ .ack
              (by simp [roCommitHybrid, h1c, StateT.run])]
            simp only [h1c, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
          | opened b =>
            erw [closeEval_real_plainNet_pure saltBits outBits κ C (.deliverCommit c)
              (sC, .opened b) (sC, .opened b) _ .ack
              (by simp [roCommitHybrid, h1c, StateT.run])]
            simp only [h1c, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
      | deliverOpen o =>
        by_cases h1c : (1 : Fin 2) ∈ C
        · erw [closeEval_real_plainNet_pure saltBits outBits κ C (.deliverOpen o)
            (sC, sR) (sC, sR) _ .ack (by simp [roCommitHybrid, h1c, StateT.run])]
          simp only [h1c, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
        · cases sR with
          | committed h =>
            cases sC with
            | opened h' o' =>
              by_cases hoo : o = o'
              · subst hoo
                erw [closeEval_real_deliverOpen_query saltBits outBits κ C h1c (.opened h' o) h o
                  { secParam := κ, cache := cache } rfl (Or.inr ⟨h', rfl⟩)]
                simp only [h1c, ↓reduceIte, realFnStep, rep]
                rw [← RandomOracle.memoize_map_ofList]; erw [PMF.map_comp, PMF.map_comp]; rfl
              · erw [closeEval_real_plainNet_pure saltBits outBits κ C (.deliverOpen o)
                  (.opened h' o', .committed h) (.opened h' o', .committed h) _ .ack
                  (by simp [roCommitHybrid, h1c, h0, hoo, StateT.run])]
                simp only [h1c, ↓reduceIte, hoo, realFnStep, rep]; exact PMF.pure_map _ _
            | idle =>
              erw [closeEval_real_plainNet_pure saltBits outBits κ C (.deliverOpen o)
                (.idle, .committed h) (.idle, .committed h) _ .ack
                (by simp [roCommitHybrid, h1c, h0, StateT.run])]
              simp only [h1c, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
            | committed h' o' =>
              erw [closeEval_real_plainNet_pure saltBits outBits κ C (.deliverOpen o)
                (.committed h' o', .committed h) (.committed h' o', .committed h) _ .ack
                (by simp [roCommitHybrid, h1c, h0, StateT.run])]
              simp only [h1c, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
          | waiting =>
            erw [closeEval_real_plainNet_pure saltBits outBits κ C (.deliverOpen o)
              (sC, .waiting) (sC, .waiting) _ .ack (by simp [roCommitHybrid, h1c, StateT.run])]
            simp only [h1c, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
          | opened b =>
            erw [closeEval_real_plainNet_pure saltBits outBits κ C (.deliverOpen o)
              (sC, .opened b) (sC, .opened b) _ .ack (by simp [roCommitHybrid, h1c, StateT.run])]
            simp only [h1c, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
    · erw [closeEval_real_roParty]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte, realFnStep, rep]
        rw [← RandomOracle.memoize_map_ofList]; erw [PMF.map_comp, PMF.map_comp]; rfl
      · simp only [hi, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
    · erw [closeEval_real_roBackdoor]
      simp only [realFnStep, rep]
      rw [← RandomOracle.memoize_map_ofList]; erw [PMF.map_comp, PMF.map_comp]; rfl
  exact runWith_map_fst_of_invariant
    (fun q st => Machine.closeEval (((corruptRouter C
      (roCommitProtocol saltBits outBits κ C)).handle q).run st))
    (realFnStep saltBits outBits κ C) rep inv hpres hstep (Z κ z)
    ((.idle, .waiting), { secParam := κ, cache := [] }) rfl

/-! ### Hops 2 & 3: Parameterized games `G₀` (`useSecret = true`) and `G₁` (`useSecret = false`) -/

/-- Honest-committer lifecycle in games `G₀` and `G₁`:
- `idle`: committer `0` has not yet committed;
- `pending b h r`: committer `0` committed to `(b, r)` with digest `h`, not yet revealed;
- `revealed b h r badAtReveal`: the opening `(b, r)` has been revealed and programmed into the
  random-oracle cache, recording whether `(b, r)` was already cached prior to reveal. -/
inductive HonestStatus : Type
  | idle
  | pending (b : Bool) (h : ℕ) (r : ℕ)
  | revealed (b : Bool) (h : ℕ) (r : ℕ) (badAtReveal : Bool)
  deriving DecidableEq

/-- State of the parameterized honest-committer games `G₀` (`useSecret = true`) and
`G₁` (`useSecret = false`). -/
structure HonestState : Type where
  /-- Random-oracle association list excluding the unrevealed secret slot. -/
  cache : List (ROCommitQuery × ℕ) := []
  /-- Honest-committer lifecycle status. -/
  status : HonestStatus := .idle
  /-- Whether committer `0` has received `openCom`. -/
  opened : Bool := false
  /-- Honest receiver's local state. -/
  recState : ROReceiverState := .waiting
  deriving DecidableEq

/-- Absorbing bad event separating `G₀` and `G₁`: the honest committer's pair `(b, r)` appeared in
the random-oracle cache before reveal. -/
@[expose] def badG (s : HonestState) : Prop :=
  match s.status with
  | .idle => False
  | .pending b _ r => (s.cache.lookup (b, r)).isSome = true
  | .revealed _ _ _ badF => badF = true

instance (s : HonestState) : Decidable (badG s) := by
  unfold badG
  cases s.status <;> infer_instance

/-- Random-oracle query handler for `G₀` (`useSecret = true`) and `G₁` (`useSecret = false`). -/
@[expose] noncomputable def honestROEval (useSecret : Bool) (outBits : ℕ → ℕ) (κ : ℕ)
    (q : ROCommitQuery) (s : HonestState) : PMF (ℕ × HonestState) :=
  match s.cache.lookup q with
  | some v => PMF.pure (v, s)
  | none =>
    match s.status with
    | .pending b h r =>
      if useSecret && q == (b, r) then
        PMF.pure (h, { s with cache := (q, h) :: s.cache })
      else
        (dyadicSample outBits κ).eval.map fun v => (v, { s with cache := (q, v) :: s.cache })
    | _ =>
      (dyadicSample outBits κ).eval.map fun v => (v, { s with cache := (q, v) :: s.cache })

/-- One-step transition of games `G₀` (`useSecret = true`) and `G₁` (`useSecret = false`). -/
@[expose] noncomputable def honestStep (useSecret : Bool) (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : HonestState) : PMF (ROExecSpec q × HonestState) :=
  match q with
  | .inl (i, x) =>
    if i = 0 then
      match x, s.status with
      | .commit b, .idle =>
        (dyadicSample saltBits κ).eval.bind fun r =>
          if useSecret then
            match s.cache.lookup (b, r) with
            | some h =>
              PMF.pure (none, { s with status := .pending b h r, opened := false })
            | none =>
              (dyadicSample outBits κ).eval.map fun h =>
                (none, { s with status := .pending b h r, opened := false })
          else
            (dyadicSample outBits κ).eval.map fun h =>
              (none, { s with status := .pending b h r, opened := false })
      | .openCom, .pending _ _ _ =>
        PMF.pure (none, { s with opened := true })
      | .openCom, .revealed _ _ _ _ =>
        PMF.pure (none, { s with opened := true })
      | _, _ => PMF.pure (none, s)
    else
      if (1 : Fin 2) ∈ C then PMF.pure (none, s)
      else match x, s.recState with
        | .query, .committed _ => PMF.pure (some .receipt, s)
        | .query, .opened b => PMF.pure (some (.opened b), s)
        | _, _ => PMF.pure (none, s)
  | .inr (.inl _) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .readCommit)) =>
    match s.status with
    | .idle => PMF.pure (.inr (.inl (.commitMsg none)), s)
    | .pending _ h _ | .revealed _ h _ _ => PMF.pure (.inr (.inl (.commitMsg (some h))), s)
  | .inr (.inr (.inl .readOpen)) =>
    if s.opened then
      match s.status with
      | .pending b h r =>
        let badF := (s.cache.lookup (b, r)).isSome
        PMF.pure (.inr (.inl (.openMsg (some (b, r)))),
          { s with
            cache := ((b, r), h) :: s.cache
            status := .revealed b h r badF })
      | .revealed b _ r _ => PMF.pure (.inr (.inl (.openMsg (some (b, r)))), s)
      | .idle => PMF.pure (.inr (.inl (.openMsg none)), s)
    else PMF.pure (.inr (.inl (.openMsg none)), s)
  | .inr (.inr (.inl (.deliverCommit c))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match s.recState with
      | .waiting =>
        match s.status with
        | .pending _ h _ | .revealed _ h _ _ =>
          PMF.pure (.inr (.inl .ack),
            { s with recState := if c = h then .committed c else .waiting })
        | .idle => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (.deliverOpen o))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match s.recState with
      | .committed hRec =>
        if s.opened then
          match s.status with
          | .pending b h r =>
            let badF := (s.cache.lookup (b, r)).isSome
            let s₁ : HonestState :=
              { s with
                cache := ((b, r), h) :: s.cache
                status := .revealed b h r badF }
            if o = (b, r) then
              PMF.pure (.inr (.inl .ack),
                { s₁ with recState := if h = hRec then .opened b else .committed hRec })
            else PMF.pure (.inr (.inl .ack), s₁)
          | .revealed b h r _ =>
            if o = (b, r) then
              PMF.pure (.inr (.inl .ack),
                { s with recState := if h = hRec then .opened b else .committed hRec })
            else PMF.pure (.inr (.inl .ack), s)
          | .idle => PMF.pure (.inr (.inl .ack), s)
        else PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, q)))) =>
    if i ∈ C then
      (honestROEval useSecret outBits κ q s).map fun (v, s') => (.inr (.inr (.inl (some v))), s')
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr q))) =>
    (honestROEval useSecret outBits κ q s).map fun (v, s') => (.inr (.inr (.inr v)), s')

/-- A predicate on game states that depends only on the oracle cache and the committer status is
preserved by every step of `G₀` and of `G₁` once it is preserved by the three transitions that
change these two fields: the commitment (`hcommit`), the first reveal of the opening (`hreveal`)
and a random-oracle query (`hro`). -/
private theorem honestStep_preserves {P : HonestState → Prop} (useSecret : Bool)
    (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hcongr : ∀ s t : HonestState, P s → t.cache = s.cache → t.status = s.status → P t)
    (hcommit : ∀ (s : HonestState) (b : Bool) (h r : ℕ), s.status = .idle → P s →
      (useSecret = true → ∀ v, s.cache.lookup (b, r) = some v → v = h) →
      P { s with status := .pending b h r, opened := false })
    (hreveal : ∀ (s : HonestState) (b : Bool) (h r : ℕ), s.status = .pending b h r → P s →
      P { s with
        cache := ((b, r), h) :: s.cache
        status := .revealed b h r (s.cache.lookup (b, r)).isSome })
    (hro : ∀ q s, P s → ∀ x ∈ (honestROEval useSecret outBits κ q s).support, P x.2)
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : HonestState) (hs : P s) :
    ∀ x ∈ (honestStep useSecret saltBits outBits κ C q s).support, P x.2 := by
  intro ⟨a, s'⟩ hm
  have hsame : ∀ t : HonestState, t.cache = s.cache → t.status = s.status → P t :=
    fun t => hcongr s t hs
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x with
      | commit b =>
        cases hst : s.status with
        | idle =>
          simp only [honestStep, ↓reduceIte, hst, PMF.mem_support_bind_iff] at hm
          obtain ⟨r, _, hm⟩ := hm
          obtain ⟨h, hh, rfl⟩ : ∃ h, (useSecret = true →
              ∀ v, s.cache.lookup (b, r) = some v → v = h) ∧
              s' = { s with status := .pending b h r, opened := false } := by
            obtain rfl | rfl := Bool.eq_false_or_eq_true useSecret
            · cases hlook : s.cache.lookup (b, r) with
              | some h =>
                simp only [↓reduceIte, hlook, PMF.mem_support_pure_iff] at hm
                exact ⟨h, fun _ v hv => (Option.some.inj hv).symm, (Prod.mk.inj hm).2⟩
              | none =>
                simp only [↓reduceIte, hlook, PMF.mem_support_map_iff] at hm
                obtain ⟨h, _, heq⟩ := hm
                exact ⟨h, fun _ _ hv => (nomatch hv), (Prod.mk.inj heq).2.symm⟩
            · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hm
              obtain ⟨h, _, heq⟩ := hm
              exact ⟨h, fun hu => (nomatch hu), (Prod.mk.inj heq).2.symm⟩
          exact hcommit s b h r hst hs hh
        | pending _ _ _ | revealed _ _ _ _ =>
          simp only [honestStep, ↓reduceIte, hst, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
      | openCom =>
        cases hst : s.status <;> (
          simp only [honestStep, ↓reduceIte, hst, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame _ rfl (by simp only [hst]))
      | query =>
        cases hst : s.status <;> (
          simp only [honestStep, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs)
    · by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [honestStep, one_ne_zero, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
      · cases x <;> cases hrec : s.recState <;> (
          simp only [honestStep, one_ne_zero, h1c, ↓reduceIte, hrec,
            PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs)
  · simp only [honestStep, PMF.mem_support_pure_iff] at hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
  · cases q with
    | readCommit =>
      cases hst : s.status <;> (
        simp only [honestStep, hst, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs)
    | readOpen =>
      cases hop : s.opened with
      | true =>
        cases hst : s.status with
        | pending b h r =>
          simp only [honestStep, hop, hst, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm
          exact hcongr _ _ (hreveal s b h r hst hs) rfl rfl
        | idle | revealed _ _ _ _ =>
          simp only [honestStep, hop, hst, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
      | false =>
        simp only [honestStep, hop, Bool.false_eq_true, ↓reduceIte,
          PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
    | deliverCommit c =>
      by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [honestStep, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
      · cases hrec : s.recState <;> cases hst : s.status <;> (
          simp only [honestStep, h1c, ↓reduceIte, hrec, hst, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame _ rfl (by simp only [hst]))
    | deliverOpen o =>
      by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [honestStep, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
      · cases hrec : s.recState with
        | waiting | opened _ =>
          simp only [honestStep, h1c, ↓reduceIte, hrec, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
        | committed hRec =>
          cases hop : s.opened with
          | true =>
            cases hst : s.status with
            | pending b h r =>
              by_cases hoo : o = (b, r) <;> (
                simp only [honestStep, h1c, hrec, hop, hst, hoo, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm
                exact hcongr _ _ (hreveal s b h r hst hs) rfl rfl)
            | revealed b h r badF =>
              by_cases hoo : o = (b, r) <;> (
                simp only [honestStep, h1c, hrec, hop, hst, hoo, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame _ rfl (by simp only [hst]))
            | idle =>
              simp only [honestStep, h1c, hrec, hop, hst, ↓reduceIte,
                PMF.mem_support_pure_iff] at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
          | false =>
            simp only [honestStep, h1c, hrec, hop, Bool.false_eq_true, ↓reduceIte,
              PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
  · by_cases hi : i ∈ C
    · simp only [honestStep, hi, ↓reduceIte, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨v, s₁⟩, hm₁, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact hro q s hs (v, s₁) hm₁
    · simp only [honestStep, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm
      obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
  · simp only [honestStep, PMF.mem_support_map_iff] at hm
    obtain ⟨⟨v, s₁⟩, hm₁, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    exact hro q s hs (v, s₁) hm₁

private def repG0 (s : HonestState) : RealFnState :=
  let sC : CommitterState ℕ ROCommitQuery :=
    match s.status with
    | .idle => .idle
    | .pending b h r | .revealed b h r _ =>
      if s.opened then .opened h (b, r) else .committed h (b, r)
  let roFn : ROCommitQuery → Option ℕ :=
    match s.status with
    | .pending b h r => Function.update (RandomOracle.ofList s.cache) (b, r) (some h)
    | _ => RandomOracle.ofList s.cache
  ((sC, s.recState), roFn)

private def G0Inv (s : HonestState) : Prop :=
  match s.status with
  | .idle => True
  | .pending b h r => ∀ v, s.cache.lookup (b, r) = some v → v = h
  | .revealed b h r _ => s.cache.lookup (b, r) = some h

private theorem honestROEval_true_preserves {outBits : ℕ → ℕ} {κ : ℕ} {q : ROCommitQuery}
    {s : HonestState} (hinv : G0Inv s) :
    ∀ x ∈ (honestROEval true outBits κ q s).support, G0Inv x.2 := by
  intro ⟨v, s'⟩ hm
  cases hlook : s.cache.lookup q with
  | some v₀ =>
    simp only [honestROEval, hlook, PMF.mem_support_pure_iff] at hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj hm
    exact hinv
  | none =>
    cases hst : s.status with
    | idle =>
      simp only [honestROEval, hlook, hst, PMF.mem_support_map_iff] at hm
      obtain ⟨v₀, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      simp [G0Inv]
    | pending b h r =>
      by_cases hq : q = (b, r)
      · subst hq
        simp only [honestROEval, hlook, hst, Bool.true_and, beq_self_eq_true, ↓reduceIte,
          PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm
        intro w hw; simp [List.lookup] at hw; exact hw.symm
      · simp only [honestROEval, hlook, hst, Bool.true_and, beq_iff_eq, hq, ↓reduceIte,
          PMF.mem_support_map_iff] at hm
        obtain ⟨v₀, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        simp only [G0Inv, hst] at hinv
        intro w hw
        have hne : ((b, r) == q) = false := beq_false_of_ne (Ne.symm hq)
        simp only [List.lookup, hne] at hw
        exact hinv w hw
    | revealed b h r badF =>
      simp only [honestROEval, hlook, hst, PMF.mem_support_map_iff] at hm
      obtain ⟨v₀, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      have hne : q ≠ (b, r) := by
        intro heq; subst heq; simp [G0Inv, hst] at hinv; simp [hinv] at hlook
      have hne' : ((b, r) == q) = false := beq_false_of_ne (Ne.symm hne)
      simp only [G0Inv, List.lookup, hne']
      simpa [G0Inv, hst] using hinv

private theorem honestROEval_true_map_repG0 (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    {s : HonestState} (hinv : G0Inv s) :
    (honestROEval true outBits κ q s).map (fun (v, s') => (v, (repG0 s').2)) =
      RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) q (repG0 s).2 := by
  cases hlook : s.cache.lookup q with
  | some v =>
    have hhit : RandomOracle.ofList s.cache q = some v := hlook
    cases hst : s.status with
    | idle | revealed _ _ _ _ =>
      simp only [honestROEval, hlook, repG0, hst, RandomOracle.answer, hhit, PMF.pure_map]
    | pending b h r =>
      by_cases hq : q = (b, r)
      · subst hq
        simp only [G0Inv, hst] at hinv
        have hvh : v = h := hinv v hlook
        subst hvh
        simp only [honestROEval, hlook, repG0, hst, RandomOracle.answer, Function.update_self,
          PMF.pure_map]
      · simp only [honestROEval, hlook, repG0, hst, RandomOracle.answer,
          Function.update_of_ne hq, hhit, PMF.pure_map]
  | none =>
    have hmiss : RandomOracle.ofList s.cache q = none := hlook
    cases hst : s.status with
    | idle | revealed _ _ _ _ =>
      simp only [honestROEval, hlook, hst, repG0, RandomOracle.answer, hmiss, PMF.map_comp]
      congr 1; funext v; exact Prod.ext rfl (RandomOracle.ofList_cons s.cache q v)
    | pending b h r =>
      by_cases hq : q = (b, r)
      · subst hq
        simp only [honestROEval, hlook, hst, Bool.true_and, beq_self_eq_true, ↓reduceIte,
          repG0, RandomOracle.answer, Function.update_self, PMF.pure_map,
          RandomOracle.ofList_cons, Function.update_idem]
      · simp only [honestROEval, hlook, hst, Bool.true_and, beq_iff_eq, hq, ↓reduceIte,
          repG0, RandomOracle.answer, Function.update_of_ne hq, hmiss, PMF.map_comp]
        have hcache (v : ℕ) :
            Function.update (RandomOracle.ofList ((q, v) :: s.cache)) (b, r) (some h) =
              Function.update (Function.update (RandomOracle.ofList s.cache) (b, r) (some h)) q
                (some v) := by
          rw [RandomOracle.ofList_cons, Function.update_comm hq]
        congr 1; funext v; exact Prod.ext rfl (hcache v)

/-- Game `G₀` (`honestStep true`) produces the same output distribution as `RealFn` on every
program. -/
private theorem g0_to_realFn {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp ROExecSpec α) :
    (ProbOracleComp.runWith (honestStep true saltBits outBits κ C) prog {}).map Prod.fst =
      (ProbOracleComp.runWith (realFnStep saltBits outBits κ C) prog
        ((.idle, .waiting), fun _ => none)).map Prod.fst := by
  have hpres : ∀ q s, G0Inv s →
      ∀ a s', (a, s') ∈ (honestStep true saltBits outBits κ C q s).support → G0Inv s' :=
    fun q s hinv a s' hm => honestStep_preserves true saltBits outBits κ C
      (fun s t h hc hst => by unfold G0Inv at h ⊢; rwa [hc, hst])
      (fun _ _ _ _ _ _ hh => hh rfl)
      (fun _ _ _ _ _ _ => by simp [G0Inv, List.lookup])
      (fun _ _ hinv => honestROEval_true_preserves hinv) q s hinv (a, s') hm
  have hro_lift : ∀ {β : Type} (f : ℕ → β) (q : ROCommitQuery) (s : HonestState), G0Inv s →
      (honestROEval true outBits κ q s).map (fun (v, s') => (f v, repG0 s')) =
        (RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) q (repG0 s).2).map
          (fun (v, roFn') => (f v, ((repG0 s).1, roFn'))) := by
    intro β f q s hinv
    have hro := honestROEval_true_map_repG0 outBits κ q hinv
    have hlift : (honestROEval true outBits κ q s).map (fun (v, s') => (f v, repG0 s')) =
        ((honestROEval true outBits κ q s).map (fun (v, s') => (v, (repG0 s').2))).map
          (fun (v, roFn') => (f v, ((repG0 s).1, roFn'))) := by
      rw [PMF.map_comp]
      ext y
      simp only [PMF.map_apply]
      refine tsum_congr fun ⟨v, s'⟩ => ?_
      by_cases hm : (v, s') ∈ (honestROEval true outBits κ q s).support
      · have heq : (repG0 s').1 = (repG0 s).1 := by
          cases hlook : s.cache.lookup q with
          | some v₀ =>
            simp only [honestROEval, hlook, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; rfl
          | none =>
            cases hst : s.status with
            | pending b h r =>
              by_cases hq : q = (b, r)
              · subst hq
                simp only [honestROEval, hlook, hst, Bool.true_and, beq_self_eq_true,
                  ↓reduceIte, PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm; simp only [repG0, hst]
              · simp only [honestROEval, hlook, hst, Bool.true_and, beq_iff_eq, hq, ↓reduceIte,
                  PMF.mem_support_map_iff] at hm
                obtain ⟨_, _, hmk⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj hmk
                simp only [repG0, hst]
            | idle | revealed _ _ _ _ =>
              simp only [honestROEval, hlook, hst, PMF.mem_support_map_iff] at hm
              obtain ⟨_, _, hmk⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj hmk
              simp only [repG0, hst]
        have hfn : (f v, repG0 s') = (f v, ((repG0 s).1, (repG0 s').2)) :=
          Prod.ext rfl (Prod.ext heq rfl)
        simp only [Function.comp_apply]
        rw [hfn]
      · have hz : honestROEval true outBits κ q s (v, s') = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr hm
        simp [hz]
    rw [hlift, hro]
  have hstep : ∀ q s, G0Inv s →
      (honestStep true saltBits outBits κ C q s).map (fun (a, s') => (a, repG0 s')) =
        realFnStep saltBits outBits κ C q (repG0 s) := by
    intro q s hinv
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · cases x with
        | commit b =>
          cases hst : s.status with
          | idle =>
            simp only [honestStep, realFnStep, repG0, ↓reduceIte, hst, PMF.map_bind]
            congr 1; funext r
            cases hlook : s.cache.lookup (b, r) with
            | some h =>
              have hhit : RandomOracle.ofList s.cache (b, r) = some h := hlook
              simp only [RandomOracle.answer, hhit, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
              congr 1; refine Prod.ext rfl ?_; refine Prod.ext rfl ?_
              exact Function.update_eq_self_iff.mpr hlook.symm
            | none =>
              have hmiss : RandomOracle.ofList s.cache (b, r) = none := hlook
              simp only [RandomOracle.answer, hmiss, PMF.map_comp]
              rfl
          | pending b' h r | revealed b' h r _ =>
            cases hop : s.opened <;>
              simp only [honestStep, realFnStep, repG0, ↓reduceIte, hst, hop,
                Bool.false_eq_true, PMF.pure_map]
        | openCom =>
          cases hst : s.status <;> cases hop : s.opened <;>
            simp only [honestStep, realFnStep, repG0, ↓reduceIte, hst, hop,
              Bool.false_eq_true, PMF.pure_map]
        | query =>
          cases hst : s.status <;> cases hop : s.opened <;>
            simp only [honestStep, realFnStep, repG0, ↓reduceIte, hst, hop,
              Bool.false_eq_true, PMF.pure_map]
      · by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [honestStep, realFnStep, one_ne_zero, h1c, ↓reduceIte, PMF.pure_map]
        · cases x <;> cases hrec : s.recState <;>
            simp only [honestStep, realFnStep, repG0, one_ne_zero, h1c, ↓reduceIte, hrec,
              PMF.pure_map]
    · simp only [honestStep, realFnStep, PMF.pure_map]
    · cases q with
      | readCommit =>
        cases hst : s.status <;> cases hop : s.opened <;>
          simp only [honestStep, realFnStep, repG0, hst, hop, Bool.false_eq_true, ↓reduceIte,
            PMF.pure_map]
      | readOpen =>
        cases hop : s.opened with
        | false =>
          cases hst : s.status <;>
            simp only [honestStep, realFnStep, repG0, hst, hop, Bool.false_eq_true, ↓reduceIte,
              PMF.pure_map]
        | true =>
          cases hst : s.status with
          | idle | revealed _ _ _ _ =>
            simp only [honestStep, realFnStep, repG0, hst, hop, ↓reduceIte, PMF.pure_map]
          | pending b h r =>
            simp only [honestStep, realFnStep, repG0, hst, hop, ↓reduceIte, PMF.pure_map]
            congr 1; refine Prod.ext rfl ?_; refine Prod.ext rfl ?_
            exact RandomOracle.ofList_cons s.cache (b, r) h
      | deliverCommit c =>
        by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [honestStep, realFnStep, h1c, ↓reduceIte, PMF.pure_map]
        · cases hrec : s.recState <;> cases hst : s.status <;> cases hop : s.opened <;>
            simp only [honestStep, realFnStep, repG0, h1c, hrec, hst, hop, Bool.false_eq_true,
              ↓reduceIte, PMF.pure_map]
      | deliverOpen o =>
        by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [honestStep, realFnStep, h1c, ↓reduceIte, PMF.pure_map]
        · cases hrec : s.recState with
          | waiting | opened _ =>
            simp only [honestStep, realFnStep, repG0, h1c, hrec, ↓reduceIte, PMF.pure_map]
          | committed hRec =>
            cases hop : s.opened with
            | false =>
              cases hst : s.status <;>
                simp only [honestStep, realFnStep, repG0, h1c, hrec, hop, hst, Bool.false_eq_true,
                  ↓reduceIte, PMF.pure_map]
            | true =>
              cases hst : s.status with
              | idle =>
                simp only [honestStep, realFnStep, repG0, h1c, hrec, hop, hst, ↓reduceIte,
                  PMF.pure_map]
              | pending b h r =>
                by_cases hoo : o = (b, r)
                · subst hoo
                  simp only [honestStep, realFnStep, repG0, h1c, hrec, hop, hst, ↓reduceIte,
                    PMF.pure_map]
                  simp only [RandomOracle.answer, Function.update_self, PMF.pure_map]
                  congr 1; refine Prod.ext rfl ?_; refine Prod.ext rfl ?_
                  exact RandomOracle.ofList_cons s.cache (b, r) h
                · simp only [honestStep, realFnStep, repG0, h1c, hrec, hop, hst, hoo, ↓reduceIte,
                    PMF.pure_map]
                  congr 1; refine Prod.ext rfl ?_; refine Prod.ext rfl ?_
                  exact RandomOracle.ofList_cons s.cache (b, r) h
              | revealed b h r badF =>
                by_cases hoo : o = (b, r)
                · subst hoo
                  have hlook : s.cache.lookup (b, r) = some h := by simpa [G0Inv, hst] using hinv
                  simp only [honestStep, realFnStep, repG0, h1c, hrec, hop, hst, ↓reduceIte,
                    PMF.pure_map]
                  have hhit : RandomOracle.ofList s.cache (b, r) = some h := hlook
                  simp only [RandomOracle.answer, hhit, PMF.pure_map]
                · simp only [honestStep, realFnStep, repG0, h1c, hrec, hop, hst, hoo, ↓reduceIte,
                    PMF.pure_map]
    · by_cases hi : i ∈ C
      · simp only [honestStep, realFnStep, hi, ↓reduceIte, PMF.map_comp]
        exact hro_lift (fun v => (.inr (.inr (.inl (some v))) :
          RoutedNetR CommitmentOutput ROCommitFullNetR)) q s hinv
      · simp only [honestStep, realFnStep, hi, ↓reduceIte, PMF.pure_map]
    · simp only [honestStep, realFnStep, PMF.map_comp]
      exact hro_lift (fun v => (.inr (.inr (.inr v)) :
        RoutedNetR CommitmentOutput ROCommitFullNetR)) q s hinv
  have hmap := ProbOracleComp.runWith_map_state_of_invariant
    (honestStep true saltBits outBits κ C) (realFnStep saltBits outBits κ C)
    repG0 G0Inv hpres hstep prog {} trivial
  have hfst := congrArg (PMF.map Prod.fst) hmap
  have hcomp : Prod.fst ∘ (fun (x : α × HonestState) => match x with | (a, s') => (a, repG0 s')) =
      Prod.fst := funext fun ⟨_, _⟩ => rfl
  erw [PMF.map_comp, hcomp] at hfst
  exact hfst

/-- **Bridge from the real execution to `G₀`.** When the committer is honest (`0 ∉ C`), the
output of the environment in the real execution of `roCommitProtocol` with the dummy adversary
has the distribution of its output in the game `G₀` (`honestStep true`) started in the initial
state. -/
theorem real_to_g0 (saltBits outBits : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C Z κ z).eval =
      (ProbOracleComp.runWith (honestStep true saltBits outBits κ C) (Z κ z) {}).map Prod.fst :=
  (real_to_realFn saltBits outBits h0 Z κ z).trans
    (g0_to_realFn saltBits outBits κ C (Z κ z)).symm

private theorem honestROEval_absorb (useSecret : Bool) (outBits : ℕ → ℕ) (κ : ℕ)
    (q : ROCommitQuery) (s : HonestState) (hs : badG s) :
    ∀ x ∈ (honestROEval useSecret outBits κ q s).support, badG x.2 := by
  intro ⟨v, s'⟩ hm
  cases hlook : s.cache.lookup q with
  | some v₀ =>
    simp only [honestROEval, hlook, PMF.mem_support_pure_iff] at hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
  | none =>
    cases hst : s.status with
    | idle => simp [badG, hst] at hs
    | revealed b h r badF =>
      simp only [honestROEval, hlook, hst, PMF.mem_support_map_iff] at hm
      obtain ⟨_, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      simpa [badG, hst] using hs
    | pending b h r =>
      have hne : q ≠ (b, r) := by
        intro heq; subst heq; simp [badG, hst, hlook] at hs
      have hne' : ((b, r) == q) = false := beq_false_of_ne (Ne.symm hne)
      have hne'' : (q == (b, r)) = false := beq_false_of_ne hne
      simp only [honestROEval, hlook, hst, hne'', Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        PMF.mem_support_map_iff] at hm
      obtain ⟨_, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      simpa [badG, hst, List.lookup, hne'] using hs

/-- The bad event is absorbing: every step of `G₀` and of `G₁` preserves `badG`. -/
private theorem honestStep_absorb (useSecret : Bool) (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : HonestState) (hs : badG s) :
    ∀ x ∈ (honestStep useSecret saltBits outBits κ C q s).support, badG x.2 :=
  honestStep_preserves useSecret saltBits outBits κ C
    (fun s t h hc hst => by unfold badG at h ⊢; rwa [hc, hst])
    (fun s _ _ _ hst hbad _ => by simp [badG, hst] at hbad)
    (fun s _ _ _ hst hbad => by simpa [badG, hst] using hbad)
    (honestROEval_absorb useSecret outBits κ) q s hs

private theorem honestROEval_agree (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    (s : HonestState) (a : ℕ) (s' : HonestState) (hs' : ¬badG s') :
    honestROEval false outBits κ q s (a, s') = honestROEval true outBits κ q s (a, s') := by
  cases hlook : s.cache.lookup q with
  | some v => simp [honestROEval, hlook]
  | none =>
    cases hst : s.status with
    | idle | revealed _ _ _ _ => simp [honestROEval, hlook, hst]
    | pending b h r =>
      by_cases hq : q = (b, r)
      · subst hq
        have h0 : honestROEval false outBits κ (b, r) s (a, s') = 0 := by
          rw [PMF.apply_eq_zero_iff]; intro hm
          simp only [honestROEval, hlook, hst, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            PMF.mem_support_map_iff] at hm
          obtain ⟨v, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
          exact hs' (by simp [badG, List.lookup])
        have h1 : honestROEval true outBits κ (b, r) s (a, s') = 0 := by
          rw [PMF.apply_eq_zero_iff]; intro hm
          simp only [honestROEval, hlook, hst, Bool.true_and, beq_self_eq_true, ↓reduceIte,
            PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm
          exact hs' (by simp [badG, List.lookup])
        rw [h0, h1]
      · simp [honestROEval, hlook, hst, beq_false_of_ne hq]

/-- Games `G₁` (`honestStep false`) and `G₀` (`honestStep true`) are identical until `badG`. -/
theorem g1_g0_identicalUntilBad (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    ProbOracleComp.IdenticalUntilBad
      (honestStep false saltBits outBits κ C) (honestStep true saltBits outBits κ C) badG := by
  refine ProbOracleComp.identicalUntilBad_iff.mpr ⟨?_, honestStep_absorb false saltBits outBits κ C,
    honestStep_absorb true saltBits outBits κ C⟩
  intro q s _ a s' hs'
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x with
      | commit b =>
        cases hst : s.status with
        | idle =>
          simp only [honestStep, ↓reduceIte, hst, PMF.bind_apply]
          refine tsum_congr fun r => ?_
          cases hlook : s.cache.lookup (b, r) with
          | none => simp
          | some h =>
            have h0 : ((dyadicSample outBits κ).eval.map fun h' =>
                ((none : Option CommitmentOutput),
                  { s with status := .pending b h' r, opened := false })) (a, s') = 0 := by
              rw [PMF.apply_eq_zero_iff]; intro hm
              simp only [PMF.mem_support_map_iff] at hm
              obtain ⟨h', _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
              exact hs' (by simp [badG, hlook])
            have h1 : (PMF.pure ((none : Option CommitmentOutput),
                { s with status := .pending b h r, opened := false })) (a, s') = 0 := by
              rw [PMF.apply_eq_zero_iff]; intro hm
              simp only [PMF.mem_support_pure_iff] at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj hm
              exact hs' (by simp [badG, hlook])
            simp [h0, h1]
        | pending _ _ _ | revealed _ _ _ _ => simp [honestStep, hst]
      | openCom | query => cases hst : s.status <;> simp [honestStep, hst]
    · simp [honestStep]
  · simp [honestStep]
  · cases q <;> simp [honestStep]
  · by_cases hi : i ∈ C
    · simp only [honestStep, hi, ↓reduceIte, PMF.map_apply]
      refine tsum_congr fun p => ?_
      rcases p with ⟨v, s₁⟩
      by_cases heq : (a, s') = (.inr (.inr (.inl (some v))), s₁)
      · obtain ⟨_, hss⟩ := Prod.mk.inj heq; subst hss
        rw [honestROEval_agree outBits κ q s v s' hs']
      · simp [heq]
    · simp [honestStep, hi]
  · simp only [honestStep, PMF.map_apply]
    refine tsum_congr fun p => ?_
    rcases p with ⟨v, s₁⟩
    by_cases heq : (a, s') = (.inr (.inr (.inr v)), s₁)
    · obtain ⟨_, hss⟩ := Prod.mk.inj heq; subst hss
      rw [honestROEval_agree outBits κ q s v s' hs']
    · simp [heq]

end Cslib.Crypto.Protocols.UC

end
