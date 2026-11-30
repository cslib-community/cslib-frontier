/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Honest-Committer Game Hops `RealFn`, `G₀`, `G₁`, and `G₂`

This module defines the intermediate games `RealFn`, `G₀`, `G₁`, and `G₂` used to prove
honest-committer UC security (`0 ∉ C`) of `roCommitProtocol` against `fcom` and `roCommitSim`:

1. `real_to_g0`: the real execution has the output distribution of the game `G₀`. The proof
   goes through a private game `RealFn`, which replaces the association-list random oracle
   cache with its lookup function. `G₀` holds the honest committer's pair `((b, r), h)` in a
   side slot (`HonestStatus.pending`) until the first reveal (`readOpen` or honest-receiver
   `deliverOpen` after `openCom`), while still answering random-oracle queries at `(b, r)`
   with `h`.
2. `g1_g0_identicalUntilBad`: proves `G₁` (`honestStep false`) and `G₀` (`honestStep true`) are
   `ProbOracleComp.IdenticalUntilBad` with respect to `badG`.
3. `G2State`, `g2Step`, `G2Inv`, `g2Relate`: ghost-instrumented ideal game and lazy-sampling
   relation.

The `G₂`-to-ideal equivalence, `G₂`-to-`G₁` simulation, bad-event bound, and main honest-committer
theorem are completed in `HonestCommitter.lean`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped ENNReal NNReal

private theorem lookup_cons_fn (q : ROCommitQuery) (v : ℕ) (l : List (ROCommitQuery × ℕ)) :
    (fun q' => ((q, v) :: l).lookup q') = fun q' => if q' = q then some v else l.lookup q' := by
  funext q'
  by_cases h : q' = q
  · subst h; simp [List.lookup]
  · simp [List.lookup, h, beq_false_of_ne h]

/-- If `(b, r)` is present in the random-oracle cache, then `r` appears among its cached salts. -/
theorem mem_map_snd_of_lookup_isSome {b : Bool} {r : ℕ}
    {cache : List (ROCommitQuery × ℕ)} (h : (cache.lookup (b, r)).isSome = true) :
    r ∈ cache.map (fun ⟨⟨_, r'⟩, _⟩ => r') := by
  induction cache with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨⟨b', r'⟩, v⟩
    by_cases heq : ((b, r) == (b', r')) = true
    · have hpair : (b, r) = (b', r') := beq_iff_eq.mp heq
      cases hpair
      exact List.mem_cons_self
    · simp only [List.lookup, heq] at h
      exact List.mem_cons_of_mem _ (ih h)

/-! ### Hop 1: Function-table random oracle `RealFn` -/

/-- State of the function-table real game `RealFn`. -/
private abbrev RealFnState : Type :=
  (CommitterState ℕ ROCommitQuery × ROReceiverState) × (ROCommitQuery → Option ℕ)

/-- Lookup-function random-oracle memoization step for `RealFn`. -/
private noncomputable def memoizeFn (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    (roFn : ROCommitQuery → Option ℕ) : PMF (ℕ × (ROCommitQuery → Option ℕ)) :=
  match roFn q with
  | some v => PMF.pure (v, roFn)
  | none => (dyadicSample outBits κ).eval.map fun v =>
      (v, fun q' => if q' = q then some v else roFn q')

private theorem memoize_map_lookup (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    (cache : List (ROCommitQuery × ℕ)) :
    (memoize (fun _ => (dyadicSample outBits κ).eval) q cache).map
        (fun (v, c') => (v, fun q' => c'.lookup q')) =
      memoizeFn outBits κ q (fun q' => cache.lookup q') := by
  cases h : cache.lookup q with
  | some v =>
    rw [memoize_of_some _ _ _ _ h]
    simp only [memoizeFn, h]
    exact PMF.pure_map _ _
  | none =>
    rw [memoize_of_none _ _ _ h]
    simp only [memoizeFn, h]
    erw [PMF.map_comp]
    congr 1
    funext v
    exact Prod.ext rfl (lookup_cons_fn q v cache)

/-- One-step transition of the function-table real game `RealFn`. -/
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
          (memoizeFn outBits κ (b, r) roFn).map fun (h, roFn') =>
            (none, ((.committed h (b, r), sR), roFn'))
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
            (memoizeFn outBits κ o roFn).map fun (v, roFn') =>
              (.inr (.inl .ack), ((sC, if v = h then .opened o.1 else .committed h), roFn'))
          else PMF.pure (.inr (.inl .ack), s)
        | _ => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, q)))) =>
    if i ∈ C then
      (memoizeFn outBits κ q roFn).map fun (v, roFn') =>
        (.inr (.inr (.inl (some v))), (party, roFn'))
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr q))) =>
    (memoizeFn outBits κ q roFn).map fun (v, roFn') =>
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
    eval_machine_run_of_pure_init _ _ (closeEval_real_init saltBits outBits κ C)]
  let rep : ((CommitterState ℕ ROCommitQuery × ROReceiverState) ×
      RandomOracleState ROCommitQuery ℕ) → RealFnState :=
    fun st => (st.1, fun q => st.2.cache.lookup q)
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
            rw [← memoize_map_lookup]; erw [PMF.map_comp, PMF.map_comp]; rfl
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
          erw [closeEval_statePure]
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
                rw [← memoize_map_lookup]; erw [PMF.map_comp, PMF.map_comp]; rfl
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
        rw [← memoize_map_lookup]; erw [PMF.map_comp, PMF.map_comp]; rfl
      · simp only [hi, ↓reduceIte, realFnStep, rep]; exact PMF.pure_map _ _
    · erw [closeEval_real_roBackdoor]
      simp only [realFnStep, rep]
      rw [← memoize_map_lookup]; erw [PMF.map_comp, PMF.map_comp]; rfl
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
def badG (s : HonestState) : Prop :=
  match s.status with
  | .idle => False
  | .pending b _ r => (s.cache.lookup (b, r)).isSome = true
  | .revealed _ _ _ badF => badF = true

instance (s : HonestState) : Decidable (badG s) := by
  unfold badG
  cases s.status <;> infer_instance

/-- Random-oracle query handler for `G₀` (`useSecret = true`) and `G₁` (`useSecret = false`). -/
noncomputable def honestROEval (useSecret : Bool) (outBits : ℕ → ℕ) (κ : ℕ)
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
noncomputable def honestStep (useSecret : Bool) (saltBits outBits : ℕ → ℕ) (κ : ℕ)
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

private def repG0 (s : HonestState) : RealFnState :=
  let sC : CommitterState ℕ ROCommitQuery :=
    match s.status with
    | .idle => .idle
    | .pending b h r | .revealed b h r _ =>
      if s.opened then .opened h (b, r) else .committed h (b, r)
  let roFn : ROCommitQuery → Option ℕ :=
    match s.status with
    | .pending b h r => fun q => if q = (b, r) then some h else s.cache.lookup q
    | _ => fun q => s.cache.lookup q
  ((sC, s.recState), roFn)

private def G0Inv (s : HonestState) : Prop :=
  match s.status with
  | .idle => True
  | .pending b h r => ∀ v, s.cache.lookup (b, r) = some v → v = h
  | .revealed b h r _ => s.cache.lookup (b, r) = some h

private theorem repG0_roFn_eq_of_pending (s : HonestState) (b : Bool) (h r : ℕ) :
    (fun q => if q = (b, r) then some h else s.cache.lookup q) =
      fun q => (((b, r), h) :: s.cache).lookup q :=
  (lookup_cons_fn (b, r) h s.cache).symm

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
      memoizeFn outBits κ q (repG0 s).2 := by
  cases hlook : s.cache.lookup q with
  | some v =>
    cases hst : s.status with
    | idle | revealed _ _ _ _ =>
      simp only [honestROEval, hlook, repG0, hst, memoizeFn, PMF.pure_map]
    | pending b h r =>
      by_cases hq : q = (b, r)
      · subst hq
        simp only [G0Inv, hst] at hinv
        have hvh : v = h := hinv v hlook
        subst hvh
        simp only [honestROEval, hlook, repG0, hst, ↓reduceIte, memoizeFn, PMF.pure_map]
      · simp only [honestROEval, hlook, repG0, hst, hq, ↓reduceIte, memoizeFn, PMF.pure_map]
  | none =>
    cases hst : s.status with
    | idle =>
      simp only [honestROEval, hlook, hst, repG0, memoizeFn, PMF.map_comp]
      congr 1; funext v; exact Prod.ext rfl (lookup_cons_fn q v s.cache)
    | revealed b h r badF =>
      simp only [honestROEval, hlook, hst, repG0, memoizeFn, PMF.map_comp]
      congr 1; funext v; exact Prod.ext rfl (lookup_cons_fn q v s.cache)
    | pending b h r =>
      by_cases hq : q = (b, r)
      · subst hq
        simp only [honestROEval, hlook, hst, Bool.true_and, beq_self_eq_true, ↓reduceIte,
          repG0, memoizeFn, PMF.pure_map]
        congr 1; refine Prod.ext rfl ?_; funext q'
        by_cases hqq : q' = (b, r)
        · simp [hqq]
        · simp [hqq, List.lookup, beq_false_of_ne hqq]
      · simp only [honestROEval, hlook, hst, Bool.true_and, beq_iff_eq, hq, ↓reduceIte,
          repG0, memoizeFn, PMF.map_comp]
        congr 1; funext v; refine Prod.ext rfl ?_; funext q'
        by_cases h1 : q' = (b, r) <;> by_cases h2 : q' = q
        · exact absurd (h1.symm.trans h2) (Ne.symm hq)
        · subst h1; simp [h2]
        · subst h2; simp [h1, List.lookup]
        · simp [h1, h2, List.lookup, beq_false_of_ne h2]

/-- Game `G₀` (`honestStep true`) produces the same output distribution as `RealFn` on every
program. -/
private theorem g0_to_realFn {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp ROExecSpec α) :
    (ProbOracleComp.runWith (honestStep true saltBits outBits κ C) prog {}).map Prod.fst =
      (ProbOracleComp.runWith (realFnStep saltBits outBits κ C) prog
        ((.idle, .waiting), fun _ => none)).map Prod.fst := by
  have hpres : ∀ q s, G0Inv s →
      ∀ a s', (a, s') ∈ (honestStep true saltBits outBits κ C q s).support → G0Inv s' := by
    intro q s hinv a s' hm
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · cases x with
        | commit b =>
          cases hst : s.status with
          | idle =>
            simp only [honestStep, ↓reduceIte, hst, PMF.mem_support_bind_iff] at hm
            obtain ⟨r, _, hm⟩ := hm
            cases hlook : s.cache.lookup (b, r) with
            | some h =>
              simp only [hlook, PMF.mem_support_pure_iff] at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj hm
              intro v hv; rw [hlook] at hv; exact Option.some.inj hv.symm
            | none =>
              simp only [hlook, PMF.mem_support_map_iff] at hm
              obtain ⟨h, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
              intro v hv; simp [hlook] at hv
          | pending _ _ _ | revealed _ _ _ _ =>
            simp only [honestStep, ↓reduceIte, hst, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
        | openCom =>
          cases hst : s.status with
          | idle =>
            simp only [honestStep, ↓reduceIte, hst, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
          | pending _ _ _ | revealed _ _ _ _ =>
            simp only [honestStep, ↓reduceIte, hst, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; simpa only [G0Inv, hst] using hinv
        | query =>
          cases hst : s.status <;> (
            simp only [honestStep, ↓reduceIte, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv)
      · by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [honestStep, one_ne_zero, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
        · cases x <;> cases hrec : s.recState <;> (
            simp only [honestStep, one_ne_zero, h1c, ↓reduceIte, hrec,
              PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv)
    · simp only [honestStep, PMF.mem_support_pure_iff] at hm
      obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
    · cases q with
      | readCommit =>
        cases hst : s.status <;> (
          simp only [honestStep, hst, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv)
      | readOpen =>
        cases hop : s.opened with
        | true =>
          cases hst : s.status with
          | pending b h r =>
            simp only [honestStep, hop, hst, ↓reduceIte, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm
            simp [G0Inv, List.lookup]
          | idle | revealed _ _ _ _ =>
            simp only [honestStep, hop, hst, ↓reduceIte, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
        | false =>
          simp only [honestStep, hop, Bool.false_eq_true, ↓reduceIte,
            PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
      | deliverCommit c =>
        by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [honestStep, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
        · cases hrec : s.recState <;> cases hst : s.status with
          | idle =>
            simp only [honestStep, h1c, ↓reduceIte, hrec, hst, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
          | pending _ _ _ | revealed _ _ _ _ =>
            simp only [honestStep, h1c, ↓reduceIte, hrec, hst, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; simpa only [G0Inv, hst] using hinv
      | deliverOpen o =>
        by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [honestStep, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
        · cases hrec : s.recState with
          | waiting | opened _ =>
            simp only [honestStep, h1c, ↓reduceIte, hrec, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
          | committed hRec =>
            cases hop : s.opened with
            | true =>
              cases hst : s.status with
              | pending b h r =>
                by_cases hoo : o = (b, r) <;> (
                  simp only [honestStep, h1c, hrec, hop, hst, hoo, ↓reduceIte,
                    PMF.mem_support_pure_iff] at hm
                  obtain ⟨_, rfl⟩ := Prod.mk.inj hm
                  simp [G0Inv, List.lookup])
              | revealed b h r badF =>
                by_cases hoo : o = (b, r) <;> (
                  simp only [honestStep, h1c, hrec, hop, hst, hoo, ↓reduceIte,
                    PMF.mem_support_pure_iff] at hm
                  obtain ⟨_, rfl⟩ := Prod.mk.inj hm
                  simp only [G0Inv, hst] at hinv ⊢; exact hinv)
              | idle =>
                simp only [honestStep, h1c, hrec, hop, hst, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
            | false =>
              simp only [honestStep, h1c, hrec, hop, Bool.false_eq_true, ↓reduceIte,
                PMF.mem_support_pure_iff] at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
    · by_cases hi : i ∈ C
      · simp only [honestStep, hi, ↓reduceIte, PMF.mem_support_map_iff] at hm
        obtain ⟨⟨v, s₁⟩, hm₁, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        exact honestROEval_true_preserves hinv (v, s₁) hm₁
      · simp only [honestStep, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hinv
    · simp only [honestStep, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨v, s₁⟩, hm₁, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact honestROEval_true_preserves hinv (v, s₁) hm₁
  have hro_lift : ∀ {β : Type} (f : ℕ → β) (q : ROCommitQuery) (s : HonestState), G0Inv s →
      (honestROEval true outBits κ q s).map (fun (v, s') => (f v, repG0 s')) =
        (memoizeFn outBits κ q (repG0 s).2).map (fun (v, roFn') => (f v, ((repG0 s).1, roFn'))) :=
    by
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
              simp only [memoizeFn, hlook, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
              congr 1; refine Prod.ext rfl ?_; refine Prod.ext rfl ?_; funext q'
              by_cases hq : q' = (b, r) <;> simp [hq, hlook]
            | none =>
              simp only [memoizeFn, hlook, PMF.map_comp]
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
            exact (repG0_roFn_eq_of_pending s b h r).symm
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
                  simp only [memoizeFn, ↓reduceIte, PMF.pure_map]
                  congr 1; refine Prod.ext rfl ?_; refine Prod.ext rfl ?_
                  exact (repG0_roFn_eq_of_pending s b h r).symm
                · simp only [honestStep, realFnStep, repG0, h1c, hrec, hop, hst, hoo, ↓reduceIte,
                    PMF.pure_map]
                  congr 1; refine Prod.ext rfl ?_; refine Prod.ext rfl ?_
                  exact (repG0_roFn_eq_of_pending s b h r).symm
              | revealed b h r badF =>
                by_cases hoo : o = (b, r)
                · subst hoo
                  have hlook : s.cache.lookup (b, r) = some h := by simpa [G0Inv, hst] using hinv
                  simp only [honestStep, realFnStep, repG0, h1c, hrec, hop, hst, ↓reduceIte,
                    PMF.pure_map]
                  simp only [memoizeFn, hlook, PMF.pure_map]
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

private theorem honestStep_absorb (useSecret : Bool) (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : HonestState) (hs : badG s) :
    ∀ x ∈ (honestStep useSecret saltBits outBits κ C q s).support, badG x.2 := by
  intro ⟨a, s'⟩ hm
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x with
      | commit b =>
        cases hst : s.status with
        | idle => simp [badG, hst] at hs
        | pending _ _ _ | revealed _ _ _ _ =>
          simp only [honestStep, ↓reduceIte, hst, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
      | openCom =>
        cases hst : s.status with
        | idle => simp [badG, hst] at hs
        | pending _ _ _ | revealed _ _ _ _ =>
          simp only [honestStep, ↓reduceIte, hst, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; simpa only [badG, hst] using hs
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
        | idle => simp [badG, hst] at hs
        | pending b h r =>
          simp only [honestStep, hop, hst, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm
          simpa [badG, hst] using hs
        | revealed _ _ _ _ =>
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
      · cases hrec : s.recState <;> cases hst : s.status with
        | idle => simp [badG, hst] at hs
        | pending _ _ _ | revealed _ _ _ _ =>
          simp only [honestStep, h1c, ↓reduceIte, hrec, hst, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; simpa only [badG, hst] using hs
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
            | idle => simp [badG, hst] at hs
            | pending b h r =>
              by_cases hoo : o = (b, r) <;> (
                simp only [honestStep, h1c, hrec, hop, hst, hoo, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm
                simpa [badG, hst] using hs)
            | revealed b h r badF =>
              by_cases hoo : o = (b, r) <;> (
                simp only [honestStep, h1c, hrec, hop, hst, hoo, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm
                simp only [badG, hst] at hs ⊢; exact hs)
          | false =>
            simp only [honestStep, h1c, hrec, hop, Bool.false_eq_true, ↓reduceIte,
              PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
  · by_cases hi : i ∈ C
    · simp only [honestStep, hi, ↓reduceIte, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨v, s₁⟩, hm₁, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact honestROEval_absorb useSecret outBits κ q s hs (v, s₁) hm₁
    · simp only [honestStep, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm
      obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
  · simp only [honestStep, PMF.mem_support_map_iff] at hm
    obtain ⟨⟨v, s₁⟩, hm₁, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    exact honestROEval_absorb useSecret outBits κ q s hs (v, s₁) hm₁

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

/-! ### Hop 4 definitions: Ghost-instrumented ideal game `G₂` and lazy-sampling relation -/

/-- State of the ghost-instrumented ideal game `G₂`, pairing the simulator and ideal commitment
functionality states with the ghost bit `badAtReveal` recorded at first opening reveal. -/
structure G2State : Type where
  /-- Simulator state. -/
  sim : ROCommitSimState := {}
  /-- Ideal commitment functionality state. -/
  fcomState : CommitmentState := .idle
  /-- Ghost bit recording whether the sampled `(b, r)` collided with the cache at reveal. -/
  badAtReveal : Bool := false
  deriving DecidableEq

/-- Single-step handler of the ghost-instrumented ideal game `G₂` for honest committer `0 ∉ C`. -/
noncomputable def g2Step (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : G2State) : PMF (ROExecSpec q × G2State) :=
  match q with
  | .inl (i, x) =>
    if i = 0 then
      match x, s.fcomState with
      | .commit b, .idle => PMF.pure (none, { s with fcomState := .committed b false })
      | .openCom, .active b ph =>
        PMF.pure (none, { s with fcomState := .active b { ph with opened := true } })
      | _, _ => PMF.pure (none, s)
    else
      if (1 : Fin 2) ∈ C then PMF.pure (none, s)
      else match x, s.fcomState with
        | .query, .active b ph =>
          if ph.openDelivered then PMF.pure (some (.opened b), s)
          else if ph.recDelivered then PMF.pure (some .receipt, s)
          else PMF.pure (none, s)
        | _, _ => PMF.pure (none, s)
  | .inr (.inl _) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .readCommit)) =>
    match s.sim.simCommit with
    | some h => PMF.pure (.inr (.inl (.commitMsg (some h))), s)
    | none =>
      match s.fcomState with
      | .idle => PMF.pure (.inr (.inl (.commitMsg none)), s)
      | .active _ _ =>
        (dyadicSample outBits κ).eval.map fun h =>
          (.inr (.inl (.commitMsg (some h))), { s with sim := { s.sim with simCommit := some h } })
  | .inr (.inr (.inl .readOpen)) =>
    match s.sim.simOpen with
    | some o => PMF.pure (.inr (.inl (.openMsg (some o))), s)
    | none =>
      match s.fcomState with
      | .active b ph =>
        if ph.opened then
          match s.sim.simCommit with
          | some h =>
            (dyadicSample saltBits κ).eval.map fun r =>
              (.inr (.inl (.openMsg (some (b, r)))),
                { s with
                  sim := { s.sim with cache := ((b, r), h) :: s.sim.cache, simOpen := some (b, r) }
                  badAtReveal := (s.sim.cache.lookup (b, r)).isSome })
          | none =>
            (dyadicSample outBits κ).eval.bind fun h =>
              (dyadicSample saltBits κ).eval.map fun r =>
                (.inr (.inl (.openMsg (some (b, r)))),
                  { s with
                    sim := { s.sim with
                      cache := ((b, r), h) :: s.sim.cache
                      simCommit := some h
                      simOpen := some (b, r) }
                    badAtReveal := (s.sim.cache.lookup (b, r)).isSome })
        else PMF.pure (.inr (.inl (.openMsg none)), s)
      | .idle => PMF.pure (.inr (.inl (.openMsg none)), s)
  | .inr (.inr (.inl (.deliverCommit c))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match s.sim.recState with
      | .waiting =>
        match s.sim.simCommit with
        | some h =>
          if c = h then
            let sF' : CommitmentState :=
              match s.fcomState with
              | .active b ph => .active b { ph with recDelivered := true }
              | .idle => .idle
            PMF.pure (.inr (.inl .ack),
              { s with sim := { s.sim with recState := .committed c }, fcomState := sF' })
          else PMF.pure (.inr (.inl .ack), s)
        | none =>
          match s.fcomState with
          | .active b ph =>
            (dyadicSample outBits κ).eval.map fun h =>
              let sim₁ := { s.sim with simCommit := some h }
              if c = h then
                (.inr (.inl .ack),
                  { s with
                    sim := { sim₁ with recState := .committed c }
                    fcomState := .active b { ph with recDelivered := true } })
              else (.inr (.inl .ack), { s with sim := sim₁ })
          | .idle => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (.deliverOpen o))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match s.sim.recState with
      | .committed hRec =>
        match s.sim.simOpen with
        | some o' =>
          if o = o' then
            let sF' : CommitmentState :=
              match s.fcomState with
              | .active b ph =>
                if ph.opened && ph.recDelivered then
                  .active b { ph with openDelivered := true }
                else .active b ph
              | .idle => .idle
            PMF.pure (.inr (.inl .ack),
              { s with sim := { s.sim with recState := .opened }, fcomState := sF' })
          else PMF.pure (.inr (.inl .ack), s)
        | none =>
          match s.fcomState with
          | .active b ph =>
            if ph.opened then
              (dyadicSample saltBits κ).eval.map fun r =>
                let sim₁ : ROCommitSimState :=
                  { s.sim with
                    cache := ((b, r), hRec) :: s.sim.cache
                    simOpen := some (b, r) }
                let badF := (s.sim.cache.lookup (b, r)).isSome
                if o = (b, r) then
                  let sF' : CommitmentState :=
                    if ph.opened && ph.recDelivered then
                      .active b { ph with openDelivered := true }
                    else .active b ph
                  (.inr (.inl .ack),
                    { sim := { sim₁ with recState := .opened }
                      fcomState := sF'
                      badAtReveal := badF })
                else (.inr (.inl .ack), { s with sim := sim₁, badAtReveal := badF })
            else PMF.pure (.inr (.inl .ack), s)
          | .idle => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, q)))) =>
    if i ∈ C then
      (memoize (fun _ => (dyadicSample outBits κ).eval) q s.sim.cache).map fun (v, cache') =>
        (.inr (.inr (.inl (some v))), { s with sim := { s.sim with cache := cache' } })
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr q))) =>
    (memoize (fun _ => (dyadicSample outBits κ).eval) q s.sim.cache).map fun (v, cache') =>
      (.inr (.inr (.inr v)), { s with sim := { s.sim with cache := cache' } })

/-- Reachable state invariant of `G₂` relating simulator and ideal functionality states. -/
def G2Inv (C : Finset (Fin 2)) (s : G2State) : Prop :=
  (s.fcomState = .idle →
    s.sim.simCommit = none ∧ s.sim.simOpen = none ∧ s.sim.recState = .waiting) ∧
  (∀ b ph, s.fcomState = .active b ph →
    (ph.opened = false → s.sim.simOpen = none) ∧
    (∀ o, s.sim.simOpen = some o → o.1 = b ∧ s.sim.simCommit.isSome = true) ∧
    (s.sim.recState = .opened → s.sim.simOpen.isSome = true) ∧
    ((1 : Fin 2) ∈ C →
      s.sim.recState = .waiting ∧ ph.recDelivered = false ∧ ph.openDelivered = false) ∧
    ((1 : Fin 2) ∉ C →
      (s.sim.recState = .waiting ↔ ph.recDelivered = false ∧ ph.openDelivered = false) ∧
      (∀ hRec, s.sim.recState = .committed hRec →
        s.sim.simCommit = some hRec ∧ ph.recDelivered = true ∧ ph.openDelivered = false) ∧
      (s.sim.recState = .opened →
        ph.opened = true ∧ ph.recDelivered = true ∧ ph.openDelivered = true)))

/-- Map a simulator receiver delivery state to the honest receiver's local state given bit `b`. -/
def simRecToRO (b : Bool) : ROCommitSimRec → ROReceiverState
  | .waiting => .waiting
  | .committed hRec => .committed hRec
  | .opened => .opened b

/-- Probabilistic state relation coupling `G₂` to `G₁` by lazily sampling the unrevealed
honest commitment digest `h` and/or salt `r`. -/
noncomputable def g2Relate (saltBits outBits : ℕ → ℕ) (κ : ℕ) (s : G2State) :
    PMF HonestState :=
  match s.fcomState with
  | .idle =>
    PMF.pure { cache := s.sim.cache, status := .idle, opened := false, recState := .waiting }
  | .active b phase =>
    match s.sim.simCommit, s.sim.simOpen with
    | none, _ =>
      (dyadicSample saltBits κ).eval.bind fun r =>
        (dyadicSample outBits κ).eval.map fun h =>
          { cache := s.sim.cache, status := .pending b h r,
            opened := phase.opened, recState := .waiting }
    | some h, none =>
      (dyadicSample saltBits κ).eval.map fun r =>
        { cache := s.sim.cache, status := .pending b h r,
          opened := phase.opened, recState := simRecToRO b s.sim.recState }
    | some h, some o =>
      PMF.pure
        { cache := s.sim.cache, status := .revealed b h o.2 s.badAtReveal,
          opened := phase.opened, recState := simRecToRO b s.sim.recState }

/-- Lazy random-oracle memoization in `G₂` commutes with `g2Relate` into `G₁`'s `honestROEval`. -/
theorem g2Relate_ro_comm {β : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (wrap : ℕ → β) (q : ROCommitQuery) (s : G2State) :
    ((memoize (fun _ => (dyadicSample outBits κ).eval) q s.sim.cache).map fun (v, cache') =>
        (wrap v, { s with sim := { s.sim with cache := cache' } })).bind
        (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)) =
      (g2Relate saltBits outBits κ s).bind fun hs =>
        (honestROEval false outBits κ q hs).map fun (v, hs') => (wrap v, hs') := by
  cases hlook : s.sim.cache.lookup q with
  | some v =>
    simp only [memoize, hlook]
    cases hf : s.fcomState with
    | idle =>
      simp only [g2Relate, honestROEval, hf, hlook, PMF.map, PMF.pure_bind,
        PMF.monad_pure_eq_pure, Function.comp_apply]
    | active b₀ ph =>
      cases hsc : s.sim.simCommit <;> cases hso : s.sim.simOpen <;>
        simp only [g2Relate, honestROEval, hf, hsc, hso, hlook, PMF.map, PMF.bind_bind,
          PMF.pure_bind, PMF.monad_pure_eq_pure, Function.comp_apply]
  | none =>
    simp only [memoize, hlook]
    cases hf : s.fcomState with
    | idle =>
      simp only [g2Relate, honestROEval, hf, hlook, PMF.map, PMF.bind_bind, PMF.pure_bind,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_apply]
    | active b₀ ph =>
      cases hsc : s.sim.simCommit with
      | none =>
        simp only [g2Relate, honestROEval, hf, hsc, hlook, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, Function.comp_apply]
        rw [PMF.bind_comm]
        exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)
      | some h =>
        cases hso : s.sim.simOpen with
        | none =>
          simp only [g2Relate, honestROEval, hf, hsc, hso, hlook, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_apply]
          exact PMF.bind_comm _ _ _
        | some o =>
          simp only [g2Relate, honestROEval, hf, hsc, hso, hlook, PMF.map, PMF.bind_bind,
            PMF.pure_bind, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_apply]

/-- A pure no-op step on both sides trivially preserves `g2Relate`. -/
theorem g2Relate_pure_noop {β : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (a : β) (s : G2State) (f : HonestState → PMF (β × HonestState))
    (hf : ∀ hs, f hs = PMF.pure (a, hs)) :
    (PMF.pure (a, s)).bind
        (fun (a', s') => (g2Relate saltBits outBits κ s').map (a', ·)) =
      (g2Relate saltBits outBits κ s).bind f := by
  simp only [PMF.pure_bind, PMF.map]
  exact congrArg (PMF.bind _) (funext fun hs => (hf hs).symm)

/-- Under `G2Inv C`, an active state with `simCommit = none` has `simOpen = none` and
`recState = .waiting`. -/
theorem g2Inv_none_aux {C : Finset (Fin 2)} {s : G2State} {b₀ : Bool}
    {ph : CommitmentPhase} (hinv : G2Inv C s) (hf : s.fcomState = .active b₀ ph)
    (hsc : s.sim.simCommit = none) : s.sim.simOpen = none ∧ s.sim.recState = .waiting := by
  obtain ⟨_, h2, h3, h4, h5⟩ := hinv.2 b₀ ph hf
  have hso : s.sim.simOpen = none := by
    cases hso' : s.sim.simOpen with
    | none => rfl
    | some o => have := (h2 o hso').2; simp [hsc] at this
  refine ⟨hso, ?_⟩
  by_cases h1c : (1 : Fin 2) ∈ C
  · exact (h4 h1c).1
  · cases hr : s.sim.recState with
    | waiting => rfl
    | committed hRec => have := ((h5 h1c).2.1 hRec hr).1; simp [hsc] at this
    | opened => have := h3 hr; simp [hso] at this

/-- A single `memoize` query increases the random-oracle cache length by at most one. -/
theorem memoize_length_le {outBits : ℕ → ℕ} {κ : ℕ} {q : ROCommitQuery}
    {cache : List (ROCommitQuery × ℕ)} {v : ℕ} {cache' : List (ROCommitQuery × ℕ)}
    (hm : (v, cache') ∈ (memoize (fun _ => (dyadicSample outBits κ).eval) q cache).support) :
    cache'.length ≤ cache.length + 1 := by
  cases h : cache.lookup q with
  | some v₀ =>
    simp only [memoize_of_some _ _ _ _ h, pure, PMF.mem_support_pure_iff] at hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj hm; omega
  | none =>
    simp only [memoize_of_none _ _ _ h, bind, pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hm
    obtain ⟨v₀, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq; simp

/-- Potential function bounding the bad-event probability of an unrevealed `G₂` execution with `n`
remaining environment queries. -/
def g2Pot (s : G2State) (n : ℕ) : ℕ :=
  match s.fcomState with
  | .idle => if n = 0 then 0 else s.sim.cache.length + (n - 1)
  | .active _ _ => s.sim.cache.length + n

/-- If a `G₂` step does not grow the cache, the potential decreases as one query is consumed. -/
theorem g2Pot_le_of_cache_le {s s' : G2State} {m : ℕ}
    (hlen : s'.sim.cache.length ≤ s.sim.cache.length) :
    g2Pot s' m ≤ g2Pot s (m + 1) := by
  cases h : s.fcomState <;> cases h' : s'.fcomState <;> cases m <;>
    simp only [g2Pot, h, h', Nat.add_one_ne_zero, ↓reduceIte] <;> omega

/-- If a `G₂` step preserves `fcomState` and grows the cache by at most one, the potential does not
increase as one query is consumed. -/
theorem g2Pot_le_of_fcom_eq {s s' : G2State} {m : ℕ}
    (hf : s'.fcomState = s.fcomState) (hlen : s'.sim.cache.length ≤ s.sim.cache.length + 1) :
    g2Pot s' m ≤ g2Pot s (m + 1) := by
  cases h : s.fcomState <;> cases m <;>
    simp only [g2Pot, hf, h, Nat.add_one_ne_zero, ↓reduceIte] <;> omega

end Cslib.Crypto.Protocols.UC

end
