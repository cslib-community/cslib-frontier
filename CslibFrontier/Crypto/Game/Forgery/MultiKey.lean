/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Forgery.VerificationQueries
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Vector.Perm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# The multi-key MAC verification game

The multi-key verification game of [BonehShoup2023], Exercise 6.3(a), printed pp. 246–247,
at a fixed count or after the adversary chooses a positive count. The challenger samples
independent secret keys and uses each query's index to select its key. Freshness is
relative to signing replies under that index. Lean's `vqOracle` returns a verification verdict
on every pair and counts only fresh accepted pairs as wins. Attack Game 6.2 (printed p. 221)
admits only verification pairs absent from the signing log. The exercise lets the adversary
choose the key count before its queries. The setup experiment makes that choice before drawing
the keys and retains the continuation chosen with it.

Recording the slot of the first fresh accepted verification gives the event used in the
guessing argument of part (b). Guessing that slot costs precisely the number of keys.

## Main definitions

* `Cslib.Crypto.multiKeyVqForgeExperiment`: run the verification-query game with independent keys
  on indexed messages.
* `Cslib.Crypto.vqForgerAtKey`: direct a single-key program's signing and verification requests
  to one slot of the multi-key oracle.
* `Cslib.Crypto.multiKeyVqFirstWinExperiment`: record the first winning slot, if any.
* `Cslib.Crypto.multiKeyVqSlotExperiment`: win when a fresh accepted verification uses a
  specified slot.
* `Cslib.Crypto.multiKeyVqToSingleForgerAt`: forward a specified slot to a single-key challenger.
* `Cslib.Crypto.multiKeyVqToSingleForger`: choose the forwarded slot uniformly and sample
  the other keys independently, stopping at the first fresh accepted verification.
* `Cslib.Crypto.multiKeyVqToSingleDyadicForger`: draw a slot using a bounded number of fair
  bits, returning immediately when the draw is outside the slot range.
* `Cslib.Crypto.multiKeyVqForgeExperimentWithSetup`: let the adversary choose a positive
  key count and its continuation before generating keys.
* `Cslib.Crypto.multiKeyVqToSingleForgerWithSetup`: run the same setup in a single-key reduction.

## Main results

* `Cslib.Crypto.eval_multiKeyVqForgeExperiment_one`: the one-key experiment on an embedded forger
  has the same Boolean law as the single-key verification-query game.
* `Cslib.Crypto.eval_multiKeyVqFirstWinExperiment_isSome`: forgetting the winning slot recovers
  the Boolean law of the multi-key game.
* `Cslib.Crypto.multiKeyVqForgeExperiment_eq_mul_firstWinGuess`: the exact probability loss of
  an independent uniform guess of the first winning slot.
* `Cslib.Crypto.eval_vqForgeExperiment_multiKeyVqToSingleForgerAt`: the fixed-slot reduction
  has the same win law as monitoring that slot in the multi-key game.
* `Cslib.Crypto.multiKeyVqForgeExperiment_eq_mul_single`: the multi-key win probability is
  the number of slots times the stopping reduction's win probability.
* `Cslib.Crypto.multiKeyVqForgeExperiment_eq_mul_singleDyadic`: the corresponding exact law
  with the power-of-two sampling range as the factor.
* `Cslib.Crypto.isCostBounded_multiKeyVqToSingleForger`: the reduction preserves pathwise
  budgets for weighted signing and verification calls.
* `Cslib.Crypto.multiKeyVqForgeExperimentWithSetup_le_mul_single`: a cap on the chosen key
  count bounds the loss of the reduction with setup.
* `Cslib.Crypto.isCostBounded_multiKeyVqToSingleForgerWithSetup`: a shared query budget on the
  possible continuations bounds the reduction with setup.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.14, Exercise 6.3.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability
open scoped ENNReal

/-- The adversary addresses each signing and verification request to a slot of `Fin count`.
The challenger draws one key per slot and uses the slot as part of the signing log's message
so that previous replies affect freshness only within their slot. -/
@[expose] def multiKeyVqForgeExperiment {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin count × M) Tag) Unit) : Experiment :=
  vqForgeExperiment (((), ·) <$> OracleComp.replicateFin count keyGen)
    (Signer.ofSign fun keys (i, m) => sign (keys i) m)
    (fun () keys (i, m) tag => verify (keys i) m tag) (fun () => A)

/-- Send all signing and verification requests from a single-key program to slot `i`, preserving
the original replies and private samples. -/
@[expose] def vqForgerAtKey {M Tag : Type} {count : ℕ} (i : Fin count)
    (A : ProbOracleComp (forgeVqSpec M Tag) Unit) :
    ProbOracleComp (forgeVqSpec (Fin count × M) Tag) Unit :=
  ProbOracleComp.simulate (fun
    | .inl m => ProbOracleComp.query (Sum.inl (i, m))
    | .inr (m, tag) => ProbOracleComp.query (Sum.inr ((i, m), tag))) A

/-- Sending every request to the only key slot gives the same success law as the single-key
verification game. -/
theorem eval_multiKeyVqForgeExperiment_one {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool) (A : ProbOracleComp (forgeVqSpec M Tag) Unit) :
    (multiKeyVqForgeExperiment keyGen sign verify (vqForgerAtKey (0 : Fin 1) A)).eval =
      (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign)
        (fun () => verify) (fun () => A)).eval := by
  simp only [multiKeyVqForgeExperiment, vqForgeExperimentWithFreshness, pmf_norm,
    OracleComp.replicateFin_succ,
    OracleComp.replicateFin_zero, ProbOracleComp.eval_runState,
    vqForgerAtKey, ProbOracleComp.runWith_simulate]
  refine congrArg (PMF.bind keyGen.eval) (funext fun k => ?_)
  let tagLog : VqOracleState M Tag → VqOracleState (Fin 1 × M) Tag :=
    fun st => ⟨st.log.map (fun (m, tag) => ((0, m), tag)), st.won⟩
  have h := ProbOracleComp.runWith_map_state
    (oracle := fun q st => (vqOracle (Signer.ofSign sign) (fun () => verify) () k q st).eval)
    (oracle' := fun q => ProbOracleComp.runWith
      (fun q' st => (vqOracle (Signer.ofSign fun keys (i, m) => sign (keys i) m)
        (fun () keys (i, m) tag => verify (keys i) m tag) () (Fin.cons k Fin.elim0) q' st).eval)
      (match q with
      | .inl m => ProbOracleComp.query (Sum.inl ((0 : Fin 1), m))
      | .inr (m, tag) => ProbOracleComp.query (Sum.inr ((0, m), tag))))
    tagLog (fun q st => ?_) A ⟨[], false⟩
  · simpa only [PMF.bind_map, Function.comp_def, tagLog, List.map_nil] using
      (congrArg (fun p : PMF (Unit × VqOracleState (Fin 1 × M) Tag) =>
        p.bind fun x => PMF.pure x.2.won) h).symm
  cases q with
  | inl m =>
    simp [ProbOracleComp.runWith_query, vqOracle, vqOracleWithFreshness, Signer.ofSign, tagLog,
      ProbComp.eval_map,
      PMF.map_comp, Function.comp_def, List.map_append]
  | inr p =>
    rcases p with ⟨m, tag⟩
    simp [ProbOracleComp.runWith_query, vqOracle, vqOracleWithFreshness, tagLog, freshPair]

private structure IndexedVqState (count : ℕ) (M Tag : Type) where
  log : List ((Fin count × M) × Tag)
  winningSlots : List (Fin count)

private def IndexedVqState.toVqState {count : ℕ} {M Tag : Type}
    (st : IndexedVqState count M Tag) : VqOracleState (Fin count × M) Tag :=
  ⟨st.log, st.winningSlots.head?.isSome⟩

private def recordWinningSlots {K M Tag : Type} [Inhabited Tag] [DecidableEq M] [DecidableEq Tag]
    {count : ℕ} (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (keys : Fin count → K) (q : (Fin count × M) ⊕ ((Fin count × M) × Tag))
    (st : IndexedVqState count M Tag) :
    ProbComp (forgeVqSpec (Fin count × M) Tag q × IndexedVqState count M Tag) := do
  -- Reset the Boolean flag to observe whether this request alone wins.
  let (reply, localState) ← vqOracle (Signer.ofSign fun ks (i, m) => sign (ks i) m)
    (fun () ks (i, m) tag => verify (ks i) m tag) () keys q ⟨st.log, false⟩
  let winningSlots := match q with
    | .inl _ => st.winningSlots
    | .inr ((i, _), _) => if localState.won then st.winningSlots ++ [i] else st.winningSlots
  return (reply, ⟨localState.log, winningSlots⟩)

private theorem runWith_map_eq_of_terminal {Query State Result α : Type}
    {spec : Query → Type} (first second : (q : Query) → State → PMF (spec q × State))
    (observe : State → Option Result)
    (agree : ∀ q s, observe s = none → first q s = second q s)
    (firstStable : ∀ q s r, observe s = some r →
      ∀ a t, (a, t) ∈ (first q s).support → observe t = some r)
    (secondStable : ∀ q s r, observe s = some r →
      ∀ a t, (a, t) ∈ (second q s).support → observe t = some r)
    (program : ProbOracleComp spec α) (s : State) :
    (ProbOracleComp.runWith first program s).map (fun x => observe x.2) =
      (ProbOracleComp.runWith second program s).map (fun x => observe x.2) := by
  have settled (oracle : (q : Query) → State → PMF (spec q × State))
      (stable : ∀ q s r, observe s = some r →
        ∀ a t, (a, t) ∈ (oracle q s).support → observe t = some r)
      (program : ProbOracleComp spec α) (s : State) (r : Result) (hs : observe s = some r) :
      (ProbOracleComp.runWith oracle program s).map (fun x => observe x.2) = PMF.pure (some r) :=
    Probability.PMF.map_eq_pure_iff.mpr fun (a, t) h =>
      ProbOracleComp.runWith_invariant oracle (fun st => observe st = some r)
        (fun q st hst => stable q st r hst) program s hs a t h
  induction program using ProbOracleComp.induction generalizing s with
  | pure a => simp only [ProbOracleComp.runWith_pure]
  | sample_bind n next ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun coin => ih coin s)
  | query_bind q next ih =>
    cases hs : observe s with
    | none =>
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
        agree q s hs]
      exact congrArg _ (funext fun (a, t) => ih a t)
    | some r =>
      exact (settled first firstStable _ s r hs).trans (settled second secondStable _ s r hs).symm

private def recordFirstWinningSlot {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (keys : Fin count → K) (q : (Fin count × M) ⊕ ((Fin count × M) × Tag))
    (st : IndexedVqState count M Tag) :
    ProbComp (forgeVqSpec (Fin count × M) Tag q × IndexedVqState count M Tag) :=
  if st.winningSlots.head?.isSome then
    match q with
    | .inl _ => pure (default, st)
    | .inr _ => pure (false, st)
  else recordWinningSlots sign verify keys q st

/-- Run the fixed-count multi-key verification game and return the slot of its first accepted
fresh verification, or `none` if every verification is rejected or a replay. After recording
the slot, the observer supplies local default replies and keeps the recorded slot. -/
def multiKeyVqFirstWinExperiment {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin count × M) Tag) Unit) :
    ProbComp (Option (Fin count)) := do
  let keys ← OracleComp.replicateFin count keyGen
  let (_, st) ← (A.runState (recordFirstWinningSlot sign verify keys)).run ⟨[], []⟩
  return st.winningSlots.head?

private theorem eval_multiKeyVqFirstWinExperiment_continuing {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin count × M) Tag) Unit) :
    (multiKeyVqFirstWinExperiment keyGen sign verify A).eval = (do
      let keys ← OracleComp.replicateFin count keyGen
      let (_, st) ← (A.runState (recordWinningSlots sign verify keys)).run ⟨[], []⟩
      return st.winningSlots.head? : ProbComp (Option (Fin count))).eval := by
  simp only [multiKeyVqFirstWinExperiment, pmf_norm, ProbOracleComp.eval_runState]
  refine congrArg (PMF.bind (ProbComp.eval (OracleComp.replicateFin count keyGen)))
    (funext fun keys => ?_)
  have h := runWith_map_eq_of_terminal
    (fun q st => (recordFirstWinningSlot sign verify keys q st).eval)
    (fun q st => (recordWinningSlots sign verify keys q st).eval)
    (fun st => st.winningSlots.head?) ?_ ?_ ?_ A ⟨[], []⟩
  · simpa only [← PMF.bind_pure_comp, Function.comp_def] using h
  · intro q st h
    simp [recordFirstWinningSlot, h]
  · intro q st r h reply t ht
    cases q <;>
      simp only [recordFirstWinningSlot, h, Option.isSome_some, ite_true, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at ht <;>
      exact (congrArg (fun x => x.2.winningSlots.head?) ht).trans h
  · intro q st r h reply t ht
    cases q with
    | inl pair =>
      rcases pair with ⟨i, m⟩
      simp only [recordWinningSlots, vqOracle, vqOracleWithFreshness, pmf_norm,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ht
      obtain ⟨tag, -, heq⟩ := ht
      exact (congrArg (fun x => x.2.winningSlots.head?) heq).trans h
    | inr pair =>
      rcases pair with ⟨⟨i, m⟩, tag⟩
      simp only [recordWinningSlots, vqOracle, vqOracleWithFreshness, pmf_norm, Bool.false_or,
        PMF.mem_support_pure_iff] at ht
      rw [congrArg (fun x => x.2.winningSlots.head?) ht]
      split <;> simp [h]

/-- Existence of the recorded winning slot has the same law as the multi-key game's win flag. -/
theorem eval_multiKeyVqFirstWinExperiment_isSome {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool) (A : ProbOracleComp (forgeVqSpec (Fin count × M) Tag) Unit) :
    (multiKeyVqFirstWinExperiment keyGen sign verify A).eval.map Option.isSome =
      (multiKeyVqForgeExperiment keyGen sign verify A).eval := by
  simp only [eval_multiKeyVqFirstWinExperiment_continuing, multiKeyVqForgeExperiment,
    vqForgeExperimentWithFreshness,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, ProbOracleComp.eval_runState,
    PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind (ProbComp.eval (OracleComp.replicateFin count keyGen)))
    (funext fun keys => ?_)
  have h := ProbOracleComp.runWith_map_state
    (fun q st => (recordWinningSlots sign verify keys q st).eval)
    (fun q st => (vqOracle (Signer.ofSign fun ks (i, m) => sign (ks i) m)
      (fun () ks (i, m) tag => verify (ks i) m tag) () keys q st).eval)
    IndexedVqState.toVqState (fun q st => ?_) A ⟨[], []⟩
  · simpa only [PMF.bind_map, Function.comp_def, IndexedVqState.toVqState, List.head?_nil,
      Option.isSome_none]
      using congrArg (fun p => p.bind fun x => PMF.pure x.2.won) h
  cases q with
  | inl m =>
    simp [recordWinningSlots, vqOracle, vqOracleWithFreshness, Signer.ofSign,
      IndexedVqState.toVqState,
      ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  | inr p =>
    rcases p with ⟨⟨i, m⟩, tag⟩
    cases hVerify : verify (keys i) m tag <;> cases hFresh : freshPair (i, m) tag st.log <;>
      simp [recordWinningSlots, vqOracle, vqOracleWithFreshness, IndexedVqState.toVqState,
        ProbComp.eval_pure,
        hVerify, hFresh]

/-- The game-level guessing step of [BonehShoup2023], Exercise 6.3(b), printed pp. 246–247.
The success probability is the number of keys times the probability that a uniform independent
guess equals the first winning slot. The matched event is measured in the multi-key experiment. -/
theorem multiKeyVqForgeExperiment_eq_mul_firstWinGuess {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    (multiKeyVqForgeExperiment keyGen sign verify A).eval true =
      ((count + 1 : ℕ) : ℝ≥0∞) * (do
        let guess ← ProbComp.unifFin count
        let firstWin ← multiKeyVqFirstWinExperiment keyGen sign verify A
        return decide (firstWin = some guess) : Experiment).eval true := by
  rw [← eval_multiKeyVqFirstWinExperiment_isSome]
  let μ := (multiKeyVqFirstWinExperiment keyGen sign verify A).eval
  have hmatch (guess : Fin (count + 1)) (winner : Option (Fin (count + 1))) :
      (winner.isSome && decide (winner.getD 0 = guess)) = decide (winner = some guess) := by
    cases winner <;> simp
  simpa only [Function.comp_def, hmatch, Fintype.card_fin, ProbComp.eval_bind,
    ProbComp.eval_unifFin, ProbComp.eval_pure, ← PMF.bind_pure_comp, PMF.bind_bind,
    PMF.pure_bind] using
    Probability.PMF.map_fst_apply_true_eq_card_mul_uniform_guess
      (μ.map fun winner => (winner.isSome, winner.getD 0))

/-! ### Forwarding one slot to a single-key challenger -/

private def singleSlotHandler {K M Tag : Type} {count : ℕ}
    (slot : Fin (count + 1)) (localKeys : Fin count → K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool)
    (q : (Fin (count + 1) × M) ⊕ ((Fin (count + 1) × M) × Tag)) :
    ProbOracleComp (forgeVqSpec M Tag) (forgeVqSpec (Fin (count + 1) × M) Tag q) :=
  match q with
  | .inl (i, m) =>
    slot.insertNth (α := fun _ => ProbOracleComp (forgeVqSpec M Tag) Tag)
      (ProbOracleComp.query (Sum.inl m))
      (fun j => ProbOracleComp.sample (sign (localKeys j) m)) i
  | .inr ((i, m), tag) =>
    slot.insertNth (α := fun _ => ProbOracleComp (forgeVqSpec M Tag) Bool)
      (ProbOracleComp.query (Sum.inr (m, tag)))
      (fun j => pure (verify (localKeys j) m tag)) i

/-- With local keys for the `count` slots indexed by `slot.succAbove`, route requests for
`slot` to the single-key challenger and answer all other requests locally. -/
def multiKeyVqToSingleForgerAt {K M Tag : Type} {count : ℕ}
    (slot : Fin (count + 1)) (localKeys : Fin count → K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    ProbOracleComp (forgeVqSpec M Tag) Unit :=
  ProbOracleComp.simulate (singleSlotHandler slot localKeys sign verify) A

/-- Run the fixed-count multi-key game and count only wins at the specified slot.
Verification replies at all slots still come from their respective keys. -/
def multiKeyVqSlotExperiment {K M Tag : Type} [Inhabited Tag] [DecidableEq M] [DecidableEq Tag]
    {count : ℕ} (slot : Fin count) (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool) (A : ProbOracleComp (forgeVqSpec (Fin count × M) Tag) Unit) :
    Experiment := do
  let keys ← OracleComp.replicateFin count keyGen
  let (_, st) ← (A.runState (recordWinningSlots sign verify keys)).run ⟨[], []⟩
  return decide (slot ∈ st.winningSlots)

private def projectSlotLog {M Tag : Type} {count : ℕ} (slot : Fin count) :
    List ((Fin count × M) × Tag) → List (M × Tag) :=
  List.filterMap fun ((i, m), tag) => if i = slot then some (m, tag) else none

private theorem freshPair_projectSlotLog {M Tag : Type} [DecidableEq M] [DecidableEq Tag]
    {count : ℕ} (slot : Fin count) (log : List ((Fin count × M) × Tag)) (m : M) (tag : Tag) :
    freshPair m tag (projectSlotLog slot log) = freshPair (slot, m) tag log := by
  simp only [freshPair, decide_eq_decide, not_iff_not, projectSlotLog, List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨i, msg⟩, t⟩, hmem, h⟩
    by_cases hi : i = slot
    · subst i
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hmem
    · simp [hi] at h
  · intro h
    exact ⟨_, h, by simp⟩

private def firstWinSlotHandler {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (slot : Fin (count + 1)) (localKeys : Fin count → K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (q : (Fin (count + 1) × M) ⊕ ((Fin (count + 1) × M) × Tag)) :
    StateT (IndexedVqState (count + 1) M Tag) (ProbOracleComp (forgeVqSpec M Tag))
      (forgeVqSpec (Fin (count + 1) × M) Tag q) := fun st =>
  if st.winningSlots.head?.isSome then
    match q with
    | .inl _ => pure (default, st)
    | .inr _ => pure (false, st)
  else
    match q with
    | .inl im => do
      let reply ← singleSlotHandler slot localKeys sign verify (.inl im)
      return (reply, { st with log := st.log ++ [(im, reply)] })
    | .inr ((i, m), tag) => do
      let reply ← singleSlotHandler slot localKeys sign verify (.inr ((i, m), tag))
      let wins := reply && freshPair (i, m) tag st.log
      return (reply, { st with winningSlots := if wins then [i] else st.winningSlots })

private def firstWinSlotForger {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (slot : Fin (count + 1)) (localKeys : Fin count → K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    ProbOracleComp (forgeVqSpec M Tag) Unit :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (firstWinSlotHandler slot localKeys sign verify)) A).run ⟨[], []⟩

private theorem eval_replicateFin_insertNth {K : Type} {count : ℕ}
    (slot : Fin (count + 1)) (keyGen : ProbComp K) :
    ProbComp.eval (OracleComp.replicateFin (count + 1) keyGen) =
      keyGen.eval.bind fun k =>
        (ProbComp.eval (OracleComp.replicateFin count keyGen)).map (slot.insertNth k) := by
  have h := congrArg (PMF.map fun p : K × (Fin count → K) =>
      slot.insertNth (α := fun _ => K) p.1 p.2)
    (ProbComp.eval_pi_succAbove (fun _ => keyGen) slot)
  have hinsert : (fun keys : Fin (count + 1) → K =>
      slot.insertNth (keys slot) (fun i => keys (slot.succAbove i))) = id :=
    funext (Fin.insertNth_self_removeNth slot)
  simpa only [PMF.map_comp, Function.comp_def, PMF.map_bind, ← OracleComp.replicateFin_eq_pi,
    hinsert, PMF.map_id] using h

/-- The fixed-slot simulation step of [BonehShoup2023], Exercise 6.3(b).
Sampling the other keys and forwarding one slot to Lean's `vqForgeExperiment` gives
the exact win law of the multi-key game counted at that slot, including adaptive queries.
Lean replies to verification of previously signed pairs and credits only fresh accepted pairs.
Attack Game 6.2 excludes previously signed pairs from verification queries. -/
theorem eval_vqForgeExperiment_multiKeyVqToSingleForgerAt {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (slot : Fin (count + 1)) (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign)
      (fun () => verify) (fun () => do
        let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin count keyGen)
        multiKeyVqToSingleForgerAt slot localKeys sign verify A)).eval =
      (multiKeyVqSlotExperiment slot keyGen sign verify A).eval := by
  simp only [vqForgeExperimentWithFreshness, multiKeyVqSlotExperiment, pmf_norm,
    ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_sample_bind, eval_replicateFin_insertNth slot]
  refine congrArg (PMF.bind keyGen.eval) (funext fun k => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (OracleComp.replicateFin count keyGen)))
    (funext fun localKeys => ?_)
  rw [multiKeyVqToSingleForgerAt, ProbOracleComp.runWith_simulate]
  let project (st : IndexedVqState (count + 1) M Tag) : VqOracleState M Tag :=
    ⟨projectSlotLog slot st.log, decide (slot ∈ st.winningSlots)⟩
  have h := ProbOracleComp.runWith_map_state
    (fun q st => (recordWinningSlots sign verify (slot.insertNth k localKeys) q st).eval)
    (fun q => ProbOracleComp.runWith
      (fun q' st => (vqOracle (Signer.ofSign sign) (fun () => verify) () k q' st).eval)
      (singleSlotHandler slot localKeys sign verify q))
    project (fun q st => ?_) A ⟨[], []⟩
  · simpa only [PMF.bind_map, Function.comp_def, project, projectSlotLog, List.filterMap_nil,
      List.not_mem_nil, decide_false]
      using (congrArg (fun p : PMF (Unit × VqOracleState M Tag) =>
        p.bind fun x => PMF.pure x.2.won) h).symm
  cases q with
  | inl im =>
    obtain ⟨i, m⟩ := im
    rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
    · simp [singleSlotHandler, recordWinningSlots, vqOracle, vqOracleWithFreshness, Signer.ofSign,
      project, projectSlotLog,
        ProbOracleComp.runWith_query, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
        List.filterMap_append]
    · simp [singleSlotHandler, recordWinningSlots, vqOracle, vqOracleWithFreshness, Signer.ofSign,
      project, projectSlotLog,
        ProbOracleComp.runWith_sample, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
        List.filterMap_append, Fin.succAbove_ne]
  | inr p =>
    obtain ⟨⟨i, m⟩, tag⟩ := p
    rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
    · cases hVerify : verify k m tag <;> cases hFresh : freshPair (i, m) tag st.log <;>
        simp [singleSlotHandler, recordWinningSlots, vqOracle, vqOracleWithFreshness, project,
          ProbOracleComp.runWith_query, ProbComp.eval_pure, freshPair_projectSlotLog, hVerify,
          hFresh]
    · cases hVerify : verify (localKeys j) m tag <;>
        cases hFresh : freshPair (slot.succAbove j, m) tag st.log <;>
        simp [singleSlotHandler, recordWinningSlots, vqOracle, vqOracleWithFreshness, project,
          ProbOracleComp.runWith_pure, ProbComp.eval_pure, Ne.symm, hVerify, hFresh]

private theorem eval_vqForgeExperiment_firstWinSlotForger {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (slot : Fin (count + 1)) (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign)
      (fun () => verify) (fun () => do
        let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin count keyGen)
        firstWinSlotForger slot localKeys sign verify A)).eval =
      (multiKeyVqFirstWinExperiment keyGen sign verify A).eval.map
        (fun winner => decide (winner = some slot)) := by
  simp only [vqForgeExperimentWithFreshness, multiKeyVqFirstWinExperiment, pmf_norm,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_sample_bind,
    eval_replicateFin_insertNth slot]
  refine congrArg (PMF.bind keyGen.eval) (funext fun k => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (OracleComp.replicateFin count keyGen)))
    (funext fun localKeys => ?_)
  let project (st : IndexedVqState (count + 1) M Tag) : VqOracleState M Tag :=
    ⟨projectSlotLog slot st.log, decide (st.winningSlots.head? = some slot)⟩
  have h := ProbOracleComp.runWith_run_interpret_map
    (firstWinSlotHandler slot localKeys sign verify)
    (fun q st => (vqOracle (Signer.ofSign sign) (fun () => verify) () k q st).eval)
    (fun q st => (recordFirstWinningSlot sign verify (slot.insertNth k localKeys) q st).eval)
    id project (fun q st => ?_) A ⟨[], []⟩
  · simpa only [firstWinSlotForger, ProbOracleComp.runWith_map, project, projectSlotLog,
      List.filterMap_nil, List.head?_nil, reduceCtorEq, decide_false, pmf_norm, Prod.map,
      Function.comp_def, id_eq]
      using congrArg (fun p => p.bind fun x => PMF.pure x.2.won) h
  by_cases stopped : st.winningSlots.head?.isSome
  · cases q <;>
      simp [StateT.run, firstWinSlotHandler, recordFirstWinningSlot, stopped,
        ProbComp.eval_pure]
  have hn : st.winningSlots = [] := by
    cases hw : st.winningSlots with
    | nil => rfl
    | cons i rest => simp [hw] at stopped
  cases q with
  | inl im =>
    obtain ⟨i, m⟩ := im
    rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
    · simp [StateT.run, firstWinSlotHandler, recordFirstWinningSlot, stopped, singleSlotHandler,
        recordWinningSlots, vqOracle, vqOracleWithFreshness, ProbOracleComp.logOracle,
        Signer.ofSign, project, projectSlotLog, pmf_norm,
        List.filterMap_append]
    · simp [StateT.run, firstWinSlotHandler, recordFirstWinningSlot, stopped, singleSlotHandler,
        recordWinningSlots, vqOracle, vqOracleWithFreshness, ProbOracleComp.logOracle,
        Signer.ofSign, project, projectSlotLog, pmf_norm,
        List.filterMap_append, Fin.succAbove_ne]
  | inr p =>
    obtain ⟨⟨i, m⟩, tag⟩ := p
    rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
    · cases hVerify : verify k m tag <;> cases hFresh : freshPair (i, m) tag st.log <;>
        simp [StateT.run, firstWinSlotHandler, recordFirstWinningSlot, singleSlotHandler,
          recordWinningSlots, vqOracle, vqOracleWithFreshness, project, hn, hVerify, hFresh,
          freshPair_projectSlotLog,
          pmf_norm]
    · cases hVerify : verify (localKeys j) m tag <;>
        cases hFresh : freshPair (slot.succAbove j, m) tag st.log <;>
        simp [StateT.run, firstWinSlotHandler, recordFirstWinningSlot, singleSlotHandler,
          recordWinningSlots, vqOracle, vqOracleWithFreshness, project, hn, hVerify, hFresh,
          Fin.succAbove_ne,
          pmf_norm]

/-- Choose the challenged slot uniformly, sample the remaining keys independently, and run the
indexed adversary with those local keys and the single-key challenger. After the first fresh
accepted verification on any slot, answer with local defaults without forwarding further calls. -/
def multiKeyVqToSingleForger {K M Tag : Type} [Inhabited Tag] [DecidableEq M] [DecidableEq Tag]
    {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    ProbOracleComp (forgeVqSpec M Tag) Unit := do
  let slot ← ProbOracleComp.sample (ProbComp.unifFin count)
  let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin count keyGen)
  firstWinSlotForger slot localKeys sign verify A

/-- The uniform-guess reduction keeps any pathwise external-query budget that charges
`signCost` for signing and `verifyCost` for verification. The choice of slot, key setup,
and local signing use private samples. -/
theorem isCostBounded_multiKeyVqToSingleForger {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ}
    (keyGen : ProbComp K) (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    {A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit}
    {signCost verifyCost budget : ℕ}
    (hA : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => signCost) (fun _ => verifyCost))) A budget) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => signCost) (fun _ => verifyCost)))
      (multiKeyVqToSingleForger keyGen sign verify A) budget := by
  let cost : M ⊕ (M × Tag) → ℕ := Sum.elim (fun _ => signCost) (fun _ => verifyCost)
  let indexedCost : (Fin (count + 1) × M) ⊕ ((Fin (count + 1) × M) × Tag) → ℕ :=
    Sum.elim (fun _ => signCost) (fun _ => verifyCost)
  have hquery (slot : Fin (count + 1)) (localKeys : Fin count → K)
      (q : (Fin (count + 1) × M) ⊕ ((Fin (count + 1) × M) × Tag)) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
        (singleSlotHandler slot localKeys sign verify q) (indexedCost q) := by
    rcases q with ⟨i, m⟩ | ⟨⟨i, m⟩, tag⟩
    · rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
      · simp only [singleSlotHandler, Fin.insertNth_apply_same, indexedCost]
        exact ProbOracleComp.isCostBounded_query cost (Sum.inl m)
      · simp only [singleSlotHandler, Fin.insertNth_apply_succAbove, indexedCost]
        exact (ProbOracleComp.isCostBounded_sample cost (sign (localKeys j) m)).mono
          (Nat.zero_le signCost)
    · rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
      · simp only [singleSlotHandler, Fin.insertNth_apply_same, indexedCost]
        exact ProbOracleComp.isCostBounded_query cost (Sum.inr (m, tag))
      · simp only [singleSlotHandler, Fin.insertNth_apply_succAbove, indexedCost]
        exact .pure _ _
  have hslot (slot : Fin (count + 1)) (localKeys : Fin count → K) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
        (firstWinSlotForger slot localKeys sign verify A) budget := by
    unfold firstWinSlotForger
    apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
    refine ProbOracleComp.IsCostBounded.run_interpret (cost := indexedCost)
      (handler := firstWinSlotHandler slot localKeys sign verify) ?_ hA ⟨[], []⟩
    intro q st
    by_cases stopped : st.winningSlots.head?.isSome
    · cases q <;> simp only [StateT.run, firstWinSlotHandler, ite_eq_left stopped] <;>
        exact .pure _ _
    · rcases q with im | ⟨⟨i, m⟩, tag⟩
      · simpa only [StateT.run, firstWinSlotHandler, ite_eq_right stopped, Nat.add_zero] using
          (hquery slot localKeys (.inl im)).bind fun _ => OracleComp.IsCostBounded.pure _ 0
      · simpa only [StateT.run, firstWinSlotHandler, ite_eq_right stopped, Nat.add_zero] using
          (hquery slot localKeys (.inr ((i, m), tag))).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0
  simpa only [multiKeyVqToSingleForger, Nat.zero_add] using
    (ProbOracleComp.isCostBounded_sample cost (ProbComp.unifFin count)).bind fun slot =>
      (ProbOracleComp.isCostBounded_sample cost (OracleComp.replicateFin count keyGen)).bind
        (hslot slot)

private theorem multiKeyVqForgeExperiment_mass_eq_mul_single {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    (multiKeyVqForgeExperiment keyGen sign verify A).eval true = ((count + 1 : ℕ) : ℝ≥0∞) *
      (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
        (fun () => multiKeyVqToSingleForger keyGen sign verify A)).eval true := by
  have hLaw :
      (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
        (fun () => multiKeyVqToSingleForger keyGen sign verify A)).eval =
        (ProbComp.unifFin count).eval.bind
          (fun slot => (multiKeyVqFirstWinExperiment keyGen sign verify A).eval.map
            (fun winner => decide (winner = some slot))) := by
    simp only [← eval_vqForgeExperiment_firstWinSlotForger, multiKeyVqToSingleForger,
      vqForgeExperimentWithFreshness, pmf_norm, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_sample_bind]
    exact PMF.bind_comm _ _ _
  rw [multiKeyVqForgeExperiment_eq_mul_firstWinGuess, hLaw]
  simp only [pmf_norm, ← PMF.bind_pure_comp]

/-- Finite fixed-count probability law for the first-win wrapper of [BonehShoup2023],
Exercise 6.3(b), printed pp. 246–247. Lean answers all verification queries and credits only fresh
accepted pairs. The single-key reduction wins exactly when it guesses the first winning slot. -/
theorem multiKeyVqForgeExperiment_eq_mul_single {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    Pr[multiKeyVqForgeExperiment keyGen sign verify A] = ((count + 1 : ℕ) : ℝ) *
      Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
        (fun () => multiKeyVqToSingleForger keyGen sign verify A)] := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    congrArg ENNReal.toReal
      (multiKeyVqForgeExperiment_mass_eq_mul_single keyGen sign verify A)

/-- Use fair bits to guess one of the `count + 1` slots, padding the range to
`Probability.dyadicSize count`. A padding index returns before drawing keys or making queries.
Valid indices use the same first-win router as `multiKeyVqToSingleForger`. -/
noncomputable def multiKeyVqToSingleDyadicForger {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    ProbOracleComp (forgeVqSpec M Tag) Unit := do
  let index ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex count)
  if valid : index < count + 1 then
    let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin count keyGen)
    firstWinSlotForger ⟨index, valid⟩ localKeys sign verify A
  else
    return ()

/-- The fair-coin first-win reduction has exact loss `Probability.dyadicSize count`, where
`count + 1` is the number of keys. The padded range has size between `count + 1` and
`2 * (count + 1)`. This is the probability step for the bounded-randomness variant of
[BonehShoup2023], Exercise 6.3(b), in Lean's total-reply game. -/
theorem multiKeyVqForgeExperiment_eq_mul_singleDyadic {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin (count + 1) × M) Tag) Unit) :
    (multiKeyVqForgeExperiment keyGen sign verify A).eval true =
      (Probability.dyadicSize count : ℝ≥0∞) *
        (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
          (fun () => multiKeyVqToSingleDyadicForger keyGen sign verify A)).eval true := by
  let padded : Fin (count + 1) → Fin (Probability.dyadicSize count) :=
    Fin.castLE (Nat.succ_le_of_lt (Probability.lt_dyadicSize count))
  let μ := (multiKeyVqFirstWinExperiment keyGen sign verify A).eval
  have hLaw :
      (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
        (fun () => multiKeyVqToSingleDyadicForger keyGen sign verify A)).eval =
        (Probability.PMF.uniformOfFintype (Fin (Probability.dyadicSize count))).bind fun guess =>
          μ.map (fun winner => decide (winner.map padded = some guess)) := by
    simp only [multiKeyVqToSingleDyadicForger, vqForgeExperimentWithFreshness, pmf_norm,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_sample_bind,
      ProbComp.eval_sampleDyadicIndex]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun guess => ?_)
    by_cases valid : guess.val < count + 1
    · have heq : (fun winner => decide (winner.map padded = some guess)) =
          fun winner => decide (winner = some (⟨guess.val, valid⟩ : Fin (count + 1))) := by
        funext winner
        cases winner <;> simp [padded, Fin.ext_iff]
      rw [heq, ← eval_vqForgeExperiment_firstWinSlotForger]
      simp only [valid, dite_true, vqForgeExperimentWithFreshness, pmf_norm,
        ProbOracleComp.eval_runState,
        ProbOracleComp.runWith_sample_bind]
    · have hfalse : (fun winner => decide (winner.map padded = some guess)) =
          (fun _ : Option (Fin (count + 1)) => false) := by
        funext winner
        apply decide_eq_false
        cases winner with
        | none => simp
        | some i =>
          intro h
          have hi : i.val = guess.val := congrArg Fin.val (Option.some.inj h)
          exact valid (hi ▸ i.isLt)
      rw [hfalse]
      change _ = μ.map (Function.const _ false)
      rw [PMF.map_const]
      simp [valid, pmf_norm]
  rw [← eval_multiKeyVqFirstWinExperiment_isSome, hLaw]
  have hmatch (guess : Fin (Probability.dyadicSize count)) (winner : Option (Fin (count + 1))) :
      (winner.isSome && decide (padded (winner.getD 0) = guess)) =
        decide (winner.map padded = some guess) := by
    cases winner <;> simp
  simpa only [PMF.map_comp, Function.comp_def, hmatch, Fintype.card_fin] using
    Probability.PMF.map_fst_apply_true_eq_card_mul_uniform_guess
      (μ.map fun winner => (winner.isSome, padded (winner.getD 0)))

/-! ### Adversary-chosen key counts -/

/-- The adversary's initial choice of a positive key count and an oracle program for that count.
The program can retain private information from the same setup that chose the count. -/
structure MultiKeyVqSetup (M Tag : Type) where
  /-- Number of keys beyond the first. The total key count is `additionalKeys + 1`. -/
  additionalKeys : ℕ
  /-- The continuation with signing and verification access at each chosen slot. -/
  forger : ProbOracleComp (forgeVqSpec (Fin (additionalKeys + 1) × M) Tag) Unit

/-- Run the adversary's setup before sampling the chosen positive number of keys. -/
def multiKeyVqForgeExperimentWithSetup {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool) (setup : ProbComp (MultiKeyVqSetup M Tag)) : Experiment := do
  let choice ← setup
  multiKeyVqForgeExperiment keyGen sign verify choice.forger

/-- Sample the adversary's setup privately and route one uniformly guessed slot of the
selected continuation to the single-key challenger. -/
def multiKeyVqToSingleForgerWithSetup {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] (keyGen : ProbComp K)
    (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (setup : ProbComp (MultiKeyVqSetup M Tag)) : ProbOracleComp (forgeVqSpec M Tag) Unit := do
  let choice ← ProbOracleComp.sample setup
  multiKeyVqToSingleForger keyGen sign verify choice.forger

/-- A weighted external query budget on the supported setup choices bounds the reduction.
The key-count choice and the local key draws consume private randomness. -/
theorem isCostBounded_multiKeyVqToSingleForgerWithSetup {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag]
    (keyGen : ProbComp K) (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (setup : ProbComp (MultiKeyVqSetup M Tag)) {signCost verifyCost budget : ℕ}
    (hBudget : ∀ choice ∈ setup.eval.support, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => signCost) (fun _ => verifyCost)))
      choice.forger budget) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => signCost) (fun _ => verifyCost)))
      (multiKeyVqToSingleForgerWithSetup keyGen sign verify setup) budget := by
  let cost : M ⊕ (M × Tag) → ℕ := Sum.elim (fun _ => signCost) (fun _ => verifyCost)
  simpa only [multiKeyVqToSingleForgerWithSetup, Nat.zero_add] using
    (ProbOracleComp.isCostBounded_sample cost setup).bind_on_support fun choice hchoice =>
      isCostBounded_multiKeyVqToSingleForger keyGen sign verify
        (hBudget choice (ProbOracleComp.support_sample setup ▸ hchoice))

/-- Finite bounded-count step of [BonehShoup2023], Exercise 6.3(b), printed pp. 246–247.
Lean answers all verification queries and credits only fresh accepted pairs. If the setup chooses
at most `maxKeys` keys on every supported outcome, the single-key loss is at most `maxKeys`. -/
theorem multiKeyVqForgeExperimentWithSetup_le_mul_single {K M Tag : Type} [Inhabited Tag]
    [DecidableEq M] [DecidableEq Tag] (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool) (setup : ProbComp (MultiKeyVqSetup M Tag)) (maxKeys : ℕ)
    (hKeys : ∀ choice ∈ setup.eval.support, choice.additionalKeys + 1 ≤ maxKeys) :
    Pr[multiKeyVqForgeExperimentWithSetup keyGen sign verify setup] ≤
      (maxKeys : ℝ) *
        Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
          (fun () => multiKeyVqToSingleForgerWithSetup keyGen sign verify setup)] := by
  let reduced := vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
    (fun () => multiKeyVqToSingleForgerWithSetup keyGen sign verify setup)
  have hLaw :
      reduced.eval =
        setup.eval.bind fun choice =>
          (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign sign) (fun () => verify)
            (fun () => multiKeyVqToSingleForger keyGen sign verify choice.forger)).eval := by
    simp only [reduced, multiKeyVqToSingleForgerWithSetup, vqForgeExperimentWithFreshness, pmf_norm,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_sample_bind]
    exact PMF.bind_comm _ _ _
  have hmass : (multiKeyVqForgeExperimentWithSetup keyGen sign verify setup).eval true ≤
      (maxKeys : ℝ≥0∞) * reduced.eval true := by
    rw [hLaw, multiKeyVqForgeExperimentWithSetup, ProbComp.eval_bind]
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun choice hchoice => ?_
    exact (multiKeyVqForgeExperiment_mass_eq_mul_single keyGen sign verify choice.forger).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hKeys choice hchoice)) zero_le)
  have hfinite := ENNReal.mul_ne_top (ENNReal.natCast_ne_top maxKeys)
    (PMF.apply_ne_top reduced.eval true)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using ENNReal.toReal_mono hfinite hmass

end Cslib.Crypto
