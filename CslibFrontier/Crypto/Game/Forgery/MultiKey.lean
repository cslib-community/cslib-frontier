/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Forgery.VerificationQueries
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# The multi-key MAC verification game

A fixed-count step of [BonehShoup2023], Exercise 6.3(a), printed pp. 246–247. The challenger
samples independent secret keys and uses each query's index to select its key. Freshness is
relative to signing replies under that index. Lean's `vqOracle` returns a verification verdict
on every pair and counts only fresh accepted pairs as wins. Attack Game 6.2 (printed p. 221)
admits only verification pairs absent from the signing log. The exercise lets the adversary
choose the key count before its queries. Here the count is an experiment parameter.

Recording the slot of the first fresh accepted verification gives the event used in the
guessing argument of part (b). Guessing that slot costs precisely the number of keys.

## Main definitions

* `Cslib.Crypto.multiKeyVqForgeExperiment`: run the verification-query game with independent keys
  on indexed messages.
* `Cslib.Crypto.vqForgerAtKey`: direct a single-key program's signing and verification requests
  to one slot of the multi-key oracle.
* `Cslib.Crypto.multiKeyVqFirstWinExperiment`: record the first winning slot, if any.

## Main results

* `Cslib.Crypto.eval_multiKeyVqForgeExperiment_one`: the one-key experiment on an embedded forger
  has the same Boolean law as the single-key verification-query game.
* `Cslib.Crypto.eval_multiKeyVqFirstWinExperiment_isSome`: forgetting the winning slot recovers
  the Boolean law of the multi-key game.
* `Cslib.Crypto.multiKeyVqForgeExperiment_eq_mul_firstWinGuess`: the exact probability loss of
  an independent uniform guess of the first winning slot.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.14, Exercise 6.3.
-/

public section

namespace Cslib.Crypto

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
  simp only [multiKeyVqForgeExperiment, vqForgeExperimentWithFreshness, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, PMF.bind_bind, Function.comp_apply,
    OracleComp.replicateFin_succ, OracleComp.replicateFin_zero,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, ProbOracleComp.eval_runState,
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
      ProbComp.eval_map, PMF.map_comp, Function.comp_def, List.map_append]
  | inr p =>
    rcases p with ⟨m, tag⟩
    simp [ProbOracleComp.runWith_query, vqOracle, vqOracleWithFreshness, tagLog, freshPair]

private structure FirstWinState (count : ℕ) (M Tag : Type) where
  log : List ((Fin count × M) × Tag)
  firstWin : Option (Fin count)

private def FirstWinState.toVqState {count : ℕ} {M Tag : Type}
    (st : FirstWinState count M Tag) : VqOracleState (Fin count × M) Tag :=
  ⟨st.log, st.firstWin.isSome⟩

private def firstWinVqOracle {K M Tag : Type} [Inhabited Tag] [DecidableEq M] [DecidableEq Tag]
    {count : ℕ} (sign : K → M → ProbComp Tag) (verify : K → M → Tag → Bool)
    (keys : Fin count → K) (q : (Fin count × M) ⊕ ((Fin count × M) × Tag))
    (st : FirstWinState count M Tag) :
    ProbComp (forgeVqSpec (Fin count × M) Tag q × FirstWinState count M Tag) := do
  -- Reset the Boolean flag to observe whether this request alone wins.
  let (reply, localState) ← vqOracle (Signer.ofSign fun ks (i, m) => sign (ks i) m)
    (fun () ks (i, m) tag => verify (ks i) m tag) () keys q ⟨st.log, false⟩
  let firstWin := match q with
    | .inl _ => st.firstWin
    | .inr ((i, _), _) => st.firstWin.or (if localState.won then some i else none)
  return (reply, ⟨localState.log, firstWin⟩)

/-- Run the fixed-count multi-key verification game and return the slot of its first accepted
fresh verification, or `none` if every verification is rejected or a replay. -/
def multiKeyVqFirstWinExperiment {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool)
    (A : ProbOracleComp (forgeVqSpec (Fin count × M) Tag) Unit) :
    ProbComp (Option (Fin count)) := do
  let keys ← OracleComp.replicateFin count keyGen
  let (_, st) ← (A.runState (firstWinVqOracle sign verify keys)).run ⟨[], none⟩
  return st.firstWin

/-- Existence of the recorded winning slot has the same law as the multi-key game's win flag. -/
theorem eval_multiKeyVqFirstWinExperiment_isSome {K M Tag : Type} [Inhabited Tag] [DecidableEq M]
    [DecidableEq Tag] {count : ℕ} (keyGen : ProbComp K) (sign : K → M → ProbComp Tag)
    (verify : K → M → Tag → Bool) (A : ProbOracleComp (forgeVqSpec (Fin count × M) Tag) Unit) :
    (multiKeyVqFirstWinExperiment keyGen sign verify A).eval.map Option.isSome =
      (multiKeyVqForgeExperiment keyGen sign verify A).eval := by
  simp only [multiKeyVqFirstWinExperiment, multiKeyVqForgeExperiment,
    vqForgeExperimentWithFreshness, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    ProbOracleComp.eval_runState,
    PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind (ProbComp.eval (OracleComp.replicateFin count keyGen)))
    (funext fun keys => ?_)
  have h := ProbOracleComp.runWith_map_state
    (fun q st => (firstWinVqOracle sign verify keys q st).eval)
    (fun q st => (vqOracle (Signer.ofSign fun ks (i, m) => sign (ks i) m)
      (fun () ks (i, m) tag => verify (ks i) m tag) () keys q st).eval)
    FirstWinState.toVqState (fun q st => ?_) A ⟨[], none⟩
  · simpa only [PMF.bind_map, Function.comp_def, FirstWinState.toVqState, Option.isSome_none]
      using congrArg (fun p => p.bind fun x => PMF.pure x.2.won) h
  cases q with
  | inl m =>
    simp [firstWinVqOracle, vqOracle, vqOracleWithFreshness, Signer.ofSign, FirstWinState.toVqState,
      ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  | inr p =>
    rcases p with ⟨⟨i, m⟩, tag⟩
    cases hVerify : verify (keys i) m tag <;> cases hFresh : freshPair (i, m) tag st.log <;>
      simp [firstWinVqOracle, vqOracle, vqOracleWithFreshness, FirstWinState.toVqState,
        ProbComp.eval_pure, hVerify, hFresh]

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

end Cslib.Crypto
