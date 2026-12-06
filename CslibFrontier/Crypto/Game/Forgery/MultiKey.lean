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

/-!
# The multi-key MAC verification game

A fixed-count step of [BonehShoup2023], Exercise 6.3(a), printed pp. 246–247. The challenger
samples independent secret keys and uses each query's index to select its key. Freshness is
relative to signing replies under that index. Lean's `vqOracle` returns a verification verdict
on every pair and counts only fresh accepted pairs as wins. Attack Game 6.2 (printed p. 221)
admits only verification pairs absent from the signing log. The exercise lets the adversary
choose the key count before its queries. Here the count is an experiment parameter.

## Main definitions

* `Cslib.Crypto.multiKeyVqForgeExperiment`: run the verification-query game with independent keys
  on indexed messages.
* `Cslib.Crypto.vqForgerAtKey`: direct a single-key program's signing and verification requests
  to one slot of the multi-key oracle.

## Main results

* `Cslib.Crypto.eval_multiKeyVqForgeExperiment_one`: the one-key experiment on an embedded forger
  has the same Boolean law as the single-key verification-query game.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.14, Exercise 6.3.
-/

public section

namespace Cslib.Crypto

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
  simp only [multiKeyVqForgeExperiment, vqForgeExperiment, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map, PMF.bind_bind, Function.comp_apply, OracleComp.replicateFin_succ,
    OracleComp.replicateFin_zero,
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
    simp [ProbOracleComp.runWith_query, vqOracle, Signer.ofSign, tagLog, ProbComp.eval_map,
      PMF.map_comp, Function.comp_def, List.map_append]
  | inr p =>
    rcases p with ⟨m, tag⟩
    simp [ProbOracleComp.runWith_query, vqOracle, tagLog, freshPair]

end Cslib.Crypto
