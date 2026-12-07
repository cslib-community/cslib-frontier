/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Game.Forgery.VerificationQueries
import CslibFrontier.Languages.Probabilistic.Oracle.Norm

set_option linter.privateModule false

/-!
# Fresh-message verification-game tests

Check the distinction between the verifier's reply and win credit in the finite game of
Boneh–Shoup Exercise 6.7. The fixture signs with tag `0`, also accepts tag `1`, and rejects tag `2`.
-/

namespace CslibFrontierTests.Crypto.MACFreshMessage

open Cslib Cslib.Crypto

private def signer : Signer Unit Bool (Fin 3) :=
  Signer.ofSign fun () _ => pure 0

private def verify : Unit → Unit → Bool → Fin 3 → Bool :=
  fun () () _ tag => tag != 2

theorem alternateTagOnSignedMessage :
    vqOracleWithFreshness signer verify freshMessage () () (.inr (false, 1))
      ⟨[(false, 0)], false⟩ = pure (true, ⟨[(false, 0)], false⟩) := by
  rfl

private def signThenVerify (msg : Bool) (tag : Fin 3) :
    Unit → ProbOracleComp (forgeVqSpec Bool (Fin 3)) Unit := fun () => do
  let _ ← ProbOracleComp.query (.inl false)
  let _ ← ProbOracleComp.query (.inr (msg, tag))
  return ()

theorem alternateTagCountsOnlyWithPairFreshness :
    (vqForgeExperimentWithFreshness (pure ((), ())) signer verify freshMessage
      (signThenVerify false 1)).eval = PMF.pure false ∧
    (vqForgeExperiment (pure ((), ())) signer verify (signThenVerify false 1)).eval =
      PMF.pure true := by
  simp only [vqForgeExperimentWithFreshness, pmf_norm, ProbOracleComp.eval_runState]
  simp [signThenVerify, signer, verify, vqOracleWithFreshness, Signer.ofSign, freshMessage,
    freshPair, runWith_norm, pmf_norm]

theorem freshMessageNeedsValidTag :
    (vqForgeExperimentWithFreshness (pure ((), ())) signer verify freshMessage
      (signThenVerify true 1)).eval = PMF.pure true ∧
    (vqForgeExperimentWithFreshness (pure ((), ())) signer verify freshMessage
      (signThenVerify true 2)).eval = PMF.pure false := by
  simp only [vqForgeExperimentWithFreshness, pmf_norm, ProbOracleComp.eval_runState]
  simp [signThenVerify, signer, verify, vqOracleWithFreshness, Signer.ofSign, freshMessage,
    runWith_norm, pmf_norm]

theorem freshnessUsesLogAtVerification :
    (vqForgeExperimentWithFreshness (pure ((), ())) signer verify freshMessage (fun () => do
      let _ ← ProbOracleComp.query (.inr (true, 1))
      let _ ← ProbOracleComp.query (.inl true)
      return ())).eval = PMF.pure true := by
  simp only [vqForgeExperimentWithFreshness, pmf_norm, ProbOracleComp.eval_runState]
  simp [signer, verify, vqOracleWithFreshness, Signer.ofSign, freshMessage, runWith_norm, pmf_norm]

theorem uniqueTagWinLawsAgree (A : Unit → ProbOracleComp (forgeVqSpec Bool Bool) Unit) :
    (vqForgeExperiment (pure ((), ())) (Signer.ofSign fun () m => pure m)
      (fun () () m tag => m == tag) A).eval =
    (vqForgeExperimentWithFreshness (pure ((), ())) (Signer.ofSign fun () m => pure m)
      (fun () () m tag => m == tag) freshMessage A).eval := by
  apply eval_vqForgeExperiment_eq_freshMessage_of_unique
  intro keys _ msg tag hvalid log program hprogram reply hreply
  simp only [Signer.ofSign, Option.some.injEq] at hprogram
  subst program
  simp_all [pmf_norm]

/-- There can be several valid tags on refused messages and invalid replies on other messages.
Neither affects agreement between the freshness policies. -/
theorem refusedValidMessageWinLawsAgree
    (A : Unit → ProbOracleComp (forgeVqSpec Bool Bool) Unit) :
    let policy : Signer Unit Bool Bool := fun () _ msg => if msg then none else some (pure false)
    let verifier : Unit → Unit → Bool → Bool → Bool := fun () () msg _ => msg
    (vqForgeExperiment (pure ((), ())) policy verifier A).eval =
      (vqForgeExperimentWithFreshness (pure ((), ())) policy verifier freshMessage A).eval := by
  apply eval_vqForgeExperiment_eq_freshMessage_of_unique
  intro keys _ msg tag hvalid log program hprogram reply hreply
  cases msg <;> simp_all

end CslibFrontierTests.Crypto.MACFreshMessage
