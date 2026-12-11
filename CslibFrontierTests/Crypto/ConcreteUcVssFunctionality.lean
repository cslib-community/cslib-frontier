/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.VSSConcrete

/-!
# Concrete UC tests for deal-phase privacy of `fvss`

Cross-`module` checks of pointwise deal privacy: equal-leakage secrets `2` and `4` modulo two give
identical executions both for the preloaded functionality `fvssAfterDeal` and behind an explicit
`.deal` prefix with an honest dealer, and with a corrupt dealer the prefix is discarded even for
secrets `1` and `2` with different leakage. The environment body polls the backdoor status, which
reveals the leakage of the submission.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcVssFunctionality

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Game
open scoped NNReal

private def mod2Leak : ℕ → ℕ := fun x => x % 2

/-- `1`-call body polling the backdoor status and checking that the submitted leakage is `0`. -/
private def leakProbe : Environment 3 (VSSInput ℕ) (VSSOutput ℕ)
    (RoutedNetQ 3 (VSSInput ℕ) (VSSBackQ 3 ℕ)) (RoutedNetR (VSSOutput ℕ) (VSSBackR 3 ℕ ℕ)) :=
  fun _ _ => do
    let r ← queryAdv (.inr .poll)
    match r with
    | .inr (.status st) => return decide (st.submittedLeak = some 0)
    | _ => return false

private theorem leakProbe_noHonestOpenReq (C : Finset (Fin 3)) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (leakProbe κ z) := by
  dsimp only [leakProbe, queryAdv, ProbOracleComp.query]
  refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query (by trivial)) fun r => ?_
  rcases r with _ | (_ | _) <;> exact .pure _

/-- Honest dealer, equal-leakage secrets `2` and `4`: the preloaded and the explicitly prefixed
executions coincide, and the prefixed challenge game has advantage `0` for every admitted body. -/
private theorem test_honestDealer_privacy :
    exec (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 2).toProtocol (dummyAdversary 3 _ _)
        ({1} : Finset (Fin 3)) leakProbe 0 [] =
      exec (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 4).toProtocol (dummyAdversary 3 _ _)
        ({1} : Finset (Fin 3)) leakProbe 0 [] ∧
    exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => 2) leakProbe) 0 [] =
      exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => 4) leakProbe) 0 [] ∧
    IndistinguishableWithin
      (fun body => ucGame (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _)
        ⟨{1}, vssDealEnv 0 (fun _ => 2) body, []⟩)
      (fun body => ucGame (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _)
        ⟨{1}, vssDealEnv 0 (fun _ => 4) body, []⟩)
      (fun κ (_ : Unit) body => ProbOracleComp.QueriesSatisfy
        (NoHonestOpenReq ({1} : Finset (Fin 3))) (body κ []))
      (fun _ _ => 0) :=
  ⟨fvss_dealPrivacy_eq 0 mod2Leak _ _ leakProbe 0 [] (by decide) (leakProbe_noHonestOpenReq _ 0 []),
    exec_fvss_dealEnv_eq 0 mod2Leak _ leakProbe 0 [] (leakProbe_noHonestOpenReq _ 0 [])
      fun _ => by decide,
    fvss_dealPrivacy_indistinguishableWithin 0 mod2Leak _ (s₀ := fun _ => 2) (s₁ := fun _ => 4)
      (fun _ _ => by decide) _ [] fun _ _ _ h => h⟩

/-- With a corrupt dealer the `.deal` prefix is discarded, so even secrets `1` and `2` with
different leakage `mod2Leak` give the same execution. -/
private theorem test_corruptDealer_execEq :
    exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({0} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => 1) leakProbe) 0 [] =
      exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({0} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => 2) leakProbe) 0 [] ∧
      mod2Leak 1 ≠ mod2Leak 2 :=
  ⟨exec_fvss_dealEnv_eq 0 mod2Leak _ leakProbe 0 [] (leakProbe_noHonestOpenReq _ 0 [])
      fun h => absurd (Finset.mem_singleton_self 0) h,
    by decide⟩

end CslibFrontierTests.Crypto.ConcreteUcVssFunctionality
