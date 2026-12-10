/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.Byzantine.DolevReischuk
import CslibFrontier.Computability.Distributed.Byzantine.RecursiveOralMessages

/-!
# Concrete Non-Vacuity Witnesses for `Cslib.Distributed.Byzantine.DolevReischuk`

External-module client witnesses verifying non-vacuity of the fixed-round `Ω(t²)` lower bounds:

* Authenticated broadcast tightness via `dolevReischuk_vs_dolevStrong_tight` on `dolevStrong`
  over a non-Boolean domain (`Fin 3`, `n = 5, t = 3, R = 4`, forcing `4 ≤ correctMessagesSent`).
* Unauthenticated Byzantine agreement lower bound via `dolevReischuk_byzantineAgreement_message_lb`
  on `om` (`n = 13, t = 4, R = 5`, forcing `6 ≤ honestMessagesSent`).
-/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.DolevReischuk

open Cslib.Distributed.Byzantine

example :
    ∃ (F : Finset (Fin 5)) (adv : ℕ → Fin 5 → Fin 5 → List (SignedChain (Fin 5) (Fin 3)))
      (v : Fin 3), F.card ≤ 3 ∧
      (dolevStrong (Fin 5) (Fin 3) 0 0 3).Unforgeable F v adv ∧
      4 ≤ (dolevStrong (Fin 5) (Fin 3) 0 0 3).correctMessagesSent F adv v 4 ∧
      (dolevStrong (Fin 5) (Fin 3) 0 0 3).correctMessagesSent F adv v 4 ≤
        2 * (5 - F.card) * 4 := by
  have ht : 3 + 2 ≤ Fintype.card (Fin 5) := by simp
  simpa using dolevReischuk_vs_dolevStrong_tight (P := Fin 5) (V := Fin 3) 0 0 (t := 3) (R := 4)
    (by omega) ht

example (silent : List (Fin 13) → Bool) :
    ∃ (F : Finset (Fin 13)) (adv : ℕ → Fin 13 → Fin 13 → List (Fin 13) → Bool)
      (x : Fin 13 → Bool), F.card ≤ 4 ∧
      6 ≤ honestMessagesSent (om (Fin 13) 4) silent F adv x 5 := by
  have hsol : (om (Fin 13) 4).SolvesByzantineAgreement 4 5 :=
    solvesByzantineAgreement_om (P := Fin 13) (t := 4) (R := 5) (by simp) (by omega)
  have ht : 4 + 2 ≤ Fintype.card (Fin 13) := by simp
  simpa using dolevReischuk_byzantineAgreement_message_lb (om (Fin 13) 4) silent hsol ht

end CslibFrontierTests.Distributed.DolevReischuk
