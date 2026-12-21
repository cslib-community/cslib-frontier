/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Probabilistic.QueryCount.BitString

/-!
# Query-count tests for uniform bit strings

Regression tests for `Cslib.ProbOracleComp.isCostBounded_sampleList_bind_liftRight`, verifying
that the bound holds for verifiers that exceed the query budget on off-length tapes.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Languages.Probabilistic.QueryCount.BitString

open Cslib Cslib.OracleComp

/-- A verifier making 1 call on length-`n` tapes and 2 calls off-length fails any uniform
`IsQueryBounded 1` bound yet still satisfies `isCostBounded_sampleList_bind_liftRight`. -/
example (n : ℕ) (coinPrice : ℕ → ℕ) (queryPrice : ℕ) :
    let verify : List Bool → OracleComp (fun _ : Unit => Unit) Unit := fun tape =>
      if tape.length = n then query () else query () >>= fun _ => query ()
    (¬ (verify (List.replicate (n + 1) false)).IsQueryBounded 1) ∧
      IsCostBounded (Sum.elim coinPrice (fun _ => queryPrice))
        (do
          let tape ← ProbOracleComp.sample (BitString.sampleList n)
          liftRight (verify tape))
        (n * coinPrice 1 + 1 * queryPrice) := by
  intro verify
  refine ⟨?_, ProbOracleComp.isCostBounded_sampleList_bind_liftRight n (fun tape hlen => by
      simp only [verify, hlen, ↓reduceIte]
      exact IsCostBounded.query ()) coinPrice queryPrice⟩
  intro h
  have hoff : verify (List.replicate (n + 1) false) =
      PFunctor.FreeM.liftBind () (fun _ => query ()) := by
    simp [verify, query]
  rw [hoff] at h
  dsimp only [IsQueryBounded] at h
  rw [IsCostBounded.liftBind_iff] at h
  have h2 : IsCostBounded (fun _ => (1 : ℕ)) (PFunctor.FreeM.liftBind () PFunctor.FreeM.pure) 0 :=
    h.2 ()
  rw [IsCostBounded.liftBind_iff] at h2
  omega

end CslibFrontierTests.Languages.Probabilistic.QueryCount.BitString
