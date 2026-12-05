/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Probabilistic.Retry

/-!
# Unreachable-Continuation Boundary Witness for `evalWith_bind_elim_none_le`

Non-vacuous boundary witness for the support-guarded partial-sequencing bound
`Cslib.OracleComp.evalWith_bind_elim_none_le` in an independent output universe (`Type 1` outputs
over a `Type 0` oracle): the continuation fails with probability `1` on an outcome outside
`(evalWith h program).support`, while the sequenced program still satisfies the `≤ 0` failure
bound.
-/

set_option linter.privateModule false

open Cslib Cslib.OracleComp

namespace CslibFrontierTests.Languages.Probabilistic.SupportEval

private abbrev bitSpec : OracleSpec.{0, 0} Unit := fun _ => Bool

private noncomputable def falseOracle : (q : Unit) → PMF (bitSpec q) :=
  fun _ => PMF.pure false

example :
    let prog : OracleComp bitSpec (Option (ULift.{1} Bool)) :=
      PFunctor.FreeM.bind (OracleComp.query ()) fun b => pure (some (ULift.up b))
    let next : ULift.{1} Bool → OracleComp bitSpec (Option (ULift.{1} Unit)) :=
      fun b => if b.down then pure none else pure (some (ULift.up ()))
    evalWith falseOracle (next (ULift.up true)) none = 1 ∧
      evalWith falseOracle (prog >>= fun o => o.elim (pure none) next) none ≤ 0 := by
  intro prog next
  refine ⟨by simp [next], ?_⟩
  have hev : evalWith falseOracle prog = PMF.pure (some (ULift.up false)) := by
    simp [prog, falseOracle]
  have hle := OracleComp.evalWith_bind_elim_none_le falseOracle prog next (c := 0) fun a ha => by
    rw [hev, PMF.mem_support_pure_iff, Option.some.injEq] at ha
    subst ha
    simp [next]
  simpa only [hev, PMF.pure_apply, reduceCtorEq, ↓reduceIte, zero_add] using hle

end CslibFrontierTests.Languages.Probabilistic.SupportEval
