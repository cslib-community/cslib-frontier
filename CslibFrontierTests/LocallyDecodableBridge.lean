/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/
module
-- upstream: local-only (regression tests)

import CslibFrontier.Computability.LocallyDecodable.Relaxed

/-! # Ordinary-import client for `NonadaptiveRule.toNonadaptivePlan`

Exercises a 2-slot Boolean `NonadaptiveRule` with one occupied query slot (`{0}`) and one skipped
slot (`none`) through `toNonadaptivePlan`, verifying both `querySet` and `eval` agreement.
-/

-- This regression module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.LocallyDecodableBridge

open Cslib.LocallyDecodable

private def oneOfTwoRule : NonadaptiveRule 2 Bool Bool 2 where
  querySet := {0}
  card_le := by decide
  table := fun z => z ⟨0, by decide⟩

private theorem oneOfTwo_querySet :
    oneOfTwoRule.toNonadaptivePlan.querySet = {0} :=
  NonadaptiveRule.querySet_toNonadaptivePlan oneOfTwoRule

private theorem oneOfTwo_eval (y : Fin 2 → Bool) :
    oneOfTwoRule.toNonadaptivePlan.eval y = y 0 :=
  NonadaptiveRule.eval_toNonadaptivePlan oneOfTwoRule y

private theorem oneOfTwo_eval_false_true :
    oneOfTwoRule.toNonadaptivePlan.eval ![false, true] = false := by
  rw [oneOfTwo_eval]
  rfl

private theorem oneOfTwo_eval_true_false :
    oneOfTwoRule.toNonadaptivePlan.eval ![true, false] = true := by
  rw [oneOfTwo_eval]
  rfl

end CslibFrontierTests.LocallyDecodableBridge
