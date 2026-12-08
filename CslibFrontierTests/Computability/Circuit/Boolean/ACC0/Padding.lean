/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Boolean.ACC0.Padding

/-!
# Tests for projection closure and unpadding

* `ConstDepth.of_substitute` with a substitution that ignores every input and feeds the constant
  `true` to `n + 1` inputs of the full language, so the number of inputs genuinely changes
  (`N n = n + 1 ≠ n`) and the hypothesis `h` is checked on both sides of the slice equation;
* `mem_ACC0_of_polynomialPadded_mem` on the empty language, whose padded language is empty.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.ACC0.Padding

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-- The full language is in `AC⁰[2]`, derived by feeding the full language on `n + 1` inputs from
the constant `true`. -/
example : (⊤ : Language Bool) ∈ ConstDepth (Unbounded.extInterpretation (modGate 2)) :=
  ConstDepth.of_substitute (M := ⊤) Unbounded.toExt (N := fun n => n + 1)
    (by fun_prop) (fun _ _ => Sum.inr true) (fun n x => by
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff]
      exact ⟨fun _ => trivial, fun _ => trivial⟩)
    (ConstDepth.top_mem Unbounded.toExt)

/-- The padded language of the empty language is empty. -/
theorem polynomialPadded_bot (k : ℕ) :
    (polynomialPadded ((⊥ : Language Bool) : Set (List Bool)) k : Language Bool) = ⊥ := by
  exact Set.ext fun x => ⟨fun h => (mem_polynomialPadded_iff.1 h).2, fun h => False.elim h⟩

/-- Unpadding applied to the empty language. -/
example : (⊥ : Language Bool) ∈ ACC0 :=
  mem_ACC0_of_polynomialPadded_mem (k := 2)
    (by rw [polynomialPadded_bot]; exact ACC0.bot_mem)

end CslibFrontierTests.Computability.Circuit.Boolean.ACC0.Padding
