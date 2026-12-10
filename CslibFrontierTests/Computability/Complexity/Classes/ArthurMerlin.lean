/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.BuhrmanFortnowThierauf
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp

/-!
# Arthur-Merlin Concrete Boundary Witnesses

Consolidated boundary witnesses for `MAEXP` padding validation and empty-domain encoding.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.ArthurMerlin.BuhrmanFortnowThierauf

open Cslib.Complexity Cslib.Circuits.Boolean _root_.Turing.MultiTapeTM

/-- Encoding boundary witness: on `Empty`, every problem is in `PPolyOn`, so `MAEXP enc ⊆ PPolyOn
enc` holds trivially. -/
example :
    let encEmpty : Empty ↪ List Bool := ⟨Empty.elim, fun a => a.elim⟩
    MAEXP encEmpty ⊆ PPolyOn encEmpty := fun _ _ =>
  ⟨0, PPoly.zero_mem, fun a => a.elim⟩

end CslibFrontierTests.Computability.Complexity.Classes.ArthurMerlin.BuhrmanFortnowThierauf

namespace Cslib.Tests.ArthurMerlinExp

open Cslib.Complexity _root_.Turing.MultiTapeTM

/-- Concrete positive padding witness: `expPadWord 2 [true, false]` has length `21`,
decodes back to `([true, false], 16)`, and passes `isValidExpPad 2`. -/
example :
    (ArthurMerlin.expPadWord 2 [true, false]).length = 21 ∧
    ArthurMerlin.expPadDec.decode (ArthurMerlin.expPadWord 2 [true, false]) = ([true, false], 16) ∧
    ArthurMerlin.isValidExpPad 2 (ArthurMerlin.expPadWord 2 [true, false]) = true := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using ArthurMerlin.length_expPadWord 2 [true, false]
  · simpa using ArthurMerlin.expPadDec_expPadWord 2 [true, false]
  · exact (ArthurMerlin.isValidExpPad_eq_true_iff 2 _).mpr ⟨[true, false], rfl⟩

/-- Concrete negative boundary witness: `[]` is not a valid `expPadWord 1` word. -/
example : ArthurMerlin.isValidExpPad 1 [] = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨x, hx⟩ := (ArthurMerlin.isValidExpPad_eq_true_iff 1 []).mp h
  have hlen := ArthurMerlin.length_expPadWord 1 x
  rw [← hx, List.length_nil] at hlen
  have := Nat.one_le_two_pow (n := x.length ^ 1)
  omega

end Cslib.Tests.ArthurMerlinExp
