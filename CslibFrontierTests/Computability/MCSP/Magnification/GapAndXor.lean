/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.MCSP.Magnification.GapAndXor

set_option linter.privateModule false

/-!
# Tests for magnification from `NQuasiP ⊆ NC¹` into GapAND of Formula-XOR

`Cslib.Circuits.Boolean.GapAndFormulaXorClass` is not vacuous: overlapping promises admit no gate
of any size, and an empty yes-side admits constant-false entries of one leaf.
-/

namespace CslibFrontierTests.Computability.MCSP.Magnification.GapAndXor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Overlapping promises admit no gate: at length `0` the single entry accepts the empty word,
which is also a no-instance. -/
example (S : ℕ → ℕ) : ¬GapAndFormulaXorClass (fun N => N + 1) S ⊤ ⊤ := by
  intro h
  obtain ⟨-, E, -, hYes, hNo⟩ := h 0
  have hall := hYes Fin.elim0 trivial
  have hcount := hNo Fin.elim0 trivial
  simp [hall] at hcount

/-- With no yes-instances, constant-false entries of one leaf reject every word. -/
example : GapAndFormulaXorClass (fun N => N + 1) (fun _ => 1) 0 ⊤ := fun N =>
  ⟨N.succ_pos, fun _ => ⟨0, Fin.elim0, Formula.const false⟩,
    fun _ => by simp [FormulaXor.size, Formula.const], fun _ h => (Language.notMem_zero _ h).elim,
    fun _ _ => by simp [FormulaXor.eval]⟩

end CslibFrontierTests.Computability.MCSP.Magnification.GapAndXor
