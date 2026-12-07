/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.SubsystemCode
import Mathlib.Tactic.FinCases

/-!
# Client Witnesses for `SubsystemCode`

Concrete finite-dimensional witnesses exercising `Cslib.Quantum.SubsystemCode`,
exact dimension law, and stabilizer code subsystem embedding on the `[[4, 2, 2]]` code.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.SubsystemCode

open Cslib.Quantum

/-- The `[[4, 2, 2]]` four-qubit CSS code with all-ones `X` and `Z` checks. -/
def code422 : CSSCode 4 1 1 where
  hx _ _ := true
  hz _ _ := true
  orth _ _ := by decide

/-- The subsystem code obtained by embedding `code422.toStabilizerCode` preserves stabilizer
and logical dimension. -/
theorem code422_subsystem_witness :
    let sub := code422.toStabilizerCode.toSubsystemCode
    sub.stab = code422.toStabilizerCode.stab ∧
      sub.logicalDim = code422.toStabilizerCode.logicalDim := by
  intro sub
  exact ⟨code422.toStabilizerCode.toSubsystemCode_stab,
    code422.toStabilizerCode.toSubsystemCode_logicalDim⟩

end CslibFrontierTests.Foundations.Quantum.SubsystemCode
