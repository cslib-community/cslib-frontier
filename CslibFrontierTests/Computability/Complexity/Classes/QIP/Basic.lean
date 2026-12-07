/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QIP.Basic

/-! `QIP.Basic`: tests for QIP verifiers, unitary provers, and channel provers. -/

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic

open Cslib Cslib.Quantum

/-- Simple test that zero is less than or equal to qipUnitaryValue for a trivial verifier. -/
example (V : QIPVerifier 1 Unit Unit) : 0 ≤ qipUnitaryValue V :=
  qipUnitaryValue_nonneg V

end CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic
