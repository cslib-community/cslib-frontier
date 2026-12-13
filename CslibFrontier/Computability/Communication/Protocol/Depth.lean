/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol

/-! # Depth of deterministic communication protocols -/

public section

namespace Cslib.Communication.Protocol

/-- A zero-depth protocol is a single output leaf. -/
theorem depth_eq_zero_iff_exists_output {X Y Z : Type*} {p : Protocol X Y Z} :
    p.depth = 0 ↔ ∃ z, p = .output z := by
  cases p <;> simp

end Cslib.Communication.Protocol
