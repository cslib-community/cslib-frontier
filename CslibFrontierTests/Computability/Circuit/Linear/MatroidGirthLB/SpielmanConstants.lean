/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.SpielmanConstants

open Cslib.Circuits.Linear.MatroidGirthLB

/-- Test that spielmanM0 equals 544029. -/
example : spielmanM0 = 544029 := spielmanM0_eq

/-- Test that spielmanK is positive. -/
example : 0 < spielmanK := spielmanK_pos

/-- Test that spielmanAlpha is positive. -/
example : 0 < spielmanAlpha := spielmanAlpha_pos

/-- Test that spielmanDelta0 is positive. -/
example : 0 < spielmanDelta0 := spielmanDelta0_pos

/-- Test that universalBarrierConst is well-formed. -/
example : universalBarrierConst = 198 + 4 * spielmanRep := rfl
