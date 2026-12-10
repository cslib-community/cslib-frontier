/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Catalytic.BoxSperner

/-!
# Concrete tests for Box Sperner bounds and cotangent dimensions
-/

public section

namespace CslibFrontierTests.Computability.Catalytic.BoxSperner

open Cslib.Catalytic.BoxSperner

theorem boxMaxWeight_two_two : boxMaxWeight (fun _ : Fin 2 => (2 : ℕ)) = 2 := by
  decide

theorem middleLevelWidth_two_two : middleLevelWidth (fun _ : Fin 2 => (2 : ℕ)) = 2 := by
  decide

end CslibFrontierTests.Computability.Catalytic.BoxSperner
