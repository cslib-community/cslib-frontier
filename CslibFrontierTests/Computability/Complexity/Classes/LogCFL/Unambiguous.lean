/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.Unambiguous

/-!
# Tests for Unambiguous LogCFL
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.LogCFL.Unambiguous

open Cslib.Complexity

example :
    coUAuxPDA (enc := ⟨fun b => [b], fun _ _ h => by injection h⟩) =
    UAuxPDA (enc := ⟨fun b => [b], fun _ _ h => by injection h⟩) := by
  exact coUAuxPDA_eq_UAuxPDA

end CslibFrontierTests.Computability.Complexity.Classes.LogCFL.Unambiguous
