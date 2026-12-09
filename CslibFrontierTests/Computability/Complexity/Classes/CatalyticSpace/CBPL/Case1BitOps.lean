/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module

-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CBPL.Case1BitOps

/-!
# Tests for Case1BitOps
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Cslib.Complexity.Case1BitOps

namespace CslibTests.Complexity.Case1BitOps

/-- Test basic readBitsNat on constant tape. -/
example : readBitsNat (fun _ => true) 0 3 = 7 := by
  rfl

end CslibTests.Complexity.Case1BitOps
