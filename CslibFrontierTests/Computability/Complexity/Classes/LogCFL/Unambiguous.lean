/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.LogCFL.Unambiguous
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON

/-!
# Tests for Unambiguous LogCFL
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.LogCFL.Unambiguous

open Cslib.Complexity

example : USTCON ∈ UAuxPDA encUSTCON := by
  rw [← LogCFL_eq_UAuxPDA]
  exact NL_subset_LogCFL (L_subset_NL USTCON_mem_L)

example : USTCONᶜ ∈ LogCFL encUSTCON := by
  exact compl_mem_LogCFL_iff.mpr (NL_subset_LogCFL (L_subset_NL USTCON_mem_L))

example : USTCONᶜ ∈ coUAuxPDA encUSTCON := by
  rw [coUAuxPDA_eq_UAuxPDA, ← LogCFL_eq_UAuxPDA]
  exact compl_mem_LogCFL_iff.mpr (NL_subset_LogCFL (L_subset_NL USTCON_mem_L))

end CslibFrontierTests.Computability.Complexity.Classes.LogCFL.Unambiguous
