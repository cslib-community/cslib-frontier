/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.EssentialVars

namespace CslibFrontierTests.Foundations.Data.BitString.EssentialVars

open Cslib
open Cslib.BitString

/-- Test essential variables of coordinate projection. -/
example (j : Fin 3) : essVars (fun x : Fin 3 → Bool => x j) = {j} := by
  exact essVars_coord j

/-- Test essential variables of constant function. -/
example : essVars (fun _ : Fin 3 → Bool => false) = ∅ := by
  exact essVars_const_false

/-- Test essential variables of parity on a finset. -/
example : essVars (parityOn ({0, 1} : Finset (Fin 3))) = {0, 1} := by
  exact essVars_parityOn {0, 1}

end CslibFrontierTests.Foundations.Data.BitString.EssentialVars
