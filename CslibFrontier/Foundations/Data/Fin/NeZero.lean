/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, Mathlib.Data.Fintype.Fin)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Fin

/-!
# Nonzero `Fin` length from a proper subset

`Fin.neZero_of_ne_univ` derives `NeZero m` from any proper subset `I : Finset (Fin m)`
(`I ≠ Finset.univ`). Extracted so multi-party protocol modules (`SPDZCircuit`, `DaBit`,
`BarIlanBeaver`) can share it without cross-importing one another.

## Main results

* `Fin.neZero_of_ne_univ`: if `I : Finset (Fin m)` satisfies `I ≠ Finset.univ`, then `NeZero m`.
-/

public section

namespace Fin

/-- Any proper subset `I : Finset (Fin m)` witnesses `NeZero m`, since `Fin 0` has only one
subset (`Finset.univ`). -/
theorem neZero_of_ne_univ {m : ℕ} {I : Finset (Fin m)} (hI : I ≠ Finset.univ) : NeZero m :=
  ⟨fun hm => hI (by subst hm; exact Finset.eq_univ_of_forall fun i => i.elim0)⟩

end Fin
