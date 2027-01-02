/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Positions

/-!
# Avoider-enforcer games: renaming the cells

Renaming the cells of an avoider-enforcer game along an injective map does not change the winner
(`Cslib.GameTheory.Positional.avoiderWinsAt_map_iff`).

## Main results

* `Cslib.GameTheory.Positional.avoiderWinsAt_map_iff`: renaming the cells does not change the
  winner.
-/

public section

namespace Cslib.GameTheory.Positional

variable {C C' J : Type*} [DecidableEq C] [DecidableEq C']

/-- **Renaming the cells does not change the winner**: along an injective map `e`, the avoider
wins with the renamed avoider sets from the renamed position exactly when they win from the
position. -/
theorem avoiderWinsAt_map_iff (e : C ↪ C') (A : J → Finset C) {p : Role} {F M : Finset C} :
    AvoiderWinsAt (fun j => (A j).map e) p (F.map e) (M.map e) ↔ AvoiderWinsAt A p F M := by
  rw [avoiderWinsAt_iff_ownerWinsAt, avoiderWinsAt_iff_ownerWinsAt]
  exact ownerWinsAt_map_iff e fun _ => forall_congr' fun _ => not_congr Finset.map_subset_map

end Cslib.GameTheory.Positional
