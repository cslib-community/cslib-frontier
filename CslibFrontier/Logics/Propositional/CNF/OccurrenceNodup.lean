/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Foundations.Data.List.NodupFlatMap

/-!
# Uniqueness of literal occurrences in CNF formulas

Every entry of `Cslib.Logic.PL.occurrences φ` records both its clause index and its position
within that clause, so all entries are pairwise distinct even when literals or clauses repeat.

## Main results

* `Cslib.Logic.PL.OccurrenceNodup.nodup_occurrences`: `occurrences φ` contains no duplicates.
-/

public section

namespace Cslib.Logic.PL.OccurrenceNodup

/-- The literal occurrences of a CNF formula are pairwise distinct. -/
theorem nodup_occurrences {V : Type*} (φ : CNF V) : (occurrences φ).Nodup :=
  List.nodup_flatMap_zipIdx φ id (fun o => (o.clause, o.pos)) fun _ _ => rfl

end Cslib.Logic.PL.OccurrenceNodup
