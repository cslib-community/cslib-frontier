/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.FirstOrderHierarchy

/-!
# Tests for Rossman (2008) variable hierarchy for `FO^v[arb]` (`RossmanClique.FirstOrderHierarchy`)

Concrete witnesses exercising `HasClique`, `hasClique_foVarDefinableArb`,
`clique_not_foVarDefinable_arb`, `foVar_arb_ssubset`, `foVar_arb_ssubset_four_mul`, and
`foVar_arb_strict_hierarchy`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.FirstOrderHierarchy

open Cslib.Circuits.Boolean.RossmanClique

/-- Concrete positive and negative graph witnesses for `HasClique 3`: `K₃` has a `3`-clique while
the empty `3`-vertex graph does not. -/
example :
    HasClique 3 3 (⊤ : SimpleGraph (Fin 3)) ∧ ¬ HasClique 3 3 (⊥ : SimpleGraph (Fin 3)) := by
  refine ⟨⟨Finset.univ, ?_⟩, ?_⟩
  · refine ⟨fun u _ v _ huv => huv, by simp⟩
  · rintro ⟨s, hcl, hcard⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    exact hcl hu hv huv

/-- `HasClique 3` is definable in `FO³[arb]` and `HasClique 4` is not definable in `FO¹[arb]`,
witnessing `FO¹[arb] ⊂ FO⁴[arb]` and the strict hierarchy at `v = 3`. -/
example :
    FOVarDefinableArb 3 (HasClique 3) ∧
      ¬ FOVarDefinableArb 1 (HasClique 4) ∧
      {P | FOVarDefinableArb 1 P} ⊂ {P | FOVarDefinableArb 4 P} ∧
      ∃ w : ℕ, 3 < w ∧ {P | FOVarDefinableArb 3 P} ⊂ {P | FOVarDefinableArb w P} :=
  ⟨hasClique_foVarDefinableArb 3, clique_not_foVarDefinable_arb (by omega) (by omega),
    foVar_arb_ssubset_four_mul (v := 1) le_rfl, foVar_arb_strict_hierarchy 3⟩

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.FirstOrderHierarchy
