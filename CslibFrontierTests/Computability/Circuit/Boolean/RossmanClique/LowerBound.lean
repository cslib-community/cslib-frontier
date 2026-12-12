/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.LowerBound
import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.FirstOrderHierarchy

/-!
# Endpoint tests for Rossman (2008) clique lower bound and `FO^v[arb]` hierarchy

Concrete witnesses covering:
* `cliqueTwoCircuit` positive (planted edge) and negative (empty graph) evaluations (`LowerBound`);
* `HasClique 3` positive (`K₃`) and negative (`⊥`) graph witnesses (`FirstOrderHierarchy`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.LowerBound

open Finset Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Circuits.Boolean.RossmanClique

/-! ### `cliqueTwoCircuit` and `HasClique` positive and negative witnesses -/

example :
    (cliqueTwoCircuit 3).eval Unbounded.interpretation
      (toBitString (plantClique (∅ : Finset (Edge 3)) ({0, 1} : Finset (Fin 3)))) 0 = true ∧
    (cliqueTwoCircuit 3).eval Unbounded.interpretation
      (toBitString (∅ : Finset (Edge 3))) 0 = false ∧
    HasClique 3 3 (⊤ : SimpleGraph (Fin 3)) ∧
    ¬ HasClique 3 3 (⊥ : SimpleGraph (Fin 3)) := by
  refine ⟨?_, ?_, ⟨Finset.univ, fun _ _ _ _ huv => huv, by simp⟩, ?_⟩
  · have h := congrFun ((clique_two_depth_one_size_one 3).2.2
      (toBitString (plantClique (∅ : Finset (Edge 3)) ({0, 1} : Finset (Fin 3))))) 0
    rw [h, single_apply]
    exact clique_toBitString_plantClique ∅ (by decide : ({0, 1} : Finset (Fin 3)).card = 2)
  · have h := congrFun ((clique_two_depth_one_size_one 3).2.2
      (toBitString (∅ : Finset (Edge 3)))) 0
    rw [h, single_apply, Bool.eq_false_iff]
    intro ht
    obtain ⟨X, hX, hsub⟩ := (clique_toBitString_iff (∅ : Finset (Edge 3))).mp ht
    have hce : (cliqueEdges X).card = 1 := by
      rw [card_cliqueEdges, (mem_powersetCard.mp hX).2]; decide
    have hle := card_le_card hsub
    simp only [card_empty, hce] at hle
    omega
  · rintro ⟨s, hcl, hcard⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    exact hcl hu hv huv

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.LowerBound
