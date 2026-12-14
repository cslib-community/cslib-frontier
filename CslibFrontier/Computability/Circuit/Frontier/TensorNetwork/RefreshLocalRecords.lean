/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshConversion

/-!
# Fields and map occurrences at a restored port

The refresh evaluates one grouped local map per port. Its old tensor has an
incoming and outgoing half-field for each old slot. Two external bundles supply
the remaining exterior fields. The map also reads the dense tie ends and the
incident expander arcs. The restored graph has two oriented lists of slots.

## Main definitions

* `RefreshRecords` indexes the records at one port.
* `refreshRecordCount` counts them from the port count and the two valencies.

## Main results

* `card_refreshRecords` proves the count when no incident arc is a loop.
-/

@[expose] public section

namespace Cslib.RotationMap

open Circuits.Frontier.PortRefresh

variable {V D : Type}

/-- Local map, external bundles, old half-fields, restored slots, and argument
fields of the grouped map. The old vertex itself is charged by its previous cost. -/
abbrev RefreshRecords (G : RotationMap V D) (d₀ : ℕ) (v : V) :=
  Unit ⊕ Fin 2 ⊕ (Fin 2 × V) ⊕ (Fin 2 × Fin d₀) ⊕
    (((e : RefreshTie V) × {j : Fin 2 // ![tieSrc e, tieDst e] j = v}) ⊕ G.PortArcs v)

/-- Uniform number of immediate records read or created by a degree refresh. -/
def refreshRecordCount (ports degree slots : ℕ) := 3 + 6 * ports + 2 * degree + 2 * slots

/-- All refresh records belong to one port of the old tensor. -/
theorem card_refreshRecords [Fintype V] [Fintype D] (G : RotationMap V D) (d₀ : ℕ) (v : V)
    (loopless : ∀ i, G.neighbor v i ≠ v) :
    Nat.card (G.RefreshRecords d₀ v) = refreshRecordCount (Fintype.card V) d₀ (Fintype.card D) := by
  have h := G.card_refreshEntryFields v loopless
  change Nat.card (_ ⊕ _ ⊕ _ ⊕ _ ⊕ _) = _
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum, h]
  simp only [Nat.card_eq_fintype_card, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod,
    refreshRecordCount]
  omega

end Cslib.RotationMap
