/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshConversion
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction

/-!
# Reading a refresh port from its announced arc widths

A template fixes the table, anchor and copy count. It specifies how much of
each arc carries headers and how much carries payload. `PortTemplate.portMap_eq_value`
identifies the physical map with a product of table entries at the decoded labels.
-/

@[expose] public section

namespace Cslib.RotationMap

open PartyTensor Circuits.Frontier.Compressor Circuits.Frontier.PortRefresh

variable {n : ℕ} {D K : Type} (G : RotationMap (Fin n) D)

/-- The exact data used by a selected refresh port table, with its admitted physical widths. -/
structure PortTemplate (old : RefreshTie (Fin n) → ℕ)
    (announced : Fin n × D → ℕ) (K : Type) where
  /-- An enumeration of the outgoing slots. -/
  finite : Fintype D
  /-- Distinguished outgoing slot whose header is packed. -/
  anchor : D
  /-- Width of one selector code. -/
  headerWidth : ℕ
  /-- Number of copies in the admitted term. -/
  copies : ℕ
  /-- Base demand width vector from the fixed grid direction. -/
  base : RefreshTie (Fin n) → ℕ
  /-- The actual fixed table at this direction. -/
  table : RefreshTable G base K
  /-- The original demand fits the corresponding padded copy string. -/
  fits : ∀ a, old a ≤ ∑ _ : Fin copies, base a
  /-- The public announced payload of every arc, including nonincident arcs. -/
  payload : Fin n × D → ℕ
  /-- The admitted total width, including the repeated header. -/
  width_eq : ∀ e, announced e = copies * headerWidth + payload e

namespace PortTemplate

variable {G} {old : RefreshTie (Fin n) → ℕ} {announced : Fin n × D → ℕ}
  (T : G.PortTemplate old announced K)

/-- Encode the fixed base table as the alphabet of scalar references at this region. -/
def parameters : LocalMapParameters K :=
  ⟨T.copies, T.table.PortParameter,
    fun a => T.table.entry a.term a.port a.demand a.supply⟩

/-- Turn the physical argument words into the actual selected scalar references. -/
def select (v : Fin n) (demand : WireEnds tieSrc tieDst old v)
    (bits : (e : G.PortArcs v) → BitString (announced e.val)) :
    Option (Fin T.parameters.copies → T.parameters.Parameter) :=
  letI := T.finite
  T.table.portParameterLabelsAt T.anchor old T.payload v
    (fun e => T.width_eq e.val ▸ bits e) demand

/-- At the announced widths, reading the selected scalar references evaluates the
physical port map, with zero on a failed selection. -/
theorem portMap_eq_value [CommMonoid K] [Zero K] (v : Fin n)
    (demand : WireEnds tieSrc tieDst old v)
    (bits : (e : G.PortArcs v) → BitString (announced e.val)) :
    letI := T.finite
    G.portMap (u := T.copies) (s := T.headerWidth) T.anchor T.table.width T.payload
      (fun i k j => T.table.entry k j (demandSlice (u := T.copies) tieSrc tieDst old T.base
        (Function.update (fun _ _ _ _ => false) v demand) i j)) v
      (fun e => T.width_eq e.val ▸ bits e) = T.parameters.value (T.select v demand bits) := by
  let := T.finite
  exact T.table.portMap_eq_evalEntry (u := T.copies) (s := T.headerWidth) T.anchor old
    T.payload (Function.update (fun _ _ _ _ => false) v demand) v _

end PortTemplate

end Cslib.RotationMap
