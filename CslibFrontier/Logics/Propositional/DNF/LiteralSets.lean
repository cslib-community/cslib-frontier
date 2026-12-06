/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

/-!
# Distinct bottom literal sets under De Morgan negation

De Morgan negation `DNF.negate` / `CNF.negate` maps each term or clause to the set of its negated
literals, which is an involution on `Finset (Literal V)` and therefore preserves the number of
distinct bottom literal sets across a list of DNF or CNF formulas
(`DNF.card_toFinset_flatten_map_negate`, `CNF.card_toFinset_flatten_map_negate`).

## Main results

* `Cslib.Logic.PL.DNF.card_toFinset_flatten_map_negate`,
  `Cslib.Logic.PL.CNF.card_toFinset_flatten_map_negate`: De Morgan negation preserves the count of
  distinct bottom clauses or terms as literal sets.
-/

public section

namespace Cslib.Logic.PL

open Finset

variable {V : Type*} [DecidableEq V]

private theorem card_toFinset_flatten_map_negate_le (Fs : List (List (List (Literal V)))) :
    #((Fs.map (List.map (List.map fun l : Literal V => (l.1, !l.2)))).flatten.map
        List.toFinset).toFinset ≤
      #(Fs.flatten.map List.toFinset).toFinset := by
  refine (card_le_card fun C hC => ?_).trans
    (card_image_le (f := image fun l : Literal V => (l.1, !l.2)))
  simp only [List.mem_toFinset, List.mem_map, List.mem_flatten] at hC
  obtain ⟨_, ⟨_, ⟨φ, hφ, rfl⟩, ht⟩, rfl⟩ := hC
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
  exact mem_image.mpr ⟨c.toFinset,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, List.mem_flatten.mpr ⟨φ, hφ, hc⟩, rfl⟩),
    by ext; simp⟩

/-- Negating every DNF in a list preserves the number of distinct bottom literal sets. -/
theorem DNF.card_toFinset_flatten_map_negate (Gs : List (DNF V)) :
    #((Gs.map DNF.negate).flatten.map List.toFinset).toFinset =
      #(Gs.flatten.map List.toFinset).toFinset :=
  le_antisymm (card_toFinset_flatten_map_negate_le Gs) <| by
    have h := card_toFinset_flatten_map_negate_le (Gs.map DNF.negate)
    simpa only [show List.map (List.map fun l : Literal V => (l.1, !l.2)) = CNF.negate from rfl,
      List.map_map, show CNF.negate ∘ DNF.negate = (id : DNF V → DNF V) from
        funext DNF.negate_negate, List.map_id] using h

/-- Negating every CNF in a list preserves the number of distinct bottom literal sets. -/
theorem CNF.card_toFinset_flatten_map_negate (Fs : List (CNF V)) :
    #((Fs.map CNF.negate).flatten.map List.toFinset).toFinset =
      #(Fs.flatten.map List.toFinset).toFinset :=
  DNF.card_toFinset_flatten_map_negate Fs

end Cslib.Logic.PL
