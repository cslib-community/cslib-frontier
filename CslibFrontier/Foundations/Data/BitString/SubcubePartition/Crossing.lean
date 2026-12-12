/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Crossing coordinates of a subcube partition

A pair of coordinates crosses if some row fixes both and neither is fixed to a constant
on all the rows fixing the other. Thus the two supports are neither disjoint nor nested
inside one side. Projecting onto a set of coordinates can coalesce several rows.

## Main definitions

* `Cslib.BitString.SubcubePartition.crossingGraph` records crossing pairs.
* `Cslib.BitString.SubcubePartition.patterns` keeps distinct projected rows.
-/

public section

namespace Cslib.BitString.SubcubePartition

variable {ι : Type*}

/-- The graph of pairs neither disjoint nor nested in a single side. -/
@[expose] def crossingGraph (P : Finset (PartialAssignment ι)) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (∃ ρ ∈ P, ρ i ≠ none ∧ ρ j ≠ none) ∧
    (¬∃ b, ∀ ρ ∈ P, ρ i ≠ none → ρ j = some b) ∧
    (¬∃ b, ∀ ρ ∈ P, ρ j ≠ none → ρ i = some b)
  symm := by
    constructor
    rintro i j ⟨hne, ⟨ρ, hρ, hi, hj⟩, h, h'⟩
    exact ⟨hne.symm, ⟨ρ, hρ, hj, hi⟩, h', h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- The distinct patterns left by projection onto a subset of the coordinates. -/
@[expose] noncomputable def patterns (P : Finset (PartialAssignment ι)) (U : Set ι) :
    Finset (PartialAssignment U) :=
  P.image fun ρ => fun i : U => ρ i

/-- A component is counted if it is a singleton or if all rows touching it agree
on the retained coordinates outside it. -/
@[expose] def endComponents (P : Finset (PartialAssignment ι)) (U : Set ι) :
    Set ((crossingGraph P).induce U).ConnectedComponent :=
  {c | c.supp.ncard = 1 ∨
    ∀ ρ ∈ P, ∀ σ ∈ P, (∃ i ∈ c.supp, ρ i.val ≠ none) →
      (∃ j ∈ c.supp, σ j.val ≠ none) → ∀ x : U, x ∉ c.supp → ρ x.val = σ x.val}

/-- The retained coordinates split into closed sets of at most three coordinates.
For a triple, all rows fixing any of its coordinates agree outside it on `U`. -/
@[expose] def HasSearchBlocks (P : Finset (PartialAssignment ι)) (U : Finset ι) : Prop :=
  ∀ i ∈ U, ∃ T : Finset ι, T ⊆ U ∧ i ∈ T ∧ T.card ≤ 3 ∧
    (∀ j ∈ T, ∀ k ∈ U, (crossingGraph P).Adj j k → k ∈ T) ∧
    (T.card = 3 → ∀ ρ ∈ P, ∀ σ ∈ P, (∃ u ∈ T, ρ u ≠ none) →
      (∃ v ∈ T, σ v ≠ none) → ∀ x ∈ U, x ∉ T → ρ x = σ x)

end Cslib.BitString.SubcubePartition
