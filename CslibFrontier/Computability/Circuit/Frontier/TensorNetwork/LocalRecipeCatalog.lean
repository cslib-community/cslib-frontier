/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.Dedup
import CslibFrontier.Foundations.Data.List.SortedAssoc

/-!
# Lookup in a finite recipe catalog

A catalog can list several realized cases for the same key. Its first
match returns the desired entry whenever all realized cases sharing
that particular key agree. The enumeration order is immaterial.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

variable {J κ α : Type*} [Fintype J]

/-- Store the keys and values of the realized cases. Distinct cases may share a key. -/
noncomputable def realized (P : J → Prop) [DecidablePred P]
    (key : J → κ) (val : J → α) : List (κ × α) :=
  (Finset.univ.filter P).toList.map fun j => (key j, val j)

/-- A realized case is read correctly if the other cases at this key give the same value.
There is no condition on repeated keys elsewhere in the table. -/
theorem lookup_realized [BEq κ] [LawfulBEq κ] {P : J → Prop} [DecidablePred P]
    {key : J → κ} {val : J → α} {j : J} (hj : P j)
    (agree : ∀ i, P i → key i = key j → val i = val j) :
    (realized P key val).lookup (key j) = some (val j) := by
  cases h : (realized P key val).lookup (key j) with
  | none =>
    have mem : (key j, val j) ∈ realized P key val :=
      List.mem_map.mpr ⟨j, by simpa using hj, rfl⟩
    exact absurd (List.lookup_eq_none_iff.mp h _ mem) (by simp)
  | some a =>
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp (List.mem_of_lookup_eq_some h)
    obtain ⟨hk, hv⟩ := Prod.mk.inj eq
    exact congrArg some (hv.symm.trans (agree i (by simpa using hi) hk))

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
