/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.A0PP
public import CslibFrontier.Computability.Complexity.Classes.PP.Oracle.Space
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Closure

/-!
# Relativized counting class `A₀PP^A`

Defines Vyalyi's counting class `A₀PP` relative to a classical language oracle
`A : Set (List Bool)` (`Cslib.Complexity.A0PPWithOracle`, [Vyalyi][Vyalyi2003], Definition 2) and
proves its basic structural inclusions: `A₀PP ⊆ A₀PP^A ⊆ PP^A`, collapse `A₀PP^A = A₀PP` for every
polynomial-time oracle `A ∈ P`, and `A₀PP^A ⊆ PSPACE` whenever `A ∈ PSPACE`.

## Main definitions

* `Cslib.Complexity.A0PPWithOracle`: Vyalyi's counting class `A₀PP^A` relative to an oracle `A`.

## Main results

* `Cslib.Complexity.A0PPWithOracle_subset_PPWithOracle`: `A₀PP^A ⊆ PP^A`.
* `Cslib.Complexity.A0PP_subset_A0PPWithOracle`: `A₀PP ⊆ A₀PP^A`.
* `Cslib.Complexity.A0PPWithOracle_eq_A0PP`: `A₀PP^A = A₀PP` whenever `A ∈ P`.
* `Cslib.Complexity.A0PPWithOracle_subset_PSPACE`: `A₀PP^A ⊆ PSPACE` whenever `A ∈ PSPACE`.

## References

* [M. Vyalyi, *QMA = PP implies that PP contains PH*][Vyalyi2003], ECCC TR03-021.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- **Relativized `A₀PP^A`** [Vyalyi][Vyalyi2003], Definition 2, relative to a classical language
oracle `A : Set (List Bool)`: a `GapPWithOracle A` function exceeds an `FP^A` binary integer
threshold on members, and on nonmembers is nonnegative and strictly below half that threshold. -/
@[expose] def A0PPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ g ∈ GapPWithOracle A enc, ∃ T : α → ℤ,
    ComputableInPolyTimeWithOracle A T enc encIntBin ∧
    ∀ a, (a ∈ L → T a < g a) ∧ (a ∉ L → 0 ≤ g a ∧ 2 * g a < T a)}

/-- **`A₀PP^A ⊆ PP^A`** [Vyalyi][Vyalyi2003], following Definition 2: subtracting the `FP^A`
threshold from the `GapP^A` function yields a `GapP^A` function that is positive exactly on
members. -/
theorem A0PPWithOracle_subset_PPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    A0PPWithOracle A enc ⊆ PPWithOracle A enc := by
  rintro L ⟨g, hg, T, hT, hL⟩
  obtain ⟨g₁, hg₁, g₂, hg₂, hg_eq⟩ := hg
  obtain ⟨t₁, ht₁, t₂, ht₂, ht_eq⟩ := mem_GapPWithOracle_of_polyTime hT
  have hsub : g - T ∈ GapPWithOracle A enc :=
    ⟨g₁ + t₂, SharpPWithOracle.add_mem hg₁ ht₂,
      g₂ + t₁, SharpPWithOracle.add_mem hg₂ ht₁, fun a => by
        simp only [Pi.sub_apply, Pi.add_apply, hg_eq a, ht_eq a, Nat.cast_add]
        omega⟩
  refine mem_PPWithOracle_iff_exists_GapPWithOracle.mpr ⟨g - T, hsub, fun a => ?_⟩
  change a ∈ L ↔ 0 < g a - T a
  refine ⟨fun ha => sub_pos.mpr ((hL a).1 ha), fun h => by_contra fun ha => ?_⟩
  obtain ⟨hn, ht⟩ := (hL a).2 ha
  omega

/-- Ordinary `A₀PP` embeds into `A₀PP^A` for every oracle `A` by ignoring the oracle. -/
theorem A0PP_subset_A0PPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    A0PP enc ⊆ A0PPWithOracle A enc := by
  rintro L ⟨g, hg, T, hT, hL⟩
  exact ⟨g, GapP_subset_GapPWithOracle A enc hg, T, hT.computableInPolyTimeWithOracle A, hL⟩

/-- A polynomial-time oracle adds no `A₀PP` languages: `A₀PP^A = A₀PP` whenever `A ∈ P`. -/
theorem A0PPWithOracle_eq_A0PP {A : Set (List Bool)} (hA : A ∈ P encBits)
    (enc : α ↪ List Bool) : A0PPWithOracle A enc = A0PP enc := by
  refine Set.Subset.antisymm (fun L ⟨g, hg, T, hT, hL⟩ => ?_) (A0PP_subset_A0PPWithOracle A enc)
  exact ⟨g, GapPWithOracle_eq_GapP hA enc ▸ hg, T, hT.computableInPolyTime hA, hL⟩

/-- **`A₀PP^A ⊆ PSPACE` whenever `A ∈ PSPACE`**: follows from `A₀PP^A ⊆ PP^A ⊆ PSPACE`. -/
theorem A0PPWithOracle_subset_PSPACE {A : Set (List Bool)} (hA : A ∈ PSPACE encBits)
    (enc : α ↪ List Bool) : A0PPWithOracle A enc ⊆ PSPACE enc :=
  (A0PPWithOracle_subset_PPWithOracle A enc).trans (PPWithOracle_subset_PSPACE hA)

end Cslib.Complexity
