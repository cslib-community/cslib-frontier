/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.TropicalHull
public import CslibFrontier.Algorithms.TemporalNetworks.SimpleTemporalNetwork
import CslibFrontier.Algorithms.ShortestPaths.TropicalCell
import CslibFrontier.Algorithms.TemporalNetworks.MinimalNetwork
import Mathlib.Algebra.Order.Group.Int

/-!
# Generating schedules from a closed simple temporal network

These are independent consequences of the minimal network and tropical hull results.
Use a successful closure through every time-point, with finite off-diagonal entries.
Replace the diagonal by zero to account for empty paths. The min-plus hull includes all
uniform translates, so no choice of clock origin is needed.

## Main results

* `hull_image_eq_schedules_iff` characterizes exactly which subsets of rows suffice.
  Taking every row gives the full schedule space. One per fixed-distance class suffices,
  and omitting a whole class loses a schedule.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open ShortestPaths Tropical

variable {V G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- A selection of finite rows of the diagonal-normalized closure generates precisely
the original schedules iff it meets every fixed-distance class. The pivot list supplies
finiteness. With no time-points the empty hull would miss the unique empty schedule. -/
theorem hull_image_eq_schedules_iff [Nonempty V] [DecidableEq V]
    {D B : V → V → WithTop G} {ks : List V} {d : V → V → G}
    (hks : ∀ v, v ∈ ks) (h : close D ks = .inr B)
    (hf : zeroDiag B = fun i j => (d i j : WithTop G)) {I : Set V} :
    hull (d '' I) = {x | (distanceGraph D).IsFeasiblePotential (fun _ => True) x} ↔
      ∀ i, ∃ r ∈ I, AtFixedDistance (zeroDiag B) r i := by
  have := Fintype.ofList ks hks
  have hd := isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks h
  rw [hf] at hd ⊢
  rw [hd.hull_eq_iff]
  have feasible : ∀ x ∈ d '' I, (distanceGraph D).IsFeasiblePotential (fun _ => True) x := by
    rintro _ ⟨r, _, rfl⟩
    exact hd.isFeasiblePotential_iff_mem_hull.mpr (subset_hull (Set.mem_range_self r))
  rw [and_iff_right feasible]
  simp only [Set.exists_mem_image,
    hd.toIsDistanceMatrix.atFixedDistance_iff_row_sub_eq]

-- A positive diagonal survives closure. The raw rows miss the upper endpoint 2.
private example :
    let b : Bool → Bool → ℤ := fun i j => if i = j then 1 else if i then 3 else 2
    let D := fun i j => (b i j : WithTop ℤ)
    close D [false, true] = .inr D ∧
      ∃ x, (distanceGraph D).IsFeasiblePotential (fun _ => True) x ∧
        x ∉ hull (Set.range b) := by
  intro b D
  have h : close D [false, true] = .inr D := close_eq_inr_self (by decide) _
  obtain ⟨x, hx, he⟩ := exists_isFeasiblePotential_eq_add_of_close_eq_inr
    (by decide) h (show false ≠ true by decide) (show D false true = ↑(2 : ℤ) by decide)
  refine ⟨h, x, hx, fun hm => ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_cover hm false
  have := hi true
  cases i <;> simp [b, he] at this

end Cslib.Algorithms.TemporalNetworks
