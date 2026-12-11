/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate


public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Witness
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.DegreeBound
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.PointDeletion

/-!
# The four extremal values at deficiency 47

For both partitions and minimal covers, the greatest point count is 50 and the
greatest minimum degree is 52. One six-coordinate partition witnesses both lower
bounds. Different arguments give the upper bounds for all minimal covers.
-/

public section

namespace Cslib.BitString.SubcubePartition

/-- The attainable numbers of singleton cells in tight families of a given
deficiency and class. -/
@[expose] def pointCounts (C : ∀ n : ℕ, Finset (PartialAssignment (Fin n)) → Prop)
    (k : ℕ) : Set ℕ :=
  {f | ∃ (n : ℕ) (P : Finset (PartialAssignment (Fin n))), C n P ∧ Tight P ∧
    P.card = n + k ∧ pointCount P = f}

/-- The attainable minimum degrees. `IsLeast` requires the minimum to be attained,
so a family with no coordinates contributes no value. -/
@[expose] def minimumDegrees (C : ∀ n : ℕ, Finset (PartialAssignment (Fin n)) → Prop)
    (k : ℕ) : Set ℕ :=
  {d | ∃ (n : ℕ) (P : Finset (PartialAssignment (Fin n))), C n P ∧ Tight P ∧
    P.card = n + k ∧ IsLeast (Set.range (degree P)) d}

private theorem sandwich (C : ∀ n : ℕ, Finset (PartialAssignment (Fin n)) → Prop)
    (hl : ∀ n P, IsPartition P → C n P) (hu : ∀ n P, C n P → IsMinimalCover P) :
    IsGreatest (pointCounts C 47) 50 ∧ IsGreatest (minimumDegrees C 47) 52 := by
  obtain ⟨P, hp, ht, hm, hf, hd⟩ := exists_deficiency_47
  constructor
  · refine ⟨⟨6, P, hl 6 P hp, ht, hm, hf⟩, ?_⟩
    rintro _ ⟨n, Q, hq, _, hc, rfl⟩
    exact (hu n Q hq).pointCount_le_fifty (by simpa using hc)
  · have hn : IsLeast (Set.range (degree P)) 52 :=
      ⟨⟨0, hd 0⟩, by rintro _ ⟨i, rfl⟩; exact (hd i).ge⟩
    refine ⟨⟨6, P, hl 6 P hp, ht, hm, hn⟩, ?_⟩
    rintro d ⟨n, Q, hq, _, hc, ⟨⟨i, _⟩, hmin⟩⟩
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨j, hj⟩ := (hu n Q hq).exists_degree_le_52 (by simpa using hc)
    exact (hmin (Set.mem_range_self j)).trans hj

/-- At deficiency 47, both classes have a two-unit gap between their maximum
minimum degree and their maximum number of point cells. -/
theorem four_extrema_47 :
    IsGreatest (pointCounts (fun _ => IsPartition) 47) 50 ∧
    IsGreatest (pointCounts (fun _ => IsMinimalCover) 47) 50 ∧
    IsGreatest (minimumDegrees (fun _ => IsPartition) 47) 52 ∧
    IsGreatest (minimumDegrees (fun _ => IsMinimalCover) 47) 52 := by
  obtain ⟨hp, hd⟩ := sandwich (fun _ => IsPartition) (fun _ _ h => h)
    (fun _ _ h => h.isMinimalCover)
  obtain ⟨hp', hd'⟩ := sandwich (fun _ => IsMinimalCover) (fun _ _ h => h.isMinimalCover)
    (fun _ _ h => h)
  exact ⟨hp, hp', hd, hd'⟩

end Cslib.BitString.SubcubePartition
