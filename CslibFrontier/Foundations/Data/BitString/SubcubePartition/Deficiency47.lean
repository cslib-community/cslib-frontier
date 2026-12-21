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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The four extremal values at deficiency 47

For both partitions and minimal covers, the greatest point count is 50 and the
greatest minimum degree is 52. One six-coordinate partition witnesses both lower
bounds. Different arguments give the upper bounds for all minimal covers.
-/

public section

namespace Cslib.BitString.SubcubePartition

private theorem pointCount_le_fifty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finset (PartialAssignment ι)} (h : IsMinimalCover P)
    (hk : P.card = Fintype.card ι + 47) : pointCount P ≤ 50 := by
  have hl := h.pointCount_lt hk.le (by decide : 0 < 53) (by norm_num)
  by_contra! hv
  have he := h.normalized_nonpoints hk
  rcases (by omega : pointCount P = 51 ∨ pointCount P = 52) with hf | hf
  · apply normalizedCount_ne_51_div_16 (nonpoints P)
    rw [he, hf]
    norm_num
  · have hval : normalizedCount (nonpoints P) = 13 / 8 := by rw [he, hf]; norm_num
    have hm : (models (nonpoints P)).Nonempty :=
      Finset.card_pos.mp (by rw [h.card_models_nonpoints, hf]; decide)
    rcases normalizedCount_lt hm (by rw [hval]; norm_num) with h₁ | h₂ | ⟨a, _, ha⟩
    · linarith
    · linarith
    · have h1 : (2 : ℚ) / 2 ^ a = 3 / 8 := by linarith
      have h2 : (3 : ℚ) * 2 ^ a = 16 := by field_simp at h1; linarith
      have h3 : 3 * 2 ^ a = 16 := by exact_mod_cast h2
      omega

private theorem sandwich (C : ∀ n : ℕ, Finset (PartialAssignment (Fin n)) → Prop)
    (hl : ∀ n P, IsPartition P → C n P) (hu : ∀ n P, C n P → IsMinimalCover P) :
    IsGreatest (pointCounts C 47) 50 ∧ IsGreatest (minimumDegrees C 47) 52 := by
  obtain ⟨P, hp, ht, hm, hf, hd⟩ := exists_deficiency_47
  constructor
  · refine ⟨⟨6, P, hl 6 P hp, ht, hm, hf⟩, ?_⟩
    rintro _ ⟨n, Q, hq, _, hc, rfl⟩
    exact pointCount_le_fifty (hu n Q hq) (by simpa using hc)
  · have hn : IsLeast (Set.range (degree P)) 52 :=
      ⟨⟨0, hd 0⟩, by rintro _ ⟨i, rfl⟩; exact (hd i).ge⟩
    refine ⟨⟨6, P, hl 6 P hp, ht, hm, hn⟩, ?_⟩
    rintro d ⟨n, Q, hq, _, hc, ⟨⟨i, _⟩, hmin⟩⟩
    have : Nonempty (Fin n) := ⟨i⟩
    have hex : ∃ j, degree Q j ≤ 52 := by
      by_contra! hf
      have := (hu n Q hq).degree_bound (by decide : 0 < 53) (by decide : 53 < 2 ^ (5 + 1)) hf
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨j, hj⟩ := hex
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
