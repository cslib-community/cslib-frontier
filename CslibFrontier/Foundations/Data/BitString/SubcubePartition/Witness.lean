/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Completion
import Mathlib.Data.Fin.VecNotation

/-!
# A hitting formula with 50 full clauses and every degree 52

Three disjoint cells of dimensions 3, 2 and 1 use each coordinate as a free
coordinate exactly once. The other 50 inputs are singleton cells. This single
partition attains both extremal parameters at deficiency 47.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

private def holes : Fin 3 → PartialAssignment (Fin 6) :=
  ![![none, none, none, some false, some false, some false],
    ![some false, some false, some false, none, none, some true],
    ![some true, some false, some false, some true, some false, none]]

private theorem holes_disjoint (i k : Fin 3) (x : Fin 6 → Bool)
    (hi : (holes i).Agrees x) (hk : (holes k).Agrees x) : i = k := by
  have h : ∀ i k : Fin 3, i ≠ k →
      ∃ j b, holes i j = some b ∧ holes k j = some (!b) := by decide
  by_contra hn
  obtain ⟨j, b, ha, hb⟩ := h i k hn
  exact (Bool.not_eq_self b).mp ((hk _ _ hb).symm.trans (hi _ _ ha))

/-- A six-variable witness. The point count and every degree are exact. -/
theorem exists_deficiency_47 :
    ∃ P : Finset (PartialAssignment (Fin 6)), IsPartition P ∧ Tight P ∧
      P.card = 53 ∧ pointCount P = 50 ∧ ∀ i, degree P i = 52 := by
  obtain ⟨P, hp, hc, hf, hd⟩ := exists_of_disjoint holes holes_disjoint
  have hv : ∑ i, 2 ^ (holes i).free.card = (14 : ℕ) := by decide
  have hn : ∀ i, (holes i).free.Nonempty := by decide
  have he : ∀ j, (univ.filter fun i => holes i j = none).card = 1 := by decide
  rw [hv, Fintype.card_fin, Fintype.card_fin] at hc
  specialize hf hn
  rw [Fintype.card_fin] at hf
  have hdeg (i) : degree P i = 52 := by
    have := hd i
    rw [he] at this
    omega
  exact ⟨P, hp, tight_iff_degree_pos.mpr (by simp [hdeg]), by omega, by omega, hdeg⟩

end Cslib.BitString.SubcubePartition
