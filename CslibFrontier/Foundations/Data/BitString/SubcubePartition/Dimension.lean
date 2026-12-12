/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Irreducible
public import Mathlib.Order.Lattice.Nat
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Rank

/-!
# The largest minimum cell dimension of a tight irreducible partition

The dimension of a cell is its number of free coordinates. For each `n ≥ 3`,
`isGreatest_minDimension` bounds the largest attainable minimum dimension from both
sides. The lower witness uses a balanced selector tree. The upper bound follows from
the rank and volume bounds for arbitrary tight partitions.
-/

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment

/-- The maximum minimum cell dimension of a tight irreducible partition is attained
and lies between `n - ⌈log₂ n⌉ - 3` and `n - ⌈log₂(n + 1)⌉`. Both bounds are expressed
additively to avoid truncating subtraction. -/
public theorem isGreatest_minDimension {n : ℕ} (hn : 3 ≤ n) :
    let D := {d : ℕ | ∃ P : Finset (PartialAssignment (Fin n)), IsPartition P ∧ Tight P ∧
      Irreducible P ∧ IsLeast {a : ℕ | ∃ ρ ∈ P, ρ.free.card = a} d}
    IsGreatest D (sSup D) ∧ n ≤ sSup D + Nat.clog 2 n + 3 ∧
      sSup D + Nat.clog 2 (n + 1) ≤ n := by
  intro D
  have dims (ρ : PartialAssignment (Fin n)) : ρ.support.card + ρ.free.card = n := by
    rw [← compl_support, card_add_card_compl, Fintype.card_fin]
  have upper (d : ℕ) (hd : d ∈ D) : d + Nat.clog 2 (n + 1) ≤ n := by
    obtain ⟨P, hP, ht, _, hm⟩ := hd
    have hw : ∀ ρ ∈ P, ρ.support.card ≤ n - d := by
      intro ρ hρ
      have hmin := hm.2 ⟨ρ, hρ, rfl⟩
      have := dims ρ
      omega
    have h := hP.clog_le_of_support_card_le ht hw
    rw [Fintype.card_fin] at h
    obtain ⟨ρ, _, he⟩ := hm.1
    have := dims ρ
    omega
  have hfin : D.Finite := (Set.finite_le_nat n).subset
    fun d hd => (Nat.le_add_right _ _).trans (upper d hd)
  obtain ⟨P, hP, ht, hi, hc, hw⟩ := exists_irreducible (ι := Fin n) (by simpa using hn)
  rw [Fintype.card_fin] at hc hw
  have hne : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨ρ, hρ, hm⟩ := P.exists_min_image (fun σ => σ.free.card) hne
  have hd : ρ.free.card ∈ D := by
    refine ⟨P, hP, ht, hi, ⟨ρ, hρ, rfl⟩, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact hm σ hσ
  have hg : IsGreatest D (sSup D) := Set.Nonempty.isGreatest_csSup ⟨_, hd⟩ hfin
  refine ⟨hg, ?_, upper _ hg.1⟩
  have hmax := hg.2 hd
  have := dims ρ
  specialize hw ρ hρ
  omega

end Cslib.BitString.SubcubePartition
