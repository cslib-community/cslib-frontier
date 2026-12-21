/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Rank
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Spectrum
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.VariableBound

/-!
# Exact dimensions at fixed deficiency

An `n`-dimensional partition with `n + k` cells has deficiency `k`. The volume and
variable bounds are jointly sufficient, apart from the separate zero-dimensional case.

## Main results

* `Cslib.BitString.SubcubePartition.exists_nonsingular_iff` characterizes every pair of
  dimension and deficiency, including deficiency one.
* `Cslib.BitString.SubcubePartition.isGreatest_nonsingular_dimension` shows that the maximum
  dimension at deficiency `k ≥ 2` equals `4 * k - 5`.
-/

public section

namespace Cslib.BitString.SubcubePartition

/-- The empty family of coordinates admits just the one-cell partition. In positive
dimension, the volume and variable bounds describe the full nonsingular spectrum. -/
theorem exists_nonsingular_iff {n k : ℕ} :
    (∃ P : Finset (PartialAssignment (Fin n)),
      IsPartition P ∧ Nonsingular P ∧ P.card = n + k) ↔
        (n = 0 ∧ k = 1) ∨ (n + k ≤ 2 ^ n ∧ n + 5 ≤ 4 * k) := by
  constructor
  · rintro ⟨P, hP, hs, hc⟩
    have hv : n + k ≤ 2 ^ n := by
      rw [← hc]
      exact hP.card_le_pow_of_support_card_le fun ρ _ => by
        simpa using ρ.support.card_le_univ
    cases n with
    | zero =>
      obtain ⟨ρ, hρ, _⟩ := (hP (fun _ => false)).exists
      have : 0 < P.card := Finset.card_pos.mpr ⟨ρ, hρ⟩
      simp only [zero_add, pow_zero] at hv hc
      exact .inl ⟨rfl, by omega⟩
    | succ n =>
      have h := hP.variable_bound hs
      rw [Fintype.card_fin] at h
      exact .inr ⟨hv, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hv, hk⟩)
    · refine ⟨{PartialAssignment.empty}, ?_, fun i => Fin.elim0 i, rfl⟩
      intro x
      exact ⟨_, ⟨Finset.mem_singleton_self _, PartialAssignment.agrees_empty x⟩,
        fun _ h => Finset.mem_singleton.mp h.1⟩
    · exact exists_nonsingular hv hk

/-- The maximum number of coordinates in a nonsingular partition of deficiency `k ≥ 2`. -/
theorem isGreatest_nonsingular_dimension {k : ℕ} (hk : 2 ≤ k) :
    IsGreatest {n : ℕ | ∃ P : Finset (PartialAssignment (Fin n)),
      IsPartition P ∧ Nonsingular P ∧ P.card = n + k} (4 * k - 5) := by
  constructor
  · refine exists_nonsingular ?_ (by omega)
    rw [show 4 * k - 5 = (4 * k - 6) + 1 by omega, Nat.pow_succ]
    have := Nat.lt_two_pow_self (n := 4 * k - 6)
    omega
  · intro n hn
    have := exists_nonsingular_iff.mp hn
    omega

end Cslib.BitString.SubcubePartition
