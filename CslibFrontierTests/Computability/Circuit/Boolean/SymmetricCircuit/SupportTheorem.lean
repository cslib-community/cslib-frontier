/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.SupportTheorem

/-!
# Tests for `Circuit.Boolean.SymmetricCircuit.SupportTheorem`

Concrete witnesses exercising `exists_altSupport_of_index_lt_choose` on `Fin 13` (full group `⊤`,
forcing empty support `S = ∅`) and `Fin 26` (point stabilizer `stabilizer (0 : Fin 26)` of index
`26 < Nat.choose 26 2 = 325`, forcing exact support `S = {0}`).
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.SymmetricCircuit.SupportTheorem

open Cslib.Circuits.Boolean.SymmetricCircuit

/-- At `n = 13, r = 1`, the full group `⊤ : Subgroup (Equiv.Perm (Fin 13))` has index `1 < 13`,
forcing the support returned by `exists_altSupport_of_index_lt_choose` to be `∅`. -/
example :
    ∃ S : Finset (Fin 13), S = ∅ ∧ altFixingSubgroup S ≤ (⊤ : Subgroup (Equiv.Perm (Fin 13))) := by
  have hidx : (⊤ : Subgroup (Equiv.Perm (Fin 13))).index < Nat.choose 13 1 := by
    rw [Subgroup.index_top]
    decide
  obtain ⟨S, hScard, hSalt⟩ :=
    exists_altSupport_of_index_lt_choose (n := 13) (r := 1) (by omega) ⊤ hidx
  exact ⟨S, Finset.card_eq_zero.mp (by omega), hSalt⟩

/-- At `n = 26, r = 2`, the point stabilizer `H = stabilizer (0 : Fin 26)` has index
`26 < Nat.choose 26 2 = 325`, and `exists_altSupport_of_index_lt_choose` yields the exact
singleton support `S = {0}` with `altFixingSubgroup {0} ≤ H`. -/
example :
    let H : Subgroup (Equiv.Perm (Fin 26)) :=
      MulAction.stabilizer (Equiv.Perm (Fin 26)) (0 : Fin 26)
    H.index = 26 ∧ ∃ S : Finset (Fin 26), S = {0} ∧ altFixingSubgroup S ≤ H := by
  intro H
  have hH_idx : H.index = 26 := by
    have hcard : Nat.card (Equiv.Perm (Fin 26) ⧸ H) = 26 := by
      have heq := (MulAction.orbitEquivQuotientStabilizer (Equiv.Perm (Fin 26)) (0 : Fin 26)).symm
      rw [Nat.card_congr heq]
      have horb : MulAction.orbit (Equiv.Perm (Fin 26)) (0 : Fin 26) = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        exact ⟨Equiv.swap 0 x, by simp⟩
      rw [horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
    rwa [Subgroup.index_eq_card]
  have hidx : H.index < Nat.choose 26 2 := by
    rw [hH_idx]
    decide
  obtain ⟨S, hScard, hSalt⟩ :=
    exists_altSupport_of_index_lt_choose (n := 26) (r := 2) (by omega) H hidx
  have h0_mem : (0 : Fin 26) ∈ S := by
    by_contra h0
    have hcard_c : (Finset.univ \ insert (0 : Fin 26) S).card ≥ 2 := by
      have hsub : insert (0 : Fin 26) S ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      have h2 := Finset.card_insert_le (0 : Fin 26) S
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨u, hu, v, hv, huv⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ insert 0 S).card)
    have hu0 : u ≠ 0 := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_insert_self 0 S)
    have hv0 : v ≠ 0 := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_self 0 S)
    let τ : Equiv.Perm (Fin 26) := Equiv.swap (0 : Fin 26) u * Equiv.swap u v
    have hτ_mem : τ ∈ altFixingSubgroup S := by
      rw [mem_altFixingSubgroup_iff]
      refine ⟨fun x hx => ?_, ?_⟩
      · have hxu : x ≠ u := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_insert_of_mem hx)
        have hxv : x ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_of_mem hx)
        have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
        simp [τ, Equiv.swap_apply_of_ne_of_ne, hx0, hxu, hxv]
      · simp [τ, Equiv.Perm.sign_swap hu0.symm, Equiv.Perm.sign_swap huv]
    have hfix0 : τ 0 = 0 := hSalt hτ_mem
    have hmove0 : τ 0 = u := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne hu0.symm hv0.symm]
    exact hu0 (hmove0.symm.trans hfix0)
  have hS_eq : S = {0} := by
    have hsub : ({0} : Finset (Fin 26)) ⊆ S := Finset.singleton_subset_iff.mpr h0_mem
    have hsing : ({0} : Finset (Fin 26)).card = 1 := Finset.card_singleton 0
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  exact ⟨hH_idx, S, hS_eq, hSalt⟩

end CslibFrontierTests.Computability.Circuit.Boolean.SymmetricCircuit.SupportTheorem
