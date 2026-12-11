/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.SL2F4OreCommutator

/-!
# Tests for `SL₂(𝔽₄)` Ore Commutator Dichotomy and Barrington Compilation

Concrete checks exercising `orderOf_mem_sl2GF4`, `exists_commutator_eq_sl2GF4`,
`exists_isConj_commutator_iff_sl2GF4`, `exists_sl2GF4_computes_and2_length_four`,
`exists_sl2GF4_program_of_formulaDepth_of_orderOf_three_or_five`, and
`not_exists_positive_involution_and2_length_le_five`.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.SL2F4OreCommutator

open Cslib Cslib.BranchingPrograms Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SL2F4

/-- Concrete involution `T₀ = !![1, 1; 0, 1]` in `SL₂(𝔽₄)` has order `2`, is a commutator
(Ore's theorem), is NOT a self-conjugate commutator, admits a length-`4` positive-literal `AND₂`
program, and admits NO positive-literal involution-only `AND₂` program of length `≤ 5`. -/
example :
    let t0 : GF4.SL2 := ⟨!![1, 1; 0, 1], by decide⟩
    orderOf t0 = 2 ∧
      (∃ a b : GF4.SL2, a * b * a⁻¹ * b⁻¹ = t0) ∧
      ¬ (∃ a b : GF4.SL2, IsConj a t0 ∧ IsConj b t0 ∧ a * b * a⁻¹ * b⁻¹ = t0) ∧
      (∃ P : MonoidProgram (Fin 2) Bool GF4.SL2,
        P.toList.length = 4 ∧ (∀ I ∈ P.toList, I.select false = 1) ∧
        P.Computes t0 (fun x => x 0 && x 1)) ∧
      ¬ (∃ P : MonoidProgram (Fin 2) Bool GF4.SL2,
        P.toList.length ≤ 5 ∧
        (∀ I ∈ P.toList, I.select false = 1 ∧ (I.select true) ^ 2 = 1) ∧
        P.Computes t0 (fun x => x 0 && x 1)) := by
  intro t0
  have ht0 : orderOf t0 = 2 := by
    have h2 : t0 ^ 2 = 1 := by decide
    have h1 : t0 ≠ 1 := fun h => absurd (congrArg (fun x : GF4.SL2 => x.val 0 1) h) (by decide)
    have hdvd : orderOf t0 ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have hne1 : orderOf t0 ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
    have hpos : 0 < orderOf t0 := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hle : orderOf t0 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  refine ⟨ht0, exists_commutator_eq_sl2GF4 t0, ?_, exists_sl2GF4_computes_and2_length_four t0,
    not_exists_positive_involution_and2_length_le_five ht0⟩
  rw [exists_isConj_commutator_iff_sl2GF4]
  exact not_not.mpr ht0

/-- Concrete order-`3` element `g₃ = !![1, 1; 1, 0]` in `SL₂(𝔽₄)` compiles `AND₂` via Barrington
with length at most `4 ^ formulaDepth`. -/
example :
    let g3 : GF4.SL2 := ⟨!![1, 1; 1, 0], by decide⟩
    orderOf g3 = 3 ∧
      ∃ P : MonoidProgram (Fin 2) Bool GF4.SL2,
        P.toList.length ≤ 4 ^ formulaDepth (fun x : BitString 2 => x 0 && x 1) ∧
        P.Computes g3 (fun x => x 0 && x 1) := by
  intro g3
  have hg3 : orderOf g3 = 3 := by
    have h3 : g3 ^ 3 = 1 := by decide
    have h1 : g3 ≠ 1 := fun h => absurd (congrArg (fun x : GF4.SL2 => x.val 0 1) h) (by decide)
    have hdvd : orderOf g3 ∣ 3 := orderOf_dvd_of_pow_eq_one h3
    have hne1 : orderOf g3 ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
    have hmem := orderOf_mem_sl2GF4 g3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact absurd h hne1
    · rw [h] at hdvd; omega
    · exact h
    · rw [h] at hdvd; omega
  exact ⟨hg3, exists_sl2GF4_program_of_formulaDepth_of_orderOf_three_or_five _ (Or.inl hg3)⟩

end CslibFrontierTests.Computability.Circuit.Boolean.SL2F4OreCommutator
