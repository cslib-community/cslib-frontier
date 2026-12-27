/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BCHCode
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Worked BCH code parameters

The length-85 binary BCH code uses a root of order 85 in the degree-eight extension.
The length-21 example uses a root of order 21 in the degree-six extension.
-/

public section

namespace Cslib.Code

/-- The narrow-sense binary BCH construction in [Roth2006], Example 5.8, gives
length 85, dimension at least 61, and minimum distance at least seven. -/
theorem exists_bchCode_binary_length_eighty_five :
    ∃ α : GaloisField 2 8, orderOf α = 85 ∧
      61 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) 85 α 1 7) ∧
      7 ≤ minDist (bchCode (ZMod 2) 85 α 1 7 : Set (Fin 85 → ZMod 2)) := by
  let E := GaloisField 2 8
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Eˣ)
  have hOrder : orderOf (u : E) = 255 := by
    rw [orderOf_units, hu, Nat.card_units, GaloisField.card 2 8 (by decide)]
    rfl
  let α : E := (u : E) ^ 3
  have hα : orderOf α = 85 := by
    rw [show α = (u : E) ^ 3 from rfl, orderOf_pow' _ (by decide), hOrder]
    decide
  refine ⟨α, hα, ?_, le_minDist_bchCode (ZMod 2) hα 1 7⟩
  have hRed := redundancy_bchCode_binary_narrow (ZMod 2) (by decide) 85 α 3
  rw [GaloisField.finrank 2 (by decide : (8 : ℕ) ≠ 0)] at hRed
  change 85 - Module.finrank (ZMod 2) (bchCode (ZMod 2) 85 α 1 7) ≤ 24 at hRed
  omega

/-- The normalized length-21 Reed–Solomon code with four checks gives a binary
subfield subcode of dimension at least eight and distance at least six
[Roth2006], Problem 5.30. Its first four root conditions imply the fifth. -/
theorem exists_bchCode_binary_length_twenty_one :
    ∃ α : GaloisField 2 6, orderOf α = 21 ∧
      8 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) 21 α 0 5) ∧
      6 ≤ minDist (bchCode (ZMod 2) 21 α 0 5 : Set (Fin 21 → ZMod 2)) := by
  let E := GaloisField 2 6
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Eˣ)
  have hOrder : orderOf (u : E) = 63 := by
    rw [orderOf_units, hu, Nat.card_units, GaloisField.card 2 6 (by decide)]
    rfl
  let α : E := (u : E) ^ 3
  have hα : orderOf α = 21 := by
    rw [show α = (u : E) ^ 3 from rfl, orderOf_pow' _ (by decide), hOrder]
    decide
  refine ⟨α, hα, ?_⟩
  rw [bchCode_binary_normalized_five_eq_six (ZMod 2) (by decide)]
  refine ⟨?_, le_minDist_bchCode (ZMod 2) hα 0 6⟩
  have hRed := redundancy_bchCode_binary_normalized (ZMod 2) (by decide) 21 α 3
  rw [GaloisField.finrank 2 (by decide : (6 : ℕ) ≠ 0)] at hRed
  change 21 - Module.finrank (ZMod 2) (bchCode (ZMod 2) 21 α 0 6) ≤ 13 at hRed
  omega

end Cslib.Code
