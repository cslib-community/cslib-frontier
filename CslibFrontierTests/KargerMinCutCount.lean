/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.Karger.MinCutCount

/-!
# Minimum-cut count tightness and connectedness boundary

The unit-weight `4`-cycle and `5`-cycle attain `C(n, 2)` minimum cuts (tightness of
`card_minCuts_le_choose_two`), while the empty graph `E4` (`minCut = 0`) has `8 > C(4, 2)`
elements in the filter, witnessing necessity of `0 < minCut W₀`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.KargerMinCutCount

open Cslib.WeightedCut Cslib.Algorithms.Lean.Karger

private def sym {n : ℕ} (f : Fin n → Fin n → ℕ) : Fin n → Fin n → ℕ :=
  fun i j => if i < j then f i j else if j < i then f j i else 0

private def C4 : Fin 4 → Fin 4 → ℕ := sym fun i j =>
  match i.val, j.val with
  | 0, 1 => 1 | 1, 2 => 1 | 2, 3 => 1 | 0, 3 => 1 | _, _ => 0

private theorem minCut_C4 : minCut C4 = 2 := by
  apply le_antisymm
  · exact (minCut_le_cutWeight C4 (C := {0}) ⟨by decide, by decide⟩).trans_eq
      (congrArg Nat.cast (by decide : cutWeight C4 {0} = 2))
  · obtain ⟨C, hC, hw⟩ := exists_minCut_achiever (by simp) C4
    rw [← hw]
    have : ∀ C : Finset (Fin 4), C.Nonempty → C ≠ Finset.univ → 2 ≤ cutWeight C4 C := by decide
    exact ENat.natCast_le_natCast.mpr (this C hC.1 hC.2)

/-- The `4`-cycle attains `C(4, 2) = 6` minimum cuts. -/
example : (Finset.univ.filter fun C : Finset (Fin 4) =>
    (0 : Fin 4) ∉ C ∧ ↑(cutWeight C4 C) = minCut C4).card = (4).choose 2 := by
  rw [minCut_C4]
  have h : (fun C : Finset (Fin 4) => (0 : Fin 4) ∉ C ∧ ((cutWeight C4 C : ℕ) : ℕ∞) = 2) =
      (fun C : Finset (Fin 4) => (0 : Fin 4) ∉ C ∧ cutWeight C4 C = 2) :=
    funext fun C => propext (and_congr_right fun _ =>
      ENat.natCast_inj (a := cutWeight C4 C) (b := 2))
  simp only [h]
  decide

private def E4 : Fin 4 → Fin 4 → ℕ := fun _ _ => 0

private theorem minCut_E4 : minCut E4 = 0 :=
  le_antisymm
    ((minCut_le_cutWeight E4 (C := {0}) ⟨by decide, by decide⟩).trans_eq
      (congrArg Nat.cast (by decide : cutWeight E4 {0} = 0)))
    zero_le

/-- Necessity of `0 < minCut`: `E4` has `8 > C(4, 2)` zero-weight cuts without vertex `0`. -/
example : (4 : ℕ).choose 2 < (Finset.univ.filter fun C : Finset (Fin 4) =>
    (0 : Fin 4) ∉ C ∧ ↑(cutWeight E4 C) = minCut E4).card := by
  rw [minCut_E4]
  have h : (fun C : Finset (Fin 4) => (0 : Fin 4) ∉ C ∧ ((cutWeight E4 C : ℕ) : ℕ∞) = 0) =
      (fun C : Finset (Fin 4) => (0 : Fin 4) ∉ C ∧ cutWeight E4 C = 0) :=
    funext fun C => propext (and_congr_right fun _ =>
      ENat.natCast_inj (a := cutWeight E4 C) (b := 0))
  simp only [h]
  decide

private def C5 : Fin 5 → Fin 5 → ℕ := sym fun i j =>
  match i.val, j.val with
  | 0, 1 => 1 | 1, 2 => 1 | 2, 3 => 1 | 3, 4 => 1 | 0, 4 => 1 | _, _ => 0

private theorem minCut_C5 : minCut C5 = 2 := by
  apply le_antisymm
  · exact (minCut_le_cutWeight C5 (C := {0}) ⟨by decide, by decide⟩).trans_eq
      (congrArg Nat.cast (by decide : cutWeight C5 {0} = 2))
  · obtain ⟨C, hC, hw⟩ := exists_minCut_achiever (by simp) C5
    rw [← hw]
    have : ∀ C : Finset (Fin 5), C.Nonempty → C ≠ Finset.univ → 2 ≤ cutWeight C5 C := by decide
    exact ENat.natCast_le_natCast.mpr (this C hC.1 hC.2)

/-- The `5`-cycle attains `C(5, 2) = 10` minimum cuts. -/
example : (Finset.univ.filter fun C : Finset (Fin 5) =>
    (0 : Fin 5) ∉ C ∧ ↑(cutWeight C5 C) = minCut C5).card = (5).choose 2 := by
  rw [minCut_C5]
  have h : (fun C : Finset (Fin 5) => (0 : Fin 5) ∉ C ∧ ((cutWeight C5 C : ℕ) : ℕ∞) = 2) =
      (fun C : Finset (Fin 5) => (0 : Fin 5) ∉ C ∧ cutWeight C5 C = 2) :=
    funext fun C => propext (and_congr_right fun _ =>
      ENat.natCast_inj (a := cutWeight C5 C) (b := 2))
  simp only [h]
  decide

end CslibFrontierTests.KargerMinCutCount
