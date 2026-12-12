/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ColoringDivisibility

/-!
# Client for proper vertex-coloring divisibility

On the edge `K₂`, an independent count of the proper `Fin 3` colorings is `6`.
`SimpleGraph.mul_sub_dvd_card_coloring_fin` supplies the factor `3 * 2`, and the quotient is `1`,
so that factor is sharp. The same count with `Bool` exercises the `Fintype` statement. On the
one-vertex edgeless graph there is no edge, three proper `3`-colorings exist, and `6` does not
divide `3`.
-/

open SimpleGraph

public section

abbrev K2 : SimpleGraph (Fin 2) := ⊤

lemma K2_adj : K2.Adj 0 1 := by
  decide

/-- Proper `3`-colorings of an edge are the `6` injections `Fin 2 → Fin 3`. -/
lemma K2_card_fin3 : Fintype.card (K2.Coloring (Fin 3)) = 6 := by
  classical
  let e : K2.Coloring (Fin 3) ≃ {f : Fin 2 → Fin 3 // f 0 ≠ f 1} :=
    { toFun := fun C => ⟨C, C.valid K2_adj⟩
      invFun := fun f =>
        Coloring.mk f.val fun {a b} hab => by
          simp only [K2, top_adj] at hab
          match a, b with
          | 0, 0 => exact False.elim (hab rfl)
          | 0, 1 => exact f.property
          | 1, 0 =>
            intro h
            rw [eq_comm] at h
            exact f.property h
          | 1, 1 => exact False.elim (hab rfl)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  decide

/-- The factor `3 * (3 - 1)` from `mul_sub_dvd_card_coloring_fin` is sharp on `K₂`. -/
lemma K2_fin3_quotient :
    Fintype.card (K2.Coloring (Fin 3)) / (3 * (3 - 1)) = 1 := by
  obtain ⟨m, hm⟩ := mul_sub_dvd_card_coloring_fin K2_adj 3
  have hden : 3 * (3 - 1) = 6 := by decide
  rw [hden] at hm
  have hm1 : m = 1 := by
    have hm6 : 6 * m = 6 := by simpa [K2_card_fin3] using hm
    omega
  calc
    Fintype.card (K2.Coloring (Fin 3)) / (3 * (3 - 1))
      = (6 * m) / 6 := by rw [hden, hm]
    _ = m := Nat.mul_div_cancel_left m (by decide : 0 < 6)
    _ = 1 := hm1

/-- Proper `Bool`-colorings of an edge are the two swaps, and
`mul_sub_dvd_card_coloring` gives the factor `2 * 1`. -/
lemma K2_bool_quotient :
    Fintype.card (K2.Coloring Bool) / (Fintype.card Bool * (Fintype.card Bool - 1)) = 1 := by
  classical
  have hcard : Fintype.card (K2.Coloring Bool) = 2 := by
    let e : K2.Coloring Bool ≃ {f : Fin 2 → Bool // f 0 ≠ f 1} :=
      { toFun := fun C => ⟨C, C.valid K2_adj⟩
        invFun := fun f =>
          Coloring.mk f.val fun {a b} hab => by
            simp only [K2, top_adj] at hab
            fin_cases a <;> fin_cases b
            · exact False.elim (hab rfl)
            · exact f.property
            · exact f.property.symm
            · exact False.elim (hab rfl)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    decide
  obtain ⟨m, hm⟩ := mul_sub_dvd_card_coloring (α := Bool) K2_adj
  have hden : Fintype.card Bool * (Fintype.card Bool - 1) = 2 := by
    rw [Fintype.card_bool]
  rw [hden] at hm
  have hm1 : m = 1 := by
    have hm2 : 2 * m = 2 := by simpa [hcard] using hm
    omega
  calc
    Fintype.card (K2.Coloring Bool) / (Fintype.card Bool * (Fintype.card Bool - 1))
      = (2 * m) / 2 := by rw [hden, hm]
    _ = m := Nat.mul_div_cancel_left m (by decide : 0 < 2)
    _ = 1 := hm1

/-- With no colors, `K₂` has no proper coloring, and `mul_sub_dvd_card_coloring_fin` applies. -/
lemma K2_fin0 :
    Fintype.card (K2.Coloring (Fin 0)) = 0 ∧
      0 * (0 - 1) ∣ Fintype.card (K2.Coloring (Fin 0)) := by
  refine ⟨?_, mul_sub_dvd_card_coloring_fin K2_adj 0⟩
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun C => (C 0).elim0⟩

/-- On an edgeless vertex the edge hypothesis is necessary: three proper `3`-colorings exist
and `6` does not divide `3`. -/
lemma not_six_dvd_edgeless_vertex :
    ¬ 3 * (3 - 1) ∣ Fintype.card ((⊥ : SimpleGraph (Fin 1)).Coloring (Fin 3)) := by
  have hcard : Fintype.card ((⊥ : SimpleGraph (Fin 1)).Coloring (Fin 3)) = 3 := by
    classical
    let e : (⊥ : SimpleGraph (Fin 1)).Coloring (Fin 3) ≃ Fin 3 :=
      { toFun := fun C => C 0
        invFun := fun c => Coloring.mk (fun _ => c) (by
          intro a b hab
          simp [bot_adj] at hab)
        left_inv := fun C => by
          ext x
          fin_cases x
          rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [hcard]
  decide
