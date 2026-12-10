/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.WPluckCore
import Mathlib.Tactic.NormNum

/-!
# Tests for `RealWPluck.WPluckCore`

Concrete checks for `isUnspread_empty`, `pruneFamily` removing a dominated set while preserving
`eval`, and `exists_wpluck_step` strictly decreasing `familyPotential` on a non-unspread family.
-/

public section

namespace CslibFrontierTests.RealWPluckWPluckCore

open Cslib.Circuits.Monotone.RealWPluck

/-- Sharp boundary witness for `isUnspread_empty`: `∅` is `(1 / 2)`-unspread of width `1`,
whereas `0`-unspreadness fails for `ℓ = 1` (`0 < 0 ^ 1` is false). -/
example :
    IsUnspread (1 / 2 : ℝ) 1 (∅ : Finset (Finset (Fin 2))) ∧
      ¬ IsUnspread (0 : ℝ) 1 (∅ : Finset (Finset (Fin 2))) := by
  refine ⟨isUnspread_empty (by norm_num), fun h => ?_⟩
  have hlt := h.right ∅ 1 (by simp) le_rfl
  simp at hlt

/-- `pruneFamily` removes a dominated superset `{0}` (`weight ∅ = 2 ≥ 1 = weight {0}`), yields a
pruned family, and preserves evaluation on `{0}`. -/
example :
    let F : WeightedFamily (Fin 2) :=
      { dom := {∅, {0}}
        empty_mem := by simp
        weight := fun T => if T = ∅ then 2 else 1 }
    (pruneFamily F).dom = {∅} ∧ (pruneFamily F).IsPruned ∧
      (pruneFamily F).eval {0} = F.eval {0} := by
  intro F
  refine ⟨?_, pruneFamily_isPruned F, pruneFamily_eval F {0}⟩
  ext T
  simp only [pruneFamily, F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hdom⟩
    · rfl
    · have hlt := hdom ∅ (Or.inl rfl) (Finset.empty_ssubset.mpr (Finset.singleton_nonempty 0))
      norm_num at hlt
  · rintro rfl
    refine ⟨Or.inl rfl, fun K _ hK => ?_⟩
    exact absurd hK (Finset.not_ssubset_empty K)

/-- `exists_wpluck_step` produces an elementary plucking step strictly decreasing `familyPotential`
on the pruned non-`2`-unspread family `{∅, {0}, {1}}` of width `1` (also exercising `0 < r`). -/
example :
    let F : WeightedFamily (Fin 2) :=
      { dom := {∅, {0}, {1}}
        empty_mem := by simp
        weight := fun T => if T = ∅ then 0 else 1 }
    ∃ st : StepData (Fin 2) 1 (2 : ℝ),
      st.famBefore = F ∧ familyPotential st.famAfter.dom < familyPotential F.dom := by
  intro F
  have hpruned : F.IsPruned := by
    intro K hK T hT hKT
    have hKcard : K.card < T.card := Finset.card_lt_card hKT
    have hTle : T.card ≤ 1 := by
      rcases Finset.mem_insert.mp hT with rfl | hT'
      · simp
      · rcases Finset.mem_insert.mp hT' with rfl | hT''
        · simp
        · rw [Finset.mem_singleton.mp hT'']; simp
    have hK0 : K = ∅ := Finset.card_eq_zero.mp (by omega)
    have hTne : T ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
    subst hK0
    simp [F, hTne]
  have hwidth : ∀ T ∈ F.dom, T.card ≤ 1 := by
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT'
    · simp
    · rcases Finset.mem_insert.mp hT' with rfl | hT''
      · simp
      · rw [Finset.mem_singleton.mp hT'']; simp
  have hnot : ¬ IsUnspread (2 : ℝ) 1 F.dom := by
    intro hun
    have hlt := hun.right ∅ 1 (by simp) le_rfl
    have hfilt : F.dom.filter (fun T => T.card = 1 ∧ ∅ ⊆ T) = {{0}, {1}} := by
      ext T
      simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.empty_subset, and_true]
      constructor
      · rintro ⟨rfl | rfl | rfl, hc⟩
        · simp at hc
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨Or.inr (Or.inr rfl), by simp⟩
    rw [hfilt] at hlt
    have hcard : ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))).card = 2 := by decide
    rw [hcard, Finset.card_empty] at hlt
    norm_num at hlt
  obtain ⟨st, hst⟩ := exists_wpluck_step (by norm_num : (0 : ℝ) < 2) F hpruned hwidth hnot
  exact ⟨st, hst, by have := st.pot_drop; rw [hst] at this; omega⟩

end CslibFrontierTests.RealWPluckWPluckCore
