/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Splitting a rectangle covered by two triangles

If every pair of a rectangle lies in one of two triangles `a₁ x < b₁ y` or `a₂ x < b₂ y`, a
median threshold for `a₁` yields a subrectangle inside a single triangle that keeps at least
half of each side, as in [GargGoosKamathSokolov2020]. The DAG lifting proof descends through
a triangle DAG with this step; it does not depend on the gadget or the search problem.

## Main results

* `Cslib.Communication.Lifting.exists_subrectangle_of_triangle_union`: the half-size
  subrectangle inside one of the two triangles.

## References

* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from
  Resolution*][GargGoosKamathSokolov2020]
-/

public section

namespace Cslib.Communication.Lifting

open Finset

private theorem exists_median_threshold {X : Type*} {P₀ : Finset X} (hP₀ : P₀.Nonempty)
    (a : X → ℤ) :
    ∃ θ : ℤ,
      P₀.card ≤ 2 * (P₀.filter fun x => a x ≤ θ).card ∧
      P₀.card ≤ 2 * (P₀.filter fun x => θ ≤ a x).card := by
  classical
  let T := P₀.image a
  have hT : T.Nonempty := hP₀.image a
  let S := T.filter fun θ => P₀.card ≤ 2 * (P₀.filter fun x => a x ≤ θ).card
  have hS : S.Nonempty := by
    refine ⟨T.max' hT, mem_filter.2 ⟨max'_mem T hT, ?_⟩⟩
    have hsub : P₀.filter (fun x => a x ≤ T.max' hT) = P₀ :=
      filter_true_of_mem fun x hx => le_max' T _ (mem_image_of_mem _ hx)
    rw [hsub]
    omega
  -- Choose the minimal threshold achieving at least half of `P₀` below or at `θ`.
  let θ := S.min' hS
  refine ⟨θ, (mem_filter.1 (min'_mem S hS)).2, ?_⟩
  let Plt := P₀.filter fun x => a x < θ
  have hpart : Plt.card + (P₀.filter fun x => θ ≤ a x).card = P₀.card := by
    simpa only [Plt, not_lt] using card_filter_add_card_filter_not (s := P₀) (fun x => a x < θ)
  -- By minimality of `θ`, strictly fewer than half of `P₀` lie strictly below `θ`.
  by_cases hPlt : Plt.Nonempty
  · let Tlt := Plt.image a
    have hTlt : Tlt.Nonempty := hPlt.image a
    let θ' := Tlt.max' hTlt
    obtain ⟨x₀, hx₀, hax₀⟩ := mem_image.1 (max'_mem Tlt hTlt)
    have hθ'_mem_T : θ' ∈ T := mem_image.2 ⟨x₀, (mem_filter.1 hx₀).1, hax₀⟩
    have hθ'_lt : θ' < θ := by
      have hxlt : a x₀ < θ := (mem_filter.1 hx₀).2
      omega
    have hθ'_not_S : θ' ∉ S := fun hm => (not_lt_of_ge (min'_le S θ' hm)) hθ'_lt
    have hPlt_eq : Plt = P₀.filter fun x => a x ≤ θ' := by
      ext x
      simp only [Plt, mem_filter, and_congr_right_iff]
      intro hx
      exact ⟨fun h => le_max' Tlt _ (mem_image.2 ⟨x, mem_filter.2 ⟨hx, h⟩, rfl⟩),
        fun h => lt_of_le_of_lt h hθ'_lt⟩
    simp only [S, mem_filter, hθ'_mem_T, true_and, not_le] at hθ'_not_S
    rw [← hPlt_eq] at hθ'_not_S
    omega
  · rw [not_nonempty_iff_eq_empty.1 hPlt, card_empty, zero_add] at hpart
    omega

/-- A binary triangle cover admits a monochromatic subrectangle retaining
at least half of each side. -/
theorem exists_subrectangle_of_triangle_union {X Y : Type*}
    {P₀ : Finset X} {Q₀ : Finset Y} (a₁ a₂ : X → ℤ) (b₁ b₂ : Y → ℤ)
    (hcov : ∀ x ∈ P₀, ∀ y ∈ Q₀, a₁ x < b₁ y ∨ a₂ x < b₂ y) :
    ∃ (useFirst : Bool) (A' : Finset X) (B' : Finset Y),
      A' ⊆ P₀ ∧ B' ⊆ Q₀ ∧ P₀.card ≤ 2 * A'.card ∧ Q₀.card ≤ 2 * B'.card ∧
      ∀ x ∈ A', ∀ y ∈ B', (if useFirst then a₁ x < b₁ y else a₂ x < b₂ y) := by
  classical
  rcases P₀.eq_empty_or_nonempty with rfl | hP₀
  · exact ⟨true, ∅, Q₀, empty_subset _, Subset.rfl, by simp, by omega, by simp⟩
  obtain ⟨θ, hle_θ, hge_θ⟩ := exists_median_threshold hP₀ a₁
  by_cases hQ1 : Q₀.card ≤ 2 * (Q₀.filter fun y => θ < b₁ y).card
  · refine ⟨true, P₀.filter (fun x => a₁ x ≤ θ), Q₀.filter (fun y => θ < b₁ y),
      filter_subset _ _, filter_subset _ _, hle_θ, hQ1, fun x hx y hy => ?_⟩
    simp only [↓reduceIte]
    exact lt_of_le_of_lt (mem_filter.1 hx).2 (mem_filter.1 hy).2
  · have hQpart : (Q₀.filter fun y => θ < b₁ y).card +
        (Q₀.filter fun y => b₁ y ≤ θ).card = Q₀.card := by
      simpa only [not_lt] using card_filter_add_card_filter_not (s := Q₀) (fun y => θ < b₁ y)
    refine ⟨false, P₀.filter (fun x => θ ≤ a₁ x), Q₀.filter (fun y => b₁ y ≤ θ),
      filter_subset _ _, filter_subset _ _, hge_θ, by omega, fun x hx y hy => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hx' := mem_filter.1 hx
    have hy' := mem_filter.1 hy
    rcases hcov x hx'.1 y hy'.1 with h1 | h2
    · exact absurd h1 (by omega)
    · exact h2

end Cslib.Communication.Lifting
