/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.SpanRank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Concrete tests for `Foundations.LinearAlgebra.SpanRank`

Exercises `LinearMap.rank_le_sum_of_mem_span_range` and
`Submodule.exists_linearIndependent_fin_subfamily` on concrete rational vector spaces,
including non-trivial linear combinations of rank-one projections, a redundant `Fin 3` family
spanning `ℚ²`, and empty / all-zero boundary cases.
-/

namespace CslibFrontierTests.Foundations.LinearAlgebra.SpanRank

/-- A linear combination of two rank-at-most-one maps on `ℚ³` has cardinal rank at most `2`. -/
example :
    let g₀ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
      (LinearMap.proj (0 : Fin 3)).smulRight ![1, 0, 0]
    let g₁ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
      (LinearMap.proj (1 : Fin 3)).smulRight ![0, 1, 0]
    ((2 : ℚ) • g₀ + (-3 : ℚ) • g₁).rank ≤ 2 := by
  intro g₀ g₁
  let family : Fin 2 → (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) := ![g₀, g₁]
  have hmem : (2 : ℚ) • g₀ + (-3 : ℚ) • g₁ ∈ Submodule.span ℚ (Set.range family) :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hbound : ∀ i : Fin 2, (family i).rank ≤ (1 : ℕ) := by
    intro i
    have hsmul (u : Fin 3 → ℚ) (φ : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) :
        (φ.smulRight u).rank ≤ (1 : ℕ) := by
      have hle : LinearMap.range (φ.smulRight u) ≤ Submodule.span ℚ ({u} : Set (Fin 3 → ℚ)) := by
        rintro _ ⟨x, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact (Submodule.rank_mono hle).trans (by simpa using rank_span_le (R := ℚ) ({u} : Set _))
    fin_cases i
    · exact hsmul ![1, 0, 0] (LinearMap.proj (0 : Fin 3))
    · exact hsmul ![0, 1, 0] (LinearMap.proj (1 : Fin 3))
  have h := LinearMap.rank_le_sum_of_mem_span_range
    ((2 : ℚ) • g₀ + (-3 : ℚ) • g₁) family (fun _ => 1) hmem hbound
  simpa [one_add_one_eq_two] using h

/-- Boundary case: any map in the span of the empty family has rank at most `0`. -/
example (f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))
    (hf : f ∈ Submodule.span ℚ (Set.range (Fin.elim0 : Fin 0 → _))) :
    f.rank ≤ 0 := by
  have h := LinearMap.rank_le_sum_of_mem_span_range
    f (Fin.elim0 : Fin 0 → _) Fin.elim0 hf (fun i => i.elim0)
  simpa using h

/-- A redundant `Fin 3` family spanning `ℚ²` extracts a `Fin 2` linearly independent subfamily. -/
example :
    let v : Fin 3 → (Fin 2 → ℚ) := ![![1, 0], ![2, 0], ![0, 1]]
    ∃ a : Fin 2 → Fin 3, Function.Injective a ∧
      Submodule.span ℚ (Set.range (v ∘ a)) = Submodule.span ℚ (Set.range v) ∧
      LinearIndependent ℚ (v ∘ a) := by
  intro v
  obtain ⟨k, a, ha_inj, hspan, hli⟩ := Submodule.exists_linearIndependent_fin_subfamily ℚ v
  have htop : Submodule.span ℚ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • v 0 + x 1 • v 2 := by
      ext i
      fin_cases i <;> simp [v]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hk : k = 2 := by
    have hcard := finrank_span_eq_card hli
    rw [hspan, htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at hcard
    exact hcard.symm
  subst hk
  exact ⟨a, ha_inj, hspan, hli⟩

/-- Boundary case: extracting a linearly independent subfamily from `Fin 0` gives `k = 0`. -/
example :
    ∃ a : Fin 0 → Fin 0, Function.Injective a ∧
      Submodule.span ℚ (Set.range ((Fin.elim0 : Fin 0 → Fin 2 → ℚ) ∘ a)) =
        Submodule.span ℚ (Set.range (Fin.elim0 : Fin 0 → Fin 2 → ℚ)) ∧
      LinearIndependent ℚ ((Fin.elim0 : Fin 0 → Fin 2 → ℚ) ∘ a) := by
  obtain ⟨k, a, ha_inj, hspan, hli⟩ :=
    Submodule.exists_linearIndependent_fin_subfamily ℚ (Fin.elim0 : Fin 0 → Fin 2 → ℚ)
  have hk : k = 0 := by
    by_contra hne
    exact Fin.elim0 (a ⟨0, Nat.pos_of_ne_zero hne⟩)
  subst hk
  exact ⟨a, ha_inj, hspan, hli⟩

/-- Degenerate case: an all-zero `Fin 3` family extracts an empty linearly independent subfamily. -/
example :
    ∃ a : Fin 0 → Fin 3, Function.Injective a ∧
      Submodule.span ℚ (Set.range ((fun _ : Fin 3 => (0 : Fin 2 → ℚ)) ∘ a)) =
        Submodule.span ℚ (Set.range (fun _ : Fin 3 => (0 : Fin 2 → ℚ))) ∧
      LinearIndependent ℚ ((fun _ : Fin 3 => (0 : Fin 2 → ℚ)) ∘ a) := by
  obtain ⟨k, a, ha_inj, hspan, hli⟩ :=
    Submodule.exists_linearIndependent_fin_subfamily ℚ (fun _ : Fin 3 => (0 : Fin 2 → ℚ))
  have hk : k = 0 := by
    by_contra hne
    exact hli.ne_zero ⟨0, Nat.pos_of_ne_zero hne⟩ rfl
  subst hk
  exact ⟨a, ha_inj, hspan, hli⟩

end CslibFrontierTests.Foundations.LinearAlgebra.SpanRank
