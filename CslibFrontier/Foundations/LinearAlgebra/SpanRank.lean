/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, finite-span linear-map rank bounds and Fin-indexed spanning bases)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Span-based rank bounds and `Fin`-indexed linearly independent subfamilies

Two basic linear-algebra lemmas for finite families of vectors and linear maps:

1. Any linear map in the span of a finitely indexed family of linear maps over a field has
   cardinal rank bounded by the sum of natural-number rank budgets for the generators.
2. Any `Fin`-indexed family of vectors over a division ring contains a `Fin`-indexed linearly
   independent subfamily with the same span.

## Main results

* `LinearMap.rank_le_sum_of_mem_span_range`: cardinal rank bound for a linear map in the span
  of a finitely indexed family of linear maps with per-generator rank budgets.
* `Submodule.exists_linearIndependent_fin_subfamily`: extraction of a `Fin`-indexed linearly
  independent spanning subfamily from any `Fin`-indexed vector family over a division ring.
-/

public section

/-- If a `K`-linear map `f` lies in the span of a finitely indexed family `family` whose members
satisfy `(family i).rank ≤ budget i`, then `f.rank` is at most the sum of the budgets. -/
theorem LinearMap.rank_le_sum_of_mem_span_range {K A B : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {ι : Type*} [Fintype ι] (f : A →ₗ[K] B)
    (family : ι → A →ₗ[K] B) (budget : ι → ℕ)
    (hmem : f ∈ Submodule.span K (Set.range family))
    (hbound : ∀ i, (family i).rank ≤ budget i) :
    f.rank ≤ ∑ i, (budget i : Cardinal) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  exact (LinearMap.rank_finsetSum_le Finset.univ fun i => c i • family i).trans <|
    Finset.sum_le_sum fun i _ =>
      (Submodule.rank_mono (LinearMap.range_smul_le_range (family i) (c i))).trans (hbound i)

/-- Every `Fin`-indexed family of vectors over a division ring admits a `Fin`-indexed linearly
independent subfamily with the same span. -/
theorem Submodule.exists_linearIndependent_fin_subfamily (K : Type*) {V : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V] {h : ℕ} (v : Fin h → V) :
    ∃ (k : ℕ) (a : Fin k → Fin h), Function.Injective a ∧
      Submodule.span K (Set.range (v ∘ a)) = Submodule.span K (Set.range v) ∧
      LinearIndependent K (v ∘ a) := by
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' K v
  have : Finite κ := Finite.of_injective a ha_inj
  let : Fintype κ := Fintype.ofFinite κ
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, a ∘ e, ha_inj.comp e.injective, ?_, hli.comp e e.injective⟩
  rw [← Function.comp_assoc, e.surjective.range_comp, hspan]

end
