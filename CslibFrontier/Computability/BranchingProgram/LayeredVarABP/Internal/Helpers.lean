/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.LayeredVarABP.Basic

/-!
# Shared cross-submodule index-transport helpers for `LayeredVarABP`

Provides the two cross-file proof helpers (`edgeLabel_congr` and `sum_fin_congr`) shared by
`Paths` and `Composition`. Imported privately by those submodules only.
-/

public section

namespace Cslib.BranchingPrograms.LayeredVarABP.Internal

universe u

/-- Congruence for `LayeredVarABP.edgeLabel` across proof-irrelevant `Fin` index equalities. -/
theorem edgeLabel_congr {σ : Type u} (A : LayeredVarABP σ) {k₁ k₂ : Fin A.length} (hk : k₁ = k₂)
    {u₁ : Fin (A.layerSize ⟨k₁.val, Nat.lt_succ_of_lt k₁.isLt⟩)}
    {u₂ : Fin (A.layerSize ⟨k₂.val, Nat.lt_succ_of_lt k₂.isLt⟩)}
    {v₁ : Fin (A.layerSize ⟨k₁.val + 1, Nat.succ_lt_succ k₁.isLt⟩)}
    {v₂ : Fin (A.layerSize ⟨k₂.val + 1, Nat.succ_lt_succ k₂.isLt⟩)}
    (hu : u₁.val = u₂.val) (hv : v₁.val = v₂.val) :
    A.edgeLabel k₁ u₁ v₁ = A.edgeLabel k₂ u₂ v₂ := by
  subst hk
  rw [Fin.ext hu, Fin.ext hv]

/-- Reindex a `Fin` sum along a layer-size equality `m₁ = m₂`. -/
theorem sum_fin_congr {M : Type*} [AddCommMonoid M] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (f : Fin m₁ → M) (g : Fin m₂ → M) (hfg : ∀ u : Fin m₁, f u = g (u.cast hm)) :
    (∑ u : Fin m₁, f u) = ∑ u : Fin m₂, g u := by
  subst hm
  exact Finset.sum_congr rfl fun u _ => hfg u

end Cslib.BranchingPrograms.LayeredVarABP.Internal
