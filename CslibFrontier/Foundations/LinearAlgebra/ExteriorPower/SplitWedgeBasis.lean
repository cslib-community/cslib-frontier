/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.LinearAlgebra.ExteriorPower.SplitWedge

/-!
# Expanding exterior inputs in split bases

For two jointly spanning maps, the split wedge maps span each exterior power.
Expanding each preimage in a tensor product basis gives one coefficient matrix per
degree split. The expansion need not be unique.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Module TensorProduct Finset
open scoped DirectSum

namespace exteriorPower

variable {K E X Y : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- Every merged input is a sum of the split-sector basis wedges. One local coefficient
matrix for each split suffices. -/
theorem exists_splitWedgeMap_sum (f : X →ₗ[K] E) (g : Y →ₗ[K] E) (hfg : f.range ⊔ g.range = ⊤)
    (d : ℕ) {α β : Fin (d + 1) → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (a : ∀ i, Basis (α i) K (⋀[K]^(i : ℕ) X))
    (b : ∀ i, Basis (β i) K (⋀[K]^(d - i) Y)) (x : ⋀[K]^d E) :
    ∃ c : ∀ i, α i × β i → K, x = ∑ i, ∑ j : α i × β i,
      c i j • splitWedgeMap f g d i (a i j.1 ⊗ₜ[K] b i j.2) := by
  obtain ⟨t, rfl⟩ := mergeWedgeMap_surjective f g hfg d x
  let B (i) := (a i).tensorProduct (b i)
  refine ⟨fun i => (B i).repr (t i), ?_⟩
  calc
    mergeWedgeMap f g d t = ∑ i, splitWedgeMap f g d i (t i) := by
      conv_lhs => rw [← DirectSum.sum_univ_of t]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => mergeWedgeMap_lof f g d i (t i))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have h := congrArg (splitWedgeMap f g d i) ((B i).sum_repr (t i)).symm
      simpa only [map_sum, map_smul, B, Basis.tensorProduct_apply'] using h

end exteriorPower
