/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.LinarithCast
import Mathlib.FieldTheory.Finite.Basic

/-!
# Shannon Entropy of Linear Images of Uniform Finite Vector Spaces

This module computes the exact Shannon entropy and conditional entropy of `F`-linear images of the
uniform distribution on a finite vector space `V` over a finite field `F`:

* `Cslib.Probability.PMF.entropy_map_linearMap_uniform`: pushing `PMF.uniformOfFintype V` along
  `L : V →ₗ[F] W` yields `finrank F (LinearMap.range L) * log₂ |F|`.
* `Cslib.Probability.PMF.conditionalEntropy_map_linearMap_uniform`: conditional entropy
  `H(L₂(X) | L₁(X)) = (dim range (L₁.prod L₂) - dim range L₁) * log₂ |F|`.
* `Cslib.Probability.PMF.conditionalEntropy_map_linearMap_uniform_eq_ker`: rank-nullity form
  `H(L₂(X) | L₁(X)) = (dim ker L₁ - dim (ker L₁ ⊓ ker L₂)) * log₂ |F|`.

## Main results

* `Cslib.Probability.PMF.entropy_map_linearMap_uniform`
* `Cslib.Probability.PMF.conditionalEntropy_map_linearMap_uniform`
* `Cslib.Probability.PMF.conditionalEntropy_map_linearMap_uniform_eq_ker`
-/

public section

namespace Cslib.Probability.PMF

variable {F V W W₁ W₂ : Type*}
variable [Field F] [Fintype F]
variable [AddCommGroup V] [Module F V] [Fintype V]
variable [AddCommGroup W] [Module F W] [Finite W]
variable [AddCommGroup W₁] [Module F W₁] [Finite W₁]
variable [AddCommGroup W₂] [Module F W₂] [Finite W₂]

/-- Pushing the uniform distribution on a finite `F`-vector space `V` forward along an `F`-linear
map `L : V →ₗ[F] W` yields Shannon entropy `finrank F (LinearMap.range L) * log₂ |F|`. -/
theorem entropy_map_linearMap_uniform (L : V →ₗ[F] W) :
    entropy ((PMF.uniformOfFintype V).map L) =
      (Module.finrank F (LinearMap.range L) : ℝ) * Real.logb 2 (Fintype.card F) := by
  classical
  let := Fintype.ofFinite (LinearMap.range L)
  have hcomp : (L : V → W) = (LinearMap.range L).subtype ∘ L.rangeRestrict := rfl
  have hunif :
      (PMF.uniformOfFintype V).map L.rangeRestrict =
        PMF.uniformOfFintype (LinearMap.range L) :=
    uniformOfFintype_map_addHom L.rangeRestrict.toAddMonoidHom L.surjective_rangeRestrict
  rw [hcomp, ← PMF.map_comp, hunif,
    entropy_map_of_injective _ (Submodule.injective_subtype _),
    entropy_uniform]
  have hcard : Fintype.card (LinearMap.range L) =
      Fintype.card F ^ Module.finrank F (LinearMap.range L) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card]
  rw [hcard, Nat.cast_pow, Real.logb_pow]

/-- Conditional entropy `H(L₂(X) | L₁(X))` for two `F`-linear maps from a uniform finite vector
space `V`, in terms of range dimensions. -/
theorem conditionalEntropy_map_linearMap_uniform (L₁ : V →ₗ[F] W₁) (L₂ : V →ₗ[F] W₂) :
    conditionalEntropy ((PMF.uniformOfFintype V).map fun v => (L₁ v, L₂ v)) =
      ((Module.finrank F (LinearMap.range (L₁.prod L₂)) : ℝ) -
        (Module.finrank F (LinearMap.range L₁) : ℝ)) * Real.logb 2 (Fintype.card F) := by
  rw [conditionalEntropy, PMF.map_comp]
  change entropy ((PMF.uniformOfFintype V).map (L₁.prod L₂)) -
    entropy ((PMF.uniformOfFintype V).map L₁) = _
  rw [entropy_map_linearMap_uniform (L₁.prod L₂), entropy_map_linearMap_uniform L₁]
  ring

/-- Conditional entropy `H(L₂(X) | L₁(X))` for two `F`-linear maps from a uniform finite vector
space `V`, in terms of kernel dimensions:
`H(L₂(X) | L₁(X)) = (dim ker L₁ - dim (ker L₁ ⊓ ker L₂)) * log₂ |F|`. -/
theorem conditionalEntropy_map_linearMap_uniform_eq_ker (L₁ : V →ₗ[F] W₁) (L₂ : V →ₗ[F] W₂) :
    conditionalEntropy ((PMF.uniformOfFintype V).map fun v => (L₁ v, L₂ v)) =
      ((Module.finrank F (LinearMap.ker L₁) : ℝ) -
        (Module.finrank F (LinearMap.ker L₁ ⊓ LinearMap.ker L₂ : Submodule F V) : ℝ)) *
        Real.logb 2 (Fintype.card F) := by
  rw [conditionalEntropy_map_linearMap_uniform L₁ L₂]
  have h1 := LinearMap.finrank_range_add_finrank_ker L₁
  have h12 := LinearMap.finrank_range_add_finrank_ker (L₁.prod L₂)
  rw [LinearMap.ker_prod] at h12
  have hdiff :
      (Module.finrank F (LinearMap.range (L₁.prod L₂)) : ℝ) -
        (Module.finrank F (LinearMap.range L₁) : ℝ) =
      (Module.finrank F (LinearMap.ker L₁) : ℝ) -
        (Module.finrank F (LinearMap.ker L₁ ⊓ LinearMap.ker L₂ : Submodule F V) : ℝ) := by
    cast_linarith [h1, h12]
  rw [hdiff]

end Cslib.Probability.PMF
