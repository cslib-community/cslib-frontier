/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.Geometry.CAT0.Cone
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Completions of CN spaces and of Euclidean cones

Let `X` be a pseudometric space in which any two points have a midpoint with the CN inequality of
Bruhat and Tits. Its metric completion is a complete CAT(0) space in the sense of
`Cslib.CompleteCAT0Space` (`Cslib.CompleteCAT0Space.completion`). The midpoint map is jointly
Lipschitz, so it extends to the completion and the CN inequality follows by density.

A Euclidean cone structure on `X` extends to the completion (`Cslib.CAT0.EuclideanCone.completion`).
For nonnegative factors the extended dilations agree on the image of `X` with the original ones
(`Cslib.CAT0.EuclideanCone.completion_dilate_coe`).

These constructions apply to the CN and dilation laws for finite flags
[OpenAI2026HamiltonianPermanent, Proposition 9.3 and Section 10.2].

## Main definitions

* `Cslib.CAT0.EuclideanCone.completion`: the cone structure on the metric completion.

## Main results

* `Cslib.CompleteCAT0Space.completion`: CN midpoint witnesses give a complete CAT(0) completion.
* `Cslib.CAT0.EuclideanCone.completion_dilate_coe`: nonnegative dilations agree with the original
  dilations on the image of the source space.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Proposition 9.3 and
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open UniformSpace

namespace Cslib

variable {X : Type*} [PseudoMetricSpace X]

open CAT0 in
/-- **The completion of a CN space is a complete CAT(0) space.** -/
theorem CompleteCAT0Space.completion
    (h : ∀ x y : X, ∃ m : X, IsPointAt x y (1 / 2) m) :
    CompleteCAT0Space (Completion X) := by
  choose m hm using h
  have huc : UniformContinuous₂ m := (IsPointAt.lipschitzWith_mid hm).uniformContinuous
  refine { exists_mid := fun x y => ⟨Completion.map₂ m x y, fun z => ?_⟩ }
  induction x, y, z using Completion.induction_on₃ with
  | hp =>
    apply isClosed_le _ (by fun_prop)
    exact ((continuous_snd.comp continuous_snd).dist
      (Completion.continuous_map₂ continuous_fst (continuous_fst.comp continuous_snd))).pow 2
  | ih a b c =>
    rw [Completion.map₂_coe_coe a b m huc]
    simpa only [Completion.dist_eq] using hm a b c

namespace CAT0.EuclideanCone

variable (C : EuclideanCone X)

private theorem uniformContinuous_dilate {τ : ℝ} (hτ : 0 ≤ τ) : UniformContinuous (C.dilate τ) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal τ) fun a b => by
    rw [Real.coe_toNNReal _ hτ, C.dist_dilate_dilate hτ]).uniformContinuous

/-- **The completion of a Euclidean cone.** The cone law makes every nonnegative dilation
Lipschitz, so the dilations extend to the metric completion. -/
@[expose] noncomputable def completion : EuclideanCone (Completion X) where
  tip := C.tip
  dilate τ := Completion.map (C.dilate τ)
  dist_dilate_sq τ hτ x z := by
    induction x, z using Completion.induction_on₂ with
    | hp =>
      refine isClosed_eq (by fun_prop) ?_
      simp only [pairing]
      fun_prop
    | ih a b =>
      rw [Completion.map_coe (C.uniformContinuous_dilate hτ)]
      simpa only [pairing, Completion.dist_eq] using C.dist_dilate_sq τ hτ a b

/-- The completion dilation by a nonnegative factor agrees with the source dilation. -/
theorem completion_dilate_coe {τ : ℝ} (hτ : 0 ≤ τ) (x : X) :
    C.completion.dilate τ (x : Completion X) = (C.dilate τ x : Completion X) :=
  Completion.map_coe (C.uniformContinuous_dilate hτ) _

end CAT0.EuclideanCone

end Cslib
