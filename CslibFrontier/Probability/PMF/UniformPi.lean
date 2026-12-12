/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.UniformRelabel

/-!
# Uniform distributions on finite function spaces

Collision probabilities when sampling a uniformly random function `f : ι → α`: a fixed coordinate
matches a constant `v` with probability `(Fintype.card α)⁻¹` (`eval_uniformOfFintype_pi_eq_const`),
and two distinct coordinates `r₀ ≠ r₁` agree with probability `(Fintype.card α)⁻¹`
(`eval_uniformOfFintype_pi_eq_pair`).

## Main results

* `Cslib.Probability.PMF.eval_uniformOfFintype_pi_eq_const`: probability that a uniform random
  function matches a constant at a given input.
* `Cslib.Probability.PMF.eval_uniformOfFintype_pi_eq_pair`: probability that a uniform random
  function collides on two distinct inputs.
* `Cslib.Probability.PMF.bind_uniformOfFintype_pi_pair`: sampling two distinct coordinates of a
  uniform random function agrees with two independent uniform draws.
* `Cslib.Probability.PMF.uniformOfFintype_fin_succ`: splitting a uniform distribution on
  `Fin (d + 1) → α` into its head coordinate and tail.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Testing whether a uniformly random function `f : ι → α` agrees with a fixed value `v` at
coordinate `r` accepts with probability `(Fintype.card α)⁻¹`. -/
theorem eval_uniformOfFintype_pi_eq_const {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [DecidableEq α] (r : ι) (v : α) :
    ((PMF.uniformOfFintype (ι → α)).bind fun f => PMF.pure (decide (v = f r))) true =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  let e : Unit ↪ ι := ⟨fun _ => r, fun _ _ _ => rfl⟩
  have hmap : ((PMF.uniformOfFintype (ι → α)).map (fun f => f r)) = PMF.uniformOfFintype α := by
    calc (PMF.uniformOfFintype (ι → α)).map (fun f => f r)
        = ((PMF.uniformOfFintype (ι → α)).map (fun f u => f (e u))).map
            (Equiv.funUnique Unit α) := by
            rw [PMF.map_comp]; rfl
      _ = (PMF.uniformOfFintype (Unit → α)).map (Equiv.funUnique Unit α) := by
            rw [uniformOfFintype_pi_map_comp_embedding e]
      _ = PMF.uniformOfFintype α := uniformOfFintype_map_equiv _
  have heq : ((PMF.uniformOfFintype (ι → α)).bind fun f => PMF.pure (decide (v = f r))) =
      ((PMF.uniformOfFintype α).bind fun x => PMF.pure (decide (v = x))) := by
    rw [← hmap, PMF.bind_map]
    rfl
  rw [heq, uniformOfFintype_bind_decide_eq_apply_true]

/-- Binding two distinct coordinates `r₀ ≠ r₁` of a uniform random function `g : ι → α` agrees
with binding two independent uniform draws from `α`. -/
theorem bind_uniformOfFintype_pi_pair {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] {r₀ r₁ : ι} (hne : r₀ ≠ r₁) (f : α → α → PMF β) :
    ((PMF.uniformOfFintype (ι → α)).bind fun g => f (g r₀) (g r₁)) =
      (PMF.uniformOfFintype α).bind fun x₀ =>
        (PMF.uniformOfFintype α).bind fun x₁ => f x₀ x₁ := by
  let e : Bool ↪ ι := ⟨fun b => bif b then r₀ else r₁, fun b₁ b₂ h => by
    cases b₁ <;> cases b₂ <;> first | rfl | exact absurd h hne | exact absurd h.symm hne⟩
  have hmap : ((PMF.uniformOfFintype (ι → α)).bind fun g => f (g r₀) (g r₁)) =
      (PMF.uniformOfFintype (Bool → α)).bind fun g => f (g true) (g false) := by
    rw [← uniformOfFintype_pi_map_comp_embedding e, PMF.bind_map]
    rfl
  rw [hmap]
  relabel_uniform ((Equiv.boolArrowEquivProd α).trans (Equiv.prodComm α α))

/-- Testing whether two distinct coordinates `r₀ ≠ r₁` of a uniformly random function `f : ι → α`
agree accepts with probability `(Fintype.card α)⁻¹`. -/
theorem eval_uniformOfFintype_pi_eq_pair {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [DecidableEq α] {r₀ r₁ : ι} (hne : r₀ ≠ r₁) :
    ((PMF.uniformOfFintype (ι → α)).bind fun f => PMF.pure (decide (f r₀ = f r₁))) true =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [bind_uniformOfFintype_pi_pair hne (fun x₀ x₁ => PMF.pure (decide (x₀ = x₁)))]
  exact bind_apply_of_forall _ uniformOfFintype_bind_decide_eq_apply_true

/-- Splitting a uniform distribution on `Fin (d + 1) → α` into its head coordinate and tail. -/
theorem uniformOfFintype_fin_succ {α : Type*} [Fintype α] [Nonempty α] (d : ℕ) :
    PMF.uniformOfFintype (Fin (d + 1) → α) =
      (PMF.uniformOfFintype α).bind fun a =>
        (PMF.uniformOfFintype (Fin d → α)).map (Fin.cons a) := by
  relabel_uniform (Fin.consEquiv fun _ : Fin (d + 1) => α)

end Cslib.Probability.PMF
