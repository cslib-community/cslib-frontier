/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
public import CslibFrontier.MachineLearning.OnlineLearning.RelativeSmoothness
public import Mathlib.Topology.EMetricSpace.Lipschitz
import CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth convex optimization and gradient descent baselines

Provides the core smoothness theory on a real inner product space `E` for first-order convex
optimization ([Nesterov2004, §2.1]):

* **Quadratic upper bound / `L`-smoothness (`IsLSmoothOn`)**:
  `f y ≤ f x + ⟪grad x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2` for `x, y ∈ K`, unified directly with
  `Cslib.MachineLearning.OnlineLearning.OCO.IsRelativelySmoothOn` for the Euclidean Bregman
  generator `z ↦ ‖z‖ ^ 2 / 2` (`isLSmoothOn_iff_isRelativelySmoothOn`).
* **Calculus descent lemmas**: bridges from global `HasGradientAt` + `LipschitzWith L grad`
  (directly reusing `image_le_of_lipschitzWith_hasFDerivAt`) and from domain-restricted
  `HasGradientWithinAt` + `LipschitzOnWith L grad K` on any convex set `K`.
* **Co-coercivity and Polyak–Łojasiewicz (PL) inequalities** ([Nesterov2004, Theorems 2.1.5 and
  2.1.10]): `f x + ⟪grad x, y - x⟫ + 1 / (2 * L) * ‖grad y - grad x‖ ^ 2 ≤ f y`,
  `1 / L * ‖grad x - grad y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫`, Lipschitz continuity of the gradient,
  and the `μ`-strong-convexity PL bound `f x - f y ≤ 1 / (2 * μ) * ‖grad x‖ ^ 2`.
* **Gradient descent baselines (`gdIterate`)**: monotonic decrease, `O(L ‖x₀ - u‖² / (2 T))`
  last-iterate convergence for smooth convex objectives (reusing
  `Cslib.MachineLearning.OnlineLearning.OCO.bregman_relative_smooth_convergence_le`), and linear
  convergence `(1 - μ / L) ^ T` for `μ`-strongly convex `L`-smooth objectives.

## Main definitions

* `Cslib.Algorithms.Optimization.FirstOrder.IsLSmoothOn`: the `L`-smooth quadratic upper bound on
  a set `K`.
* `Cslib.Algorithms.Optimization.FirstOrder.gdIterate`: constant-step unconstrained gradient
  descent iterates `x (t + 1) = x t - η • grad (x t)`.

## Main results

* `Cslib.Algorithms.Optimization.FirstOrder.isLSmoothOn_iff_isRelativelySmoothOn`: equivalence with
  Euclidean relative smoothness.
* `Cslib.Algorithms.Optimization.FirstOrder.isLSmoothOn_univ_of_hasGradientAt_lipschitzWith`,
  `Cslib.Algorithms.Optimization.FirstOrder.isLSmoothOn_of_hasGradientWithinAt_lipschitzOnWith`:
  descent lemmas from Lipschitz gradients on `Set.univ` and on arbitrary convex sets `K`.
* `Cslib.Algorithms.Optimization.FirstOrder.IsLSmoothOn.descent_step_le`,
  `Cslib.Algorithms.Optimization.FirstOrder.IsLSmoothOn.descent_step_inv_le`: single-step gradient
  decrease inequalities.
* `Cslib.Algorithms.Optimization.FirstOrder.IsLSmoothOn.cocoercive_value_le`,
  `Cslib.Algorithms.Optimization.FirstOrder.IsLSmoothOn.cocoercive_inner_le`,
  `Cslib.Algorithms.Optimization.FirstOrder.IsLSmoothOn.norm_grad_sub_le`: co-coercivity and
  Lipschitz gradient converse for smooth convex functions ([Nesterov2004, Theorem 2.1.5]).
* `Cslib.Algorithms.Optimization.FirstOrder.pl_ineq_of_strongConvex`,
  `Cslib.Algorithms.Optimization.FirstOrder.mu_le_L_of_strongConvex_isLSmooth`: Polyak–Łojasiewicz
  inequality and condition-number bound `μ ≤ L`.
* `Cslib.Algorithms.Optimization.FirstOrder.gdIterate_convergence_le`,
  `Cslib.Algorithms.Optimization.FirstOrder.gdIterate_convergence_inv_le`: `O(1 / T)` smooth convex
  gradient descent convergence ([Nesterov2004, Corollary 2.1.2]).
* `Cslib.Algorithms.Optimization.FirstOrder.gdIterate_strongConvex_linear_rate`: `(1 - μ / L) ^ T`
  linear convergence of gradient descent for `μ`-strongly convex `L`-smooth objectives.

## References

* [Y. Nesterov, *Introductory Lectures on Convex Optimization*][Nesterov2004], §2.1
-/

public section

open Set
open scoped RealInnerProductSpace Topology

namespace Cslib.Algorithms.Optimization.FirstOrder

open Cslib.MachineLearning.OnlineLearning.OCO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### `L`-smoothness and Euclidean relative smoothness -/

/-- A function `f : E → ℝ` with gradient map `grad : E → E` is **`L`-smooth on `K`**
([Nesterov2004, §2.1.1]) if it satisfies the quadratic upper bound (descent inequality)
`f y ≤ f x + ⟪grad x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2` for all `x, y ∈ K`. -/
@[expose] def IsLSmoothOn (K : Set E) (L : ℝ) (f : E → ℝ) (grad : E → E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, f y ≤ f x + ⟪grad x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2

/-- `IsLSmoothOn` coincides with `IsRelativelySmoothOn` for the Euclidean Bregman generator
`z ↦ ‖z‖ ^ 2 / 2` with gradient `id`. -/
theorem isLSmoothOn_iff_isRelativelySmoothOn {K : Set E} {L : ℝ} {f : E → ℝ} {grad : E → E} :
    IsLSmoothOn K L f grad ↔
      IsRelativelySmoothOn K (fun z : E => ‖z‖ ^ 2 / 2) id L f grad := by
  constructor
  · intro h x hx y hy
    rw [bregmanDiv_sq_norm_half]
    linarith [h x hx y hy]
  · intro h x hx y hy
    have hxy := h x hx y hy
    rw [bregmanDiv_sq_norm_half] at hxy
    linarith

namespace IsLSmoothOn

/-- Restricting the domain preserves `L`-smoothness. -/
theorem mono_set {K K' : Set E} {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : IsLSmoothOn K L f grad) (hsub : K' ⊆ K) : IsLSmoothOn K' L f grad :=
  fun x hx y hy => hf x (hsub hx) y (hsub hy)

/-- Increasing the smoothness constant preserves `IsLSmoothOn`. -/
theorem mono_const {K : Set E} {L L' : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : IsLSmoothOn K L f grad) (hLL' : L ≤ L') : IsLSmoothOn K L' f grad := by
  intro x hx y hy
  have hxy := hf x hx y hy
  have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
  nlinarith

/-- The sum of an `L₁`-smooth function and an `L₂`-smooth function is `(L₁ + L₂)`-smooth. -/
theorem add {K : Set E} {L₁ L₂ : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    (hf₁ : IsLSmoothOn K L₁ f₁ g₁) (hf₂ : IsLSmoothOn K L₂ f₂ g₂) :
    IsLSmoothOn K (L₁ + L₂) (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  intro x hx y hy
  have h1 := hf₁ x hx y hy
  have h2 := hf₂ x hx y hy
  rw [inner_add_left]
  linarith

/-- Nonnegative scaling of an `L`-smooth function scales its smoothness constant. -/
theorem smul {K : Set E} {L c : ℝ} {f : E → ℝ} {grad : E → E}
    (hc : 0 ≤ c) (hf : IsLSmoothOn K L f grad) :
    IsLSmoothOn K (c * L) (fun x => c * f x) (fun x => c • grad x) := by
  intro x hx y hy
  have hxy := mul_le_mul_of_nonneg_left (hf x hx y hy) hc
  rw [real_inner_smul_left]
  linarith

/-- Subtracting a linear functional `z ↦ ⟪v, z⟫` preserves `L`-smoothness. -/
theorem sub_inner {K : Set E} {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : IsLSmoothOn K L f grad) (v : E) :
    IsLSmoothOn K L (fun z => f z - ⟪v, z⟫) (fun z => grad z - v) := by
  intro x hx y hy
  have hxy := hf x hx y hy
  dsimp only
  simp only [inner_sub_left, inner_sub_right] at hxy ⊢
  linarith

end IsLSmoothOn

/-- The quadratic `z ↦ (L / 2) * ‖z - x₀‖ ^ 2` with gradient `z ↦ L • (z - x₀)` is `L`-smooth on
every set `K`. -/
theorem isLSmoothOn_sq_norm_half (K : Set E) (L : ℝ) (x₀ : E) :
    IsLSmoothOn K L (fun z => L / 2 * ‖z - x₀‖ ^ 2) (fun z => L • (z - x₀)) := by
  intro x _ y _
  have hdiff : y - x₀ = (x - x₀) + (y - x) := by abel
  have hsq : ‖y - x₀‖ ^ 2 = ‖x - x₀‖ ^ 2 + 2 * ⟪x - x₀, y - x⟫ + ‖y - x‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real]
  dsimp only
  rw [real_inner_smul_left, hsq]
  linarith

/-! ### Calculus descent lemmas from Lipschitz gradients -/

/-- **Global descent lemma** ([Nesterov2004, Lemma 1.2.3]): in a real Hilbert space, if `f` has
gradient `grad x` at every `x` and `grad` is `L`-Lipschitz, then `f` is `L`-smooth on `Set.univ`.
Derived directly from `image_le_of_lipschitzWith_hasFDerivAt`. -/
theorem isLSmoothOn_univ_of_hasGradientAt_lipschitzWith [CompleteSpace E]
    {f : E → ℝ} {grad : E → E} {L : NNReal}
    (hgrad : ∀ x, HasGradientAt f (grad x) x) (hlip : LipschitzWith L grad) :
    IsLSmoothOn Set.univ L f grad := by
  intro x _ y _
  let f' : E → E →L[ℝ] ℝ := fun z => InnerProductSpace.toDual ℝ E (grad z)
  have hf' : ∀ z, HasFDerivAt f (f' z) z := fun z => (hgrad z).hasFDerivAt
  have hlip' : LipschitzWith L f' := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have hto := (InnerProductSpace.toDual ℝ E).isometry.dist_eq (grad a) (grad b)
    simpa only [f', hto] using hlip.dist_le_mul a b
  simpa only [f', InnerProductSpace.toDual_apply_apply] using
    image_le_of_lipschitzWith_hasFDerivAt hf' hlip' x y

/-- **Convex-domain descent lemma**: in a real Hilbert space, if `K` is convex, `f` has gradient
`grad x` within `K` at every `x ∈ K`, and `grad` is `L`-Lipschitz on `K`, then `f` is `L`-smooth
on `K`. -/
theorem isLSmoothOn_of_hasGradientWithinAt_lipschitzOnWith [CompleteSpace E]
    {K : Set E} {f : E → ℝ} {grad : E → E} {L : NNReal} (hK : Convex ℝ K)
    (hgrad : ∀ x ∈ K, HasGradientWithinAt f (grad x) K x) (hlip : LipschitzOnWith L grad K) :
    IsLSmoothOn K L f grad := by
  intro x hx y hy
  set h := y - x
  set seg : ℝ → E := fun t => x + t • h
  have hsegK : MapsTo seg (Icc (0 : ℝ) 1) K := fun t ht => by
    convert hK hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring) using 1
    simp only [seg, h]
    module
  set φ : ℝ → ℝ := fun t => f (seg t) - t * ⟪grad x, h⟫
  set φ' : ℝ → ℝ := fun t => ⟪grad (seg t), h⟫ - ⟪grad x, h⟫
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t := fun t ht => by
    have hseg_d : HasDerivWithinAt seg h (Icc (0 : ℝ) 1) t := by
      simpa only [one_smul, seg, id_eq] using
        (((hasDerivAt_id t).smul_const h).const_add x).hasDerivWithinAt
    have hcomp := (hgrad (seg t) (hsegK ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hseg_d hsegK
    simpa only [InnerProductSpace.toDual_apply_apply, Function.comp_def] using
      hcomp.fun_sub (hasDerivAt_mul_const ⟪grad x, h⟫).hasDerivWithinAt
  set B : ℝ → ℝ := fun t => f x + (L : ℝ) / 2 * ‖h‖ ^ 2 * t ^ 2
  have hB : ∀ t : ℝ, HasDerivAt B ((L : ℝ) * ‖h‖ ^ 2 * t) t := fun t => by
    convert ((hasDerivAt_pow 2 t).const_mul ((L : ℝ) / 2 * ‖h‖ ^ 2)).const_add (f x) using 1
    ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, φ' t ≤ (L : ℝ) * ‖h‖ ^ 2 * t := fun t ht => by
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hdist : ‖grad (seg t) - grad x‖ ≤ (L : ℝ) * (t * ‖h‖) := by
      have hlip_t := hlip.dist_le_mul (seg t) (hsegK htIcc) x hx
      simpa only [seg, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1] using hlip_t
    calc φ' t = ⟪grad (seg t) - grad x, h⟫ := by simp only [φ', inner_sub_left]
      _ ≤ ‖grad (seg t) - grad x‖ * ‖h‖ := real_inner_le_norm _ _
      _ ≤ (L : ℝ) * (t * ‖h‖) * ‖h‖ := by gcongr
      _ = (L : ℝ) * ‖h‖ ^ 2 * t := by ring
  have key := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht => (hφ t ht).continuousWithinAt)
    (fun t ht => (hφ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (by simp [φ, B, seg])
    (fun t _ => (hB t).continuousAt.continuousWithinAt)
    (fun t _ => (hB t).hasDerivWithinAt)
    hbound (right_mem_Icc.2 zero_le_one)
  simp only [φ, B, seg, one_smul, one_mul, one_pow, mul_one, h, add_sub_cancel] at key
  linarith

/-! ### Gradient-step decrease, co-coercivity, and Polyak–Łojasiewicz bounds -/

namespace IsLSmoothOn

/-- **Single-step gradient decrease**: for an `L`-smooth function on `K`, stepping along
`-η • grad x` decreases `f` by at least `η * (1 - L * η / 2) * ‖grad x‖ ^ 2`. -/
theorem descent_step_le {K : Set E} {L η : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : IsLSmoothOn K L f grad) {x : E} (hx : x ∈ K) (hx' : x - η • grad x ∈ K) :
    f (x - η • grad x) ≤ f x - η * (1 - L * η / 2) * ‖grad x‖ ^ 2 := by
  have h := hf x hx (x - η • grad x) hx'
  have hsub : x - η • grad x - x = -(η • grad x) := by abel
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith

/-- **Canonical `1 / L` gradient-step decrease**: with step size `1 / L` (`0 < L`),
`f (x - (1 / L) • grad x) ≤ f x - 1 / (2 * L) * ‖grad x‖ ^ 2`. -/
theorem descent_step_inv_le {K : Set E} {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hL : 0 < L) (hf : IsLSmoothOn K L f grad) {x : E}
    (hx : x ∈ K) (hx' : x - (1 / L) • grad x ∈ K) :
    f (x - (1 / L) • grad x) ≤ f x - 1 / (2 * L) * ‖grad x‖ ^ 2 := by
  have h := hf.descent_step_le hx hx'
  have heq : (1 / L) * (1 - L * (1 / L) / 2) = 1 / (2 * L) := by
    field_simp
    ring
  rw [heq] at h
  exact h

/-- **Co-coercivity (value form)** ([Nesterov2004, Theorem 2.1.5, (2.1.7)]): if `f` is convex
(satisfies the first-order subgradient inequality) and `L`-smooth on `Set.univ` with `0 < L`, then
`f x + ⟪grad x, y - x⟫ + 1 / (2 * L) * ‖grad y - grad x‖ ^ 2 ≤ f y` for all `x, y : E`. -/
theorem cocoercive_value_le {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hL : 0 < L) (hf : IsLSmoothOn Set.univ L f grad)
    (hconv : ∀ a b : E, f a + ⟪grad a, b - a⟫ ≤ f b) (x y : E) :
    f x + ⟪grad x, y - x⟫ + 1 / (2 * L) * ‖grad y - grad x‖ ^ 2 ≤ f y := by
  let φ : E → ℝ := fun z => f z - ⟪grad x, z⟫
  let gφ : E → E := fun z => grad z - grad x
  have hφ_smooth : IsLSmoothOn Set.univ L φ gφ := hf.sub_inner (grad x)
  have hφ_min : ∀ z : E, φ x ≤ φ z := fun z => by
    have h := hconv x z
    dsimp only [φ]
    rw [inner_sub_right] at h
    linarith
  have hstep := hφ_smooth.descent_step_inv_le hL (mem_univ y) (mem_univ _)
  have hle := (hφ_min (y - (1 / L) • gφ y)).trans hstep
  dsimp only [φ, gφ] at hle
  rw [inner_sub_right]
  linarith

/-- **Co-coercivity (inner-product / Baillon–Haddad form)** ([Nesterov2004, Theorem 2.1.5,
(2.1.8)]): for a convex `L`-smooth function on `Set.univ` (`0 < L`),
`1 / L * ‖grad x - grad y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫`. -/
theorem cocoercive_inner_le {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hL : 0 < L) (hf : IsLSmoothOn Set.univ L f grad)
    (hconv : ∀ a b : E, f a + ⟪grad a, b - a⟫ ≤ f b) (x y : E) :
    1 / L * ‖grad x - grad y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫ := by
  have h1 := hf.cocoercive_value_le hL hconv x y
  have h2 := hf.cocoercive_value_le hL hconv y x
  rw [norm_sub_rev (grad y) (grad x)] at h1
  have hinner : ⟪grad x - grad y, x - y⟫ = -(⟪grad x, y - x⟫ + ⟪grad y, x - y⟫) := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hhalf : 1 / (2 * L) * ‖grad x - grad y‖ ^ 2 + 1 / (2 * L) * ‖grad x - grad y‖ ^ 2 =
      1 / L * ‖grad x - grad y‖ ^ 2 := by
    ring
  linarith

/-- **Lipschitz gradient converse** ([Nesterov2004, Theorem 2.1.5]): a convex `L`-smooth function on
`Set.univ` (`0 < L`) has `L`-Lipschitz gradient `‖grad x - grad y‖ ≤ L * ‖x - y‖`. -/
theorem norm_grad_sub_le {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hL : 0 < L) (hf : IsLSmoothOn Set.univ L f grad)
    (hconv : ∀ a b : E, f a + ⟪grad a, b - a⟫ ≤ f b) (x y : E) :
    ‖grad x - grad y‖ ≤ L * ‖x - y‖ := by
  have hco := hf.cocoercive_inner_le hL hconv x y
  have hcs := real_inner_le_norm (grad x - grad y) (x - y)
  have hsq : ‖grad x - grad y‖ ^ 2 ≤ (L * ‖x - y‖) * ‖grad x - grad y‖ := by
    have hmul := mul_le_mul_of_nonneg_left (hco.trans hcs) hL.le
    rw [← mul_assoc, mul_one_div_cancel hL.ne', one_mul] at hmul
    linarith
  rcases (norm_nonneg (grad x - grad y)).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · nlinarith

/-- **Gradient norm bound by optimality gap**: if `f` is `L`-smooth on `Set.univ` (`0 < L`) and
`f u ≤ f (x - (1 / L) • grad x)` (for instance, `u` minimizes `f`), then
`1 / (2 * L) * ‖grad x‖ ^ 2 ≤ f x - f u`. -/
theorem norm_grad_sq_le_two_mul_L_sub {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hL : 0 < L) (hf : IsLSmoothOn Set.univ L f grad) {x u : E}
    (hmin : f u ≤ f (x - (1 / L) • grad x)) :
    1 / (2 * L) * ‖grad x‖ ^ 2 ≤ f x - f u := by
  linarith [hf.descent_step_inv_le hL (mem_univ x) (mem_univ _)]

end IsLSmoothOn

/-- **Polyak–Łojasiewicz (PL) inequality for strongly convex functions** ([Nesterov2004, Theorem
2.1.10]): if `f` satisfies the `μ`-strong convexity first-order bound (`0 < μ`) at `x` against `y`,
then `f x - f y ≤ 1 / (2 * μ) * ‖grad x‖ ^ 2`. -/
theorem pl_ineq_of_strongConvex {μ : ℝ} {f : E → ℝ} {grad : E → E} {x y : E}
    (hμ : 0 < μ) (hsc : f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) :
    f x - f y ≤ 1 / (2 * μ) * ‖grad x‖ ^ 2 := by
  have hsq : 0 ≤ ‖(1 / μ) • grad x + (y - x)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hμ.le), mul_pow,
    real_inner_smul_left] at hsq
  have hquad : 0 ≤ (μ / 2) * ((1 / μ) ^ 2 * ‖grad x‖ ^ 2 + 2 * ((1 / μ) * ⟪grad x, y - x⟫) +
      ‖y - x‖ ^ 2) := mul_nonneg (by positivity) hsq
  have hid : (μ / 2) * ((1 / μ) ^ 2 * ‖grad x‖ ^ 2 + 2 * ((1 / μ) * ⟪grad x, y - x⟫) +
      ‖y - x‖ ^ 2) = 1 / (2 * μ) * ‖grad x‖ ^ 2 + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 := by
    field_simp
  linarith

/-- If a function is both `μ`-strongly convex and `L`-smooth between distinct points `x ≠ y`, then
`μ ≤ L`. -/
theorem mu_le_L_of_strongConvex_isLSmooth {K : Set E} {μ L : ℝ} {f : E → ℝ} {grad : E → E}
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y)
    (hsc : f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (hsm : IsLSmoothOn K L f grad) : μ ≤ L := by
  have hpos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))
  have hle := hsm x hx y hy
  nlinarith

/-! ### Unconstrained gradient descent baselines -/

/-- Unconstrained constant-step **gradient descent** iterates with gradient map `grad`, step size
`η`, and starting point `x₀`: `x (t + 1) = x t - η • grad (x t)`. -/
@[expose] def gdIterate (grad : E → E) (η : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => gdIterate grad η x₀ t - η • grad (gdIterate grad η x₀ t)

/-- Base case of `gdIterate`. -/
@[simp, scoped grind =]
theorem gdIterate_zero (grad : E → E) (η : ℝ) (x₀ : E) : gdIterate grad η x₀ 0 = x₀ := rfl

/-- Step recurrence of `gdIterate`. -/
@[simp, scoped grind =]
theorem gdIterate_succ (grad : E → E) (η : ℝ) (x₀ : E) (t : ℕ) :
    gdIterate grad η x₀ (t + 1) = gdIterate grad η x₀ t - η • grad (gdIterate grad η x₀ t) := rfl

/-- Every unconstrained gradient descent step satisfies `IsOMDStep` on `Set.univ` with the Euclidean
mirror map `gradψ = id`. -/
theorem isOMDStep_gdIterate (grad : E → E) (η : ℝ) (x₀ : E) (t : ℕ) :
    IsOMDStep Set.univ id η (grad (gdIterate grad η x₀ t))
      (gdIterate grad η x₀ t) (gdIterate grad η x₀ (t + 1)) := by
  refine ⟨mem_univ _, fun u _ => ?_⟩
  have hzero : η • grad (gdIterate grad η x₀ t) +
      (gdIterate grad η x₀ (t + 1) - gdIterate grad η x₀ t) = 0 := by
    rw [gdIterate_succ]
    abel
  simp only [id_eq, hzero, inner_zero_left, le_refl]

/-- Monotonic decrease of unconstrained gradient descent for step sizes `0 ≤ η` with `L * η ≤ 2`.
-/
theorem gdIterate_step_le {L η : ℝ} {f : E → ℝ} {grad : E → E}
    (hη : 0 ≤ η) (hηL : L * η ≤ 2) (hf : IsLSmoothOn Set.univ L f grad) (x₀ : E) (t : ℕ) :
    f (gdIterate grad η x₀ (t + 1)) ≤ f (gdIterate grad η x₀ t) := by
  have hstep := hf.descent_step_le (η := η) (mem_univ (gdIterate grad η x₀ t)) (mem_univ _)
  have hnn : 0 ≤ η * (1 - L * η / 2) * ‖grad (gdIterate grad η x₀ t)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hη (by linarith)) (sq_nonneg _)
  rw [gdIterate_succ]
  linarith

/-- **`O(1 / T)` convergence of smooth convex gradient descent**: for an `L`-smooth convex function
and constant step size `0 < η` with `η * L ≤ 1`,
`f (gdIterate grad η x₀ T) - f u ≤ ‖x₀ - u‖ ^ 2 / (2 * T * η)`.
Derived directly from `bregman_relative_smooth_convergence_le`. -/
theorem gdIterate_convergence_le {L η : ℝ} {f : E → ℝ} {grad : E → E}
    (hη : 0 < η) (hηL : η * L ≤ 1)
    (hf : IsLSmoothOn Set.univ L f grad)
    (hconv : ∀ x y : E, f x + ⟪grad x, y - x⟫ ≤ f y)
    (x₀ u : E) {T : ℕ} (hT : 0 < T) :
    f (gdIterate grad η x₀ T) - f u ≤ ‖x₀ - u‖ ^ 2 / (2 * (T : ℝ) * η) := by
  have hrel := isLSmoothOn_iff_isRelativelySmoothOn.mp hf
  have hbase := bregman_relative_smooth_convergence_le
    (K := Set.univ) (ψ := fun z : E => ‖z‖ ^ 2 / 2) (gradψ := id)
    (f := f) (gradf := grad) (L := L) (η := η) (x := gdIterate grad η x₀) (u := u) (T := T)
    hT (mem_univ u) hη hηL
    (fun t _ => hrel _ (mem_univ _) _ (mem_univ _))
    (fun t _ => hconv _ u)
    (fun _ _ => by
      rw [bregmanDiv_sq_norm_half]
      positivity)
    (fun _ _ => by
      rw [bregmanDiv_sq_norm_half]
      positivity)
    (by
      rw [bregmanDiv_sq_norm_half]
      positivity)
    (fun t _ => isOMDStep_gdIterate grad η x₀ t)
  rw [gdIterate_zero, bregmanDiv_sq_norm_half, norm_sub_rev u x₀] at hbase
  refine hbase.trans_eq ?_
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  field_simp

/-- **Canonical `O(L ‖x₀ - u‖² / (2 T))` convergence of gradient descent with step size `1 / L`**
([Nesterov2004, Corollary 2.1.2]): for `0 < L` and `0 < T`,
`f (gdIterate grad (1 / L) x₀ T) - f u ≤ L * ‖x₀ - u‖ ^ 2 / (2 * T)`. -/
theorem gdIterate_convergence_inv_le {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hL : 0 < L) (hf : IsLSmoothOn Set.univ L f grad)
    (hconv : ∀ x y : E, f x + ⟪grad x, y - x⟫ ≤ f y)
    (x₀ u : E) {T : ℕ} (hT : 0 < T) :
    f (gdIterate grad (1 / L) x₀ T) - f u ≤ L * ‖x₀ - u‖ ^ 2 / (2 * (T : ℝ)) := by
  have h := gdIterate_convergence_le (one_div_pos.mpr hL)
    (by rw [one_div_mul_cancel hL.ne']) hf hconv x₀ u hT
  refine h.trans_eq ?_
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  field_simp

/-- **Linear convergence of gradient descent for `μ`-strongly convex `L`-smooth objectives**:
with step size `0 < η ≤ 1 / L` (`0 < μ`, `μ * η ≤ 1`), each step contracts the suboptimality gap
by `1 - μ * η`, giving `f (gdIterate grad η x₀ T) - f u ≤ (1 - μ * η) ^ T * (f x₀ - f u)`. -/
theorem gdIterate_strongConvex_rate_of_step {μ L η : ℝ} {f : E → ℝ} {grad : E → E}
    (hμ : 0 < μ) (hη : 0 < η) (hηL : η * L ≤ 1) (hμη : μ * η ≤ 1)
    (hf : IsLSmoothOn Set.univ L f grad)
    (hsc : ∀ x y : E, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (x₀ u : E) (T : ℕ) :
    f (gdIterate grad η x₀ T) - f u ≤ (1 - μ * η) ^ T * (f x₀ - f u) := by
  induction T with
  | zero => simp
  | succ t ih =>
    set x := gdIterate grad η x₀ t
    have hstep := hf.descent_step_le (mem_univ x) (mem_univ (x - η • grad x))
    have hcoeff : η / 2 ≤ η * (1 - L * η / 2) := by nlinarith
    have hdec : f (x - η • grad x) ≤ f x - η / 2 * ‖grad x‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖grad x‖)
      linarith
    have hpl := pl_ineq_of_strongConvex hμ (hsc x u)
    have hpl' : μ * η * (f x - f u) ≤ η / 2 * ‖grad x‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hpl (mul_nonneg hμ.le hη.le)
      have heq : μ * η * (1 / (2 * μ) * ‖grad x‖ ^ 2) = η / 2 * ‖grad x‖ ^ 2 := by
        field_simp
      linarith
    have hcontr : f (gdIterate grad η x₀ (t + 1)) - f u ≤ (1 - μ * η) * (f x - f u) := by
      rw [gdIterate_succ]
      linarith
    have hstep_ih := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hμη)
    calc f (gdIterate grad η x₀ (t + 1)) - f u
        ≤ (1 - μ * η) * (f x - f u) := hcontr
      _ ≤ (1 - μ * η) * ((1 - μ * η) ^ t * (f x₀ - f u)) := hstep_ih
      _ = (1 - μ * η) ^ (t + 1) * (f x₀ - f u) := by
          rw [pow_succ']
          ring

/-- **Canonical `(1 - μ / L) ^ T` linear convergence of gradient descent** with step size `1 / L`
for `μ`-strongly convex `L`-smooth objectives (`0 < μ ≤ L`). -/
theorem gdIterate_strongConvex_linear_rate {μ L : ℝ} {f : E → ℝ} {grad : E → E}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf : IsLSmoothOn Set.univ L f grad)
    (hsc : ∀ x y : E, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (x₀ u : E) (T : ℕ) :
    f (gdIterate grad (1 / L) x₀ T) - f u ≤ (1 - μ / L) ^ T * (f x₀ - f u) := by
  have hL : 0 < L := hμ.trans_le hμL
  have h := gdIterate_strongConvex_rate_of_step hμ (one_div_pos.mpr hL)
    (by rw [one_div_mul_cancel hL.ne'])
    (by
      rw [mul_one_div]
      exact (div_le_one hL).mpr hμL) hf hsc x₀ u T
  simpa only [mul_one_div] using h

end Cslib.Algorithms.Optimization.FirstOrder
