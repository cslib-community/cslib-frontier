/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Raywise sublinear approximation and recession limits

Shared definitions and lemmas for recession homogenization of real-valued tropical circuits:
the nonnegative orthant `nonnegCone`, the raywise sublinear additive approximation predicate
`ApproxRaywise`, its standard sufficient conditions (bounded error, exact agreement, and
`o(‖x‖₁)` error on a positive cone), and uniqueness of the recession limit against a positively
`1`-homogeneous target (`ApproxRaywise.eq_of_tendsto`).

## Main definitions

* `Cslib.Circuits.Tropical.nonnegCone`: the standard nonnegative orthant `ℝ_{≥ 0}^N`.
* `Cslib.Circuits.Tropical.ApproxRaywise`: raywise sublinear additive error
  `lim_{M → +∞} |f (M • x) - target (M • x)| / M = 0` on a domain `D`.

## Main results

* `Cslib.Circuits.Tropical.ApproxRaywise.of_boundedError`
* `Cslib.Circuits.Tropical.ApproxRaywise.of_exact`
* `Cslib.Circuits.Tropical.ApproxRaywise.of_sublinearL1`
* `Cslib.Circuits.Tropical.ApproxRaywise.eq_of_tendsto`
-/

public section

namespace Cslib.Circuits.Tropical

open Filter Topology

/-- Standard nonnegative orthant `ℝ_{≥ 0}^N`. -/
@[expose] def nonnegCone (N : ℕ) : Set (Fin N → ℝ) :=
  { x | ∀ i : Fin N, 0 ≤ x i }

/-- The nonnegative orthant is closed under scaling by nonnegative reals. -/
theorem smul_mem_nonnegCone {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ nonnegCone N)
    {M : ℝ} (hM : 0 ≤ M) : M • x ∈ nonnegCone N :=
  fun i => mul_nonneg hM (hx i)

/-- Raywise sublinear additive error on a domain `D ⊆ (ι → ℝ)`: for every `x ∈ D`,
`lim_{M → +∞} |f (M • x) - target (M • x)| / M = 0`. -/
@[expose] def ApproxRaywise {ι : Type*} (D : Set (ι → ℝ)) (f target : (ι → ℝ) → ℝ) : Prop :=
  ∀ x ∈ D, Tendsto (fun M : ℝ => |f (M • x) - target (M • x)| / M) atTop (𝓝 0)

/-- Bounded additive error `|f x - target x| ≤ B` on a domain closed under positive scaling implies
`ApproxRaywise`. -/
theorem ApproxRaywise.of_boundedError {ι : Type*} {D : Set (ι → ℝ)} {f target : (ι → ℝ) → ℝ}
    {B : ℝ} (hcone : ∀ x ∈ D, ∀ M : ℝ, 0 < M → M • x ∈ D)
    (hb : ∀ x ∈ D, |f x - target x| ≤ B) :
    ApproxRaywise D f target := by
  intro x hx
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := B)).div_atTop tendsto_id)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact div_nonneg (abs_nonneg _) hM.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact div_le_div_of_nonneg_right (hb (M • x) (hcone x hx M hM)) hM.le

/-- Exact agreement on a domain closed under positive scaling implies `ApproxRaywise`. -/
theorem ApproxRaywise.of_exact {ι : Type*} {D : Set (ι → ℝ)} {f target : (ι → ℝ) → ℝ}
    (hcone : ∀ x ∈ D, ∀ M : ℝ, 0 < M → M • x ∈ D)
    (hex : ∀ x ∈ D, f x = target x) :
    ApproxRaywise D f target :=
  of_boundedError (B := 0) hcone fun x hx => by simp [hex x hx]

/-- Sublinear `o(‖x‖₁)` additive error on a domain closed under positive scaling implies
`ApproxRaywise`. -/
theorem ApproxRaywise.of_sublinearL1 {ι : Type*} [Fintype ι] {D : Set (ι → ℝ)}
    {f target : (ι → ℝ) → ℝ} (hcone : ∀ x ∈ D, ∀ M : ℝ, 0 < M → M • x ∈ D)
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ D,
      R ≤ ∑ i : ι, |x i| → |f x - target x| ≤ ε * ∑ i : ι, |x i|) :
    ApproxRaywise D f target := by
  intro x hx
  set L : ℝ := ∑ i : ι, |x i| with hL_def
  by_cases hL0 : L = 0
  · have hx0 : x = 0 := funext fun i => abs_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg (x j)).mp hL0 i (Finset.mem_univ i)
    subst hx0
    simpa only [smul_zero, id_eq] using
      (tendsto_const_nhds (x := |f 0 - target 0|)).div_atTop tendsto_id
  · have hLpos : 0 < L :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => abs_nonneg (x i)) (Ne.symm hL0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := hsub (ε / (2 * L)) (div_pos hε (mul_pos two_pos hLpos))
    refine ⟨max 1 (R / L), fun M hM => ?_⟩
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hM)
    have hML : R ≤ M * L := (div_le_iff₀ hLpos).mp ((le_max_right _ _).trans hM)
    have hsum : ∑ i : ι, |(M • x) i| = M * L := by
      rw [hL_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hMpos]
    have herr := hR (M • x) (hcone x hx M hMpos) (hsum ▸ hML)
    rw [hsum] at herr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hMpos.le)]
    calc |f (M • x) - target (M • x)| / M
        ≤ ε / (2 * L) * (M * L) / M := div_le_div_of_nonneg_right herr hMpos.le
      _ = ε / 2 := by
        rw [mul_comm M L, ← mul_assoc, mul_div_cancel_right₀ _ hMpos.ne',
          ← div_div, div_mul_cancel₀ _ hLpos.ne']
      _ < ε := half_lt_self hε

/-- If `f` approximates a positively `1`-homogeneous `target` with raywise sublinear error on `D`
and `f (M • x) / M → g x` as `M → +∞` for every `x ∈ D`, then `g` equals `target` on `D`. -/
theorem ApproxRaywise.eq_of_tendsto {ι : Type*} {D : Set (ι → ℝ)}
    {f g target : (ι → ℝ) → ℝ} (happrox : ApproxRaywise D f target)
    (hhom : ∀ x ∈ D, ∀ M : ℝ, 0 < M → target (M • x) = M * target x)
    (htend : ∀ x ∈ D, Tendsto (fun M : ℝ => f (M • x) / M) atTop (𝓝 (g x))) :
    ∀ x ∈ D, g x = target x := by
  intro x hx
  refine tendsto_nhds_unique (htend x hx) (tendsto_iff_dist_tendsto_zero.mpr ?_)
  refine (happrox x hx).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  rw [Real.dist_eq, hhom x hx M hM, ← abs_of_pos hM, ← abs_div, abs_of_pos hM, sub_div,
    mul_div_cancel_left₀ _ hM.ne']

end Cslib.Circuits.Tropical
