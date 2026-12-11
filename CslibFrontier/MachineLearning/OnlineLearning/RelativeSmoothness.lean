/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Relative smoothness and O(1/T) mirror descent convergence

Proves the **no-Lipschitz Bregman mirror descent** convergence rate for convex objectives that are
`L`-smooth relative to a Bregman generator `(ψ, gradψ)` ([BirnbaumDevanurXiao2011];
[BauschkeBolteTeboulle2017]):

  `f y ≤ f x + ⟪gradf x, y - x⟫ + L * bregmanDiv ψ gradψ y x`.

When the mirror descent step `IsOMDStep K gradψ η (gradf x) x x'` uses step size `0 < η` with
`η * L ≤ 1` and nonnegative Bregman divergences, the three-point identity yields both:
* **Per-step objective monotonicity** (`bregman_relative_smooth_mono_step`):
  `f (x (t + 1)) ≤ f (x t)`.
* **Three-point optimality progress** (`bregman_relative_smooth_step_le`):
  `η * (f (x (t + 1)) - f u) ≤`
  `bregmanDiv ψ gradψ u (x t) - bregmanDiv ψ gradψ u (x (t + 1))`.
* **`O(1/T)` last-iterate convergence** (`bregman_relative_smooth_convergence_le`,
  `bregman_relative_smooth_convergence_le_of_isRelativelySmoothOn`):
  `f (x T) - f u ≤ bregmanDiv ψ gradψ u (x 0) / (T * η)`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.OCO.IsRelativelySmoothOn`: `L`-relative smoothness of `f`
  with respect to `(ψ, gradψ)` on `K`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.OCO.bregman_relative_smooth_step_le`: single-step Bregman
  descent progress inequality under relative smoothness and convexity.
* `Cslib.MachineLearning.OnlineLearning.OCO.bregman_relative_smooth_mono_step`,
  `Cslib.MachineLearning.OnlineLearning.OCO.bregman_relative_smooth_antitone`: descent monotonicity
  along iterates.
* `Cslib.MachineLearning.OnlineLearning.OCO.bregman_relative_smooth_convergence_le`,
  `bregman_relative_smooth_convergence_le_of_isRelativelySmoothOn`:
  `O(1/T)` last-iterate objective convergence rate.

## References

(locators unverified against primary PDFs)

* [BauschkeBolteTeboulle2017]
* [BirnbaumDevanurXiao2011]
-/

public section

open Finset
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.OnlineLearning.OCO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function `f : E → ℝ` with gradient map `gradf : E → E` is **`L`-smooth relative to
`(ψ, gradψ)` on `K`** ([BirnbaumDevanurXiao2011]; [BauschkeBolteTeboulle2017]) if
`f y ≤ f x + ⟪gradf x, y - x⟫ + L * bregmanDiv ψ gradψ y x` for all `x, y ∈ K`. -/
@[expose] def IsRelativelySmoothOn (K : Set E) (ψ : E → ℝ) (gradψ : E → E)
    (L : ℝ) (f : E → ℝ) (gradf : E → E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, f y ≤ f x + ⟪gradf x, y - x⟫ + L * bregmanDiv ψ gradψ y x

/-- **Single-step Bregman descent inequality under relative smoothness**: if `f` is `L`-relatively
smooth from `x` to `x'`, convex from `x` to `u`, `0 ≤ bregmanDiv ψ gradψ x' x`, `0 ≤ η`,
`η * L ≤ 1`, and `IsOMDStep K gradψ η (gradf x) x x'`, then
`η * (f x' - f u) ≤ bregmanDiv ψ gradψ u x - bregmanDiv ψ gradψ u x'`. -/
theorem bregman_relative_smooth_step_le {K : Set E} {ψ : E → ℝ} {gradψ : E → E}
    {f : E → ℝ} {gradf : E → E} {L η : ℝ} {x x' u : E}
    (hu : u ∈ K) (hη : 0 ≤ η) (hηL : η * L ≤ 1)
    (hsmooth : f x' ≤ f x + ⟪gradf x, x' - x⟫ + L * bregmanDiv ψ gradψ x' x)
    (hconv : f x + ⟪gradf x, u - x⟫ ≤ f u)
    (hB_nonneg : 0 ≤ bregmanDiv ψ gradψ x' x)
    (hstep : IsOMDStep K gradψ η (gradf x) x x') :
    η * (f x' - f u) ≤ bregmanDiv ψ gradψ u x - bregmanDiv ψ gradψ u x' := by
  have hopt := hstep.2 u hu
  rw [inner_add_left, real_inner_smul_left, inner_sub_left] at hopt
  have h3 := bregmanDiv_three_point ψ gradψ u x' x
  rw [inner_sub_left] at h3
  have hlin :
      η * ⟪gradf x, x' - x⟫ - η * ⟪gradf x, u - x⟫ = -(η * ⟪gradf x, u - x'⟫) := by
    rw [← mul_sub, ← mul_neg, ← inner_sub_right, ← inner_neg_right]
    congr 2
    abel
  have h1 := mul_le_mul_of_nonneg_left hsmooth hη
  have h2 := mul_le_mul_of_nonneg_left hconv hη
  simp only [mul_add] at h1 h2
  have hL : η * (L * bregmanDiv ψ gradψ x' x) ≤ bregmanDiv ψ gradψ x' x := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hB_nonneg hηL
  rw [mul_sub]
  linarith

/-- **Descent monotonicity under relative smoothness**: an OMD step with `0 < η`, `η * L ≤ 1`,
and nonnegative Bregman divergences never increases `f`. -/
theorem bregman_relative_smooth_mono_step {K : Set E} {ψ : E → ℝ} {gradψ : E → E}
    {f : E → ℝ} {gradf : E → E} {L η : ℝ} {x x' : E}
    (hx : x ∈ K) (hη : 0 < η) (hηL : η * L ≤ 1)
    (hsmooth : f x' ≤ f x + ⟪gradf x, x' - x⟫ + L * bregmanDiv ψ gradψ x' x)
    (hB1 : 0 ≤ bregmanDiv ψ gradψ x' x) (hB2 : 0 ≤ bregmanDiv ψ gradψ x x')
    (hstep : IsOMDStep K gradψ η (gradf x) x x') :
    f x' ≤ f x := by
  have hle := bregman_relative_smooth_step_le hx hη.le hηL hsmooth
    (by rw [sub_self, inner_zero_right, add_zero]) hB1 hstep
  rw [bregmanDiv_self] at hle
  have hmul : η * (f x' - f x) ≤ 0 := by linarith
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hmul hη)

/-- Along a sequence of relatively smooth OMD steps, `f (x t)` is antitone in `t ≤ T`. -/
theorem bregman_relative_smooth_antitone {K : Set E} {ψ : E → ℝ} {gradψ : E → E}
    {f : E → ℝ} {gradf : E → E} {L η : ℝ} {x : ℕ → E} {T : ℕ}
    (hx0 : x 0 ∈ K) (hη : 0 < η) (hηL : η * L ≤ 1)
    (hsmooth : ∀ t < T,
      f (x (t + 1)) ≤ f (x t) + ⟪gradf (x t), x (t + 1) - x t⟫ +
        L * bregmanDiv ψ gradψ (x (t + 1)) (x t))
    (hB1 : ∀ t < T, 0 ≤ bregmanDiv ψ gradψ (x (t + 1)) (x t))
    (hB2 : ∀ t < T, 0 ≤ bregmanDiv ψ gradψ (x t) (x (t + 1)))
    (hstep : ∀ t < T, IsOMDStep K gradψ η (gradf (x t)) (x t) (x (t + 1))) :
    ∀ ⦃s t : ℕ⦄, s ≤ t → t ≤ T → f (x t) ≤ f (x s) := by
  have hx_mem : ∀ t ≤ T, x t ∈ K := fun | 0, _ => hx0 | t + 1, ht => (hstep t (by omega)).1
  intro s t hst htT
  induction t with
  | zero =>
    have hs0 : s = 0 := Nat.le_zero.mp hst
    subst hs0
    exact le_rfl
  | succ m ih =>
    rcases Nat.le_succ_iff.mp hst with hsm | rfl
    · have hmT : m < T := Nat.lt_of_succ_le htT
      have hstep_m : f (x (m + 1)) ≤ f (x m) :=
        bregman_relative_smooth_mono_step (hx_mem m hmT.le) hη hηL
          (hsmooth m hmT) (hB1 m hmT) (hB2 m hmT) (hstep m hmT)
      exact hstep_m.trans (ih hsm hmT.le)
    · exact le_rfl

/-- **`O(1/T)` last-iterate convergence of Bregman mirror descent under relative smoothness**
([BirnbaumDevanurXiao2011]; [BauschkeBolteTeboulle2017]):
for any `0 < T`, step size `0 < η` with `η * L ≤ 1`, and comparator `u ∈ K`,
`f (x T) - f u ≤ bregmanDiv ψ gradψ u (x 0) / (T * η)`. -/
theorem bregman_relative_smooth_convergence_le {K : Set E} {ψ : E → ℝ} {gradψ : E → E}
    {f : E → ℝ} {gradf : E → E} {L η : ℝ} {x : ℕ → E} {u : E} {T : ℕ}
    (hT : 0 < T) (hu : u ∈ K) (hη : 0 < η) (hηL : η * L ≤ 1)
    (hsmooth : ∀ t < T,
      f (x (t + 1)) ≤ f (x t) + ⟪gradf (x t), x (t + 1) - x t⟫ +
        L * bregmanDiv ψ gradψ (x (t + 1)) (x t))
    (hconv : ∀ t < T, f (x t) + ⟪gradf (x t), u - x t⟫ ≤ f u)
    (hB1 : ∀ t < T, 0 ≤ bregmanDiv ψ gradψ (x (t + 1)) (x t))
    (hB2 : ∀ t < T, 0 ≤ bregmanDiv ψ gradψ (x t) (x (t + 1)))
    (hBT : 0 ≤ bregmanDiv ψ gradψ u (x T))
    (hstep : ∀ t < T, IsOMDStep K gradψ η (gradf (x t)) (x t) (x (t + 1))) :
    f (x T) - f u ≤ bregmanDiv ψ gradψ u (x 0) / ((T : ℝ) * η) := by
  have hantitone := bregman_relative_smooth_antitone (x := fun k => x (k + 1)) (T := T - 1)
    (hstep 0 hT).1 hη hηL
    (fun k hk => hsmooth (k + 1) (by omega))
    (fun k hk => hB1 (k + 1) (by omega))
    (fun k hk => hB2 (k + 1) (by omega))
    (fun k hk => hstep (k + 1) (by omega))
  have hper : ∀ t ∈ range T,
      η * (f (x T) - f u) ≤
        bregmanDiv ψ gradψ u (x t) - bregmanDiv ψ gradψ u (x (t + 1)) := by
    intro t ht
    have hlt := mem_range.mp ht
    have hmono : f (x T) ≤ f (x (t + 1)) := by
      have hle := hantitone (by omega : t ≤ T - 1) le_rfl
      rwa [Nat.sub_add_cancel hT] at hle
    have hstep_t := bregman_relative_smooth_step_le hu hη.le hηL (hsmooth t hlt)
      (hconv t hlt) (hB1 t hlt) (hstep t hlt)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hmono (f u)) hη.le).trans hstep_t
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub' (fun t => bregmanDiv ψ gradψ u (x t)) T] at hsum
  have hden : 0 < (T : ℝ) * η := mul_pos (Nat.cast_pos.mpr hT) hη
  rw [le_div_iff₀ hden, mul_comm (f (x T) - f u), mul_assoc]
  linarith

/-- Global `IsRelativelySmoothOn` specialization of `bregman_relative_smooth_convergence_le`
with step size `η = 1 / L` (`0 < L`), giving
`f (x T) - f u ≤ L * bregmanDiv ψ gradψ u (x 0) / T`. -/
theorem bregman_relative_smooth_convergence_le_of_isRelativelySmoothOn
    {K : Set E} {ψ : E → ℝ} {gradψ : E → E} {f : E → ℝ} {gradf : E → E} {L : ℝ}
    (hL : 0 < L)
    (hsmooth : IsRelativelySmoothOn K ψ gradψ L f gradf)
    (hconv : ∀ x ∈ K, ∀ y ∈ K, f x + ⟪gradf x, y - x⟫ ≤ f y)
    (hB_nn : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ bregmanDiv ψ gradψ x y)
    {x : ℕ → E} {u : E} {T : ℕ}
    (hT : 0 < T) (hx0 : x 0 ∈ K) (hu : u ∈ K)
    (hstep : ∀ t < T, IsOMDStep K gradψ (1 / L) (gradf (x t)) (x t) (x (t + 1))) :
    f (x T) - f u ≤ L * bregmanDiv ψ gradψ u (x 0) / (T : ℝ) := by
  have hx_mem : ∀ t ≤ T, x t ∈ K := fun | 0, _ => hx0 | t + 1, ht => (hstep t (by omega)).1
  have hη : 0 < 1 / L := one_div_pos.mpr hL
  have hηL : (1 / L) * L ≤ 1 := by rw [one_div_mul_cancel hL.ne']
  have hbase := bregman_relative_smooth_convergence_le hT hu hη hηL
    (fun t hlt => hsmooth (x t) (hx_mem t hlt.le) (x (t + 1)) (hstep t hlt).1)
    (fun t hlt => hconv (x t) (hx_mem t hlt.le) u hu)
    (fun t hlt => hB_nn (x (t + 1)) (hstep t hlt).1 (x t) (hx_mem t hlt.le))
    (fun t hlt => hB_nn (x t) (hx_mem t hlt.le) (x (t + 1)) (hstep t hlt).1)
    (hB_nn u hu (x T) (hx_mem T le_rfl))
    hstep
  refine hbase.trans_eq ?_
  field_simp [hL.ne']

end Cslib.MachineLearning.OnlineLearning.OCO
