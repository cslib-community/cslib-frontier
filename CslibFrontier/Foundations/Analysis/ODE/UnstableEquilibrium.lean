/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/UnstableEquilibrium.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Foundations.Analysis.ODE.ForwardExistence
import CslibFrontier.Foundations.Analysis.ODE.LinearFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.Transform
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Almost no solution comes to rest at an unstable equilibrium

Let `v` be a Lipschitz field on `ℝᵐ` that is linear near the point `e`, `v x = A (x - e)`, and let
some solution `exp (t A) y` of the linear equation be unbounded on `[0, ∞)`. Then the starts from
which a solution of `ẋ = v x` converges to `e` form a set of Lebesgue measure zero
(`volume_setOf_tendsto_eq_zero`); even the starts from which it stays near `e` from some time on do
(`volume_setOf_eventually_mem_closedBall_eq_zero`). In particular the other starts are dense
(`dense_not_tendsto_of_eq_mulVec`).

This is stronger than instability, which only says that solutions from starts near `e` leave a fixed
neighbourhood: they could all return to `e` later.

## What is not claimed

* Nothing is said about where the other solutions go. They may converge to another equilibrium,
  oscillate, or be unbounded.
* The exceptional set need not be empty, and it may be dense: a null set is not nowhere dense in
  general.

## Proof

The solutions exist for all times (`exists_isIntegralCurve_of_lipschitzWith`) and form a flow that
is Lipschitz in the start at each time, also backwards. A solution that stays in the region where
`v` is linear from time `n` on differs from `e` at time `n` by a vector `z` for which `exp (t A) z`
is bounded. These vectors form a proper subspace, a null set. So the exceptional set lies in the
union over `n : ℕ` of the images of a null set under Lipschitz maps, the flow backwards by `n`.
-/

public section

open Set Metric Filter Topology Matrix NormedSpace MeasureTheory
open scoped NNReal

namespace Cslib.ForMathlib

variable {ι : Type*} [Fintype ι] {v : (ι → ℝ) → ι → ℝ} {K : ℝ≥0}

/-- A Lipschitz field has a solution on `[0, ∞)` from every start. -/
private theorem exists_forward (hv : LipschitzWith K v) (x₀ : ι → ℝ) :
    ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ ∀ t ≥ 0, HasDerivWithinAt x (v (x t)) (Ici 0) t := by
  refine exists_hasDerivWithinAt_Ici_of_bounded (F := fun _ => v) (fun _ => continuousOn_const)
    (fun _ => ⟨K, fun _ _ => hv.lipschitzOnWith⟩) fun T =>
      ⟨gronwallBound ‖x₀‖ K ‖v 0‖ T, fun s hs x hx₀ hx => ?_⟩
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := x) (δ := ‖x₀‖) (K := K) (ε := ‖v 0‖)
    (fun t ht => (hx t ht).continuousWithinAt)
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (by rw [hx₀]) (fun t _ => ?_) s (right_mem_Icc.2 hs.1)
  · rw [sub_zero] at h
    exact h.trans (gronwallBound_mono (norm_nonneg _) (norm_nonneg _) K.coe_nonneg hs.2)
  · have h₁ := hv.dist_le_mul (x t) 0
    rw [dist_zero_right, dist_eq_norm] at h₁
    linarith [norm_le_norm_sub_add (v (x t)) (v 0)]

/-- **Global existence.** A Lipschitz field on `ℝᵐ` has a solution on `ℝ` through every point. -/
theorem exists_isIntegralCurve_of_lipschitzWith (hv : LipschitzWith K v) (x₀ : ι → ℝ) :
    ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ IsIntegralCurve x fun _ => v := by
  obtain ⟨a, ha₀, ha⟩ := exists_forward hv x₀
  obtain ⟨b, hb₀, hb⟩ := exists_forward (v := fun x => -v x) (K := K) hv.neg x₀
  have hb' (t : ℝ) (ht : t ≤ 0) : HasDerivWithinAt (fun s => b (-s)) (v (b (-t))) (Iic 0) t := by
    have := (hb (-t) (by linarith)).scomp t (hasDerivAt_neg t).hasDerivWithinAt
      (s := Iic 0) fun s hs => neg_nonneg.2 hs
    simpa [Function.comp_def] using this
  refine ⟨fun t => if 0 ≤ t then a t else b (-t), by simpa using ha₀, fun t => ?_⟩
  have hR : EqOn (fun t => if 0 ≤ t then a t else b (-t)) a (Ici 0) := fun s hs => ite_eq_left hs
  have hL : EqOn (fun t => if 0 ≤ t then a t else b (-t)) (fun s => b (-s)) (Iic 0) := by
    intro s hs
    rcases (mem_Iic.1 hs).eq_or_lt with rfl | hs
    · simp [ha₀, hb₀]
    · exact ite_eq_right (not_le.2 hs)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (((hb' t ht.le).congr hL (hL ht.le)).hasDerivAt (Iic_mem_nhds ht)).congr_deriv
      (congrArg v (hL ht.le).symm)
  · have h₁ := ((ha 0 le_rfl).congr hR (hR self_mem_Ici)).congr_deriv
      (congrArg v (hR self_mem_Ici).symm)
    have h₂ := ((hb' 0 le_rfl).congr hL (hL self_mem_Iic)).congr_deriv
      (congrArg v (hL self_mem_Iic).symm)
    exact hasDerivWithinAt_univ.1 (Iic_union_Ici (a := (0 : ℝ)) ▸ h₂.union h₁)
  · exact (((ha t ht.le).congr hR (hR ht.le)).hasDerivAt (Ici_mem_nhds ht)).congr_deriv
      (congrArg v (hR ht.le).symm)

/-- Two forward solutions separate at most exponentially. -/
private theorem dist_le_of_nonneg (hv : LipschitzWith K v) {x y : ℝ → ι → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => v) (Ici 0)) (hy : IsIntegralCurveOn y (fun _ => v) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : dist (x t) (y t) ≤ dist (x 0) (y 0) * Real.exp (K * t) := by
  have := dist_le_of_trajectories_ODE (v := fun _ => v) (a := 0) (b := t) (fun _ => hv)
    (fun s hs => (hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hx s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s hs => (hy s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hy s hs.1).mono (Ici_subset_Ici.2 hs.1)) le_rfl t (right_mem_Icc.2 ht)
  rwa [sub_zero] at this

/-- Two solutions separate at most exponentially, in both directions of time. -/
private theorem dist_le (hv : LipschitzWith K v) {x y : ℝ → ι → ℝ}
    (hx : IsIntegralCurve x fun _ => v) (hy : IsIntegralCurve y fun _ => v) (t : ℝ) :
    dist (x t) (y t) ≤ dist (x 0) (y 0) * Real.exp (K * |t|) := by
  have hrev {x : ℝ → ι → ℝ} (hx : IsIntegralCurve x fun _ => v) :
      IsIntegralCurve (fun s => x (-s)) fun _ x => -v x := fun s => by
    simpa [Function.comp_def] using (hx (-s)).scomp s (hasDerivAt_neg s)
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using
      dist_le_of_nonneg hv (hx.isIntegralCurveOn _) (hy.isIntegralCurveOn _) ht
  · simpa [abs_of_nonpos ht] using dist_le_of_nonneg hv.neg ((hrev hx).isIntegralCurveOn _)
      ((hrev hy).isIntegralCurveOn _) (neg_nonneg.2 ht)

/-- The solutions as a flow `X`: Lipschitz in the start at each time, with the group law, and the
only solutions forwards. -/
private theorem exists_flow (hv : LipschitzWith K v) :
    ∃ X : (ι → ℝ) → ℝ → ι → ℝ, (∀ a, X a 0 = a) ∧ (∀ a, IsIntegralCurve (X a) fun _ => v) ∧
      (∀ t, LipschitzWith (Real.exp (K * |t|)).toNNReal fun a => X a t) ∧
      (∀ a s t, X (X a s) t = X a (s + t)) ∧
      ∀ x, IsIntegralCurveOn x (fun _ => v) (Ici 0) → ∀ t ≥ 0, X (x 0) t = x t := by
  choose X hX₀ hX using exists_isIntegralCurve_of_lipschitzWith hv
  refine ⟨X, hX₀, hX, fun t => LipschitzWith.of_dist_le_mul fun a b => ?_, fun a s t => ?_,
    fun x hx t ht => dist_le_zero.1 ?_⟩
  · have := dist_le hv (hX a) (hX b) t
    rwa [hX₀, hX₀, mul_comm, ← Real.coe_toNNReal _ (Real.exp_pos _).le] at this
  · have h : IsIntegralCurve (fun t => X a (s + t)) fun _ => v := fun t => by
      simpa [Function.comp_def, add_comm] using (hX a).comp_add s t
    simpa [hX₀] using dist_le hv (hX (X a s)) h t
  · simpa [hX₀] using dist_le_of_nonneg hv ((hX (x 0)).isIntegralCurveOn _) hx ht

/-- A Lipschitz map of `ℝᵐ` to itself maps null sets to null sets. -/
private theorem volume_image_eq_zero {f : (ι → ℝ) → ι → ℝ} (hf : LipschitzWith K f)
    {s : Set (ι → ℝ)} (hs : volume s = 0) : volume (f '' s) = 0 := by
  have h := hf.hausdorffMeasure_image_le (Nat.cast_nonneg (Fintype.card ι)) s
  rw [hausdorffMeasure_pi_real, hs, mul_zero] at h
  exact nonpos_iff_eq_zero.1 h

variable [DecidableEq ι] {e : ι → ℝ} {A : Matrix ι ι ℝ} {r : ℝ}

variable (A) in
/-- The starts of the solutions of `ẋ = A x` that are bounded on `[0, ∞)`. -/
private def boundedStarts : Submodule ℝ (ι → ℝ) where
  carrier := {y | ∃ C, ∀ t : ℝ, 0 ≤ t → ‖exp (t • A) *ᵥ y‖ ≤ C}
  add_mem' := by
    rintro y z ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun t ht => ?_⟩
    rw [mulVec_add]
    exact norm_add_le_of_le (hC t ht) (hD t ht)
  zero_mem' := ⟨0, fun t _ => by simp⟩
  smul_mem' := by
    rintro c y ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun t ht => ?_⟩
    rw [mulVec_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg c)

/-- A solution that stays where the field is linear starts in `e + boundedStarts A`. -/
private theorem sub_mem_boundedStarts (hA : ∀ x ∈ closedBall e r, v x = A *ᵥ (x - e))
    {x : ℝ → ι → ℝ} (hx : IsIntegralCurve x fun _ => v) (hxr : ∀ t ≥ 0, x t ∈ closedBall e r) :
    x 0 - e ∈ boundedStarts A := by
  refine ⟨r, fun t ht => ?_⟩
  have h := Matrix.eq_exp_smul_mulVec_of_hasDerivWithinAt (A := A) (x := fun t => x t - e)
    (fun s hs => ((hx s).sub_const e).hasDerivWithinAt.congr_deriv (hA _ (hxr s hs))) ht
  rw [← h]
  exact mem_closedBall_iff_norm.1 (hxr t ht)

/-- **Almost no solution stays near an unstable equilibrium.** Let the Lipschitz field `v` be
`x ↦ A (x - e)` on a ball around `e`, and let `exp (t A) y` be unbounded on `[0, ∞)` for some `y`.
Then the starts from which a solution of `ẋ = v x` is in that ball from some time on form a null
set. -/
theorem volume_setOf_eventually_mem_closedBall_eq_zero (hv : LipschitzWith K v)
    (hA : ∀ x ∈ closedBall e r, v x = A *ᵥ (x - e)) {y : ι → ℝ}
    (hy : ∀ C, ∃ t : ℝ, 0 ≤ t ∧ C < ‖exp (t • A) *ᵥ y‖) :
    volume {a | ∃ x : ℝ → ι → ℝ, x 0 = a ∧ IsIntegralCurveOn x (fun _ => v) (Ici 0) ∧
      ∀ᶠ t in atTop, x t ∈ closedBall e r} = 0 := by
  obtain ⟨X, hX₀, hX, hXL, hXg, hXu⟩ := exists_flow hv
  have hB : volume (boundedStarts A : Set (ι → ℝ)) = 0 := by
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    obtain ⟨C, hC⟩ : y ∈ boundedStarts A := htop ▸ Submodule.mem_top
    obtain ⟨t, ht, hlt⟩ := hy C
    exact (hC t ht).not_gt hlt
  refine measure_mono_null ?_ (measure_iUnion_null fun n : ℕ => volume_image_eq_zero
    ((hXL (-n)).comp ((LipschitzWith.id (X := ι → ℝ)).add (LipschitzWith.const e))) hB)
  rintro _ ⟨x, rfl, hx, hlim⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlim
  have hT' : T ≤ ⌈T⌉₊ := Nat.le_ceil T
  refine mem_iUnion.2 ⟨⌈T⌉₊, X (x 0) ⌈T⌉₊ - e, ?_, by simp [hXg, hX₀]⟩
  have := sub_mem_boundedStarts hA (hX (X (x 0) ⌈T⌉₊)) fun t ht => by
    rw [hXg, hXu x hx _ (by positivity)]
    exact hT _ (by linarith)
  rwa [hX₀] at this

/-- **Almost no solution converges to an unstable equilibrium**: under the assumptions of
`volume_setOf_eventually_mem_closedBall_eq_zero`, the starts from which a solution of `ẋ = v x`
converges to `e` form a null set. -/
theorem volume_setOf_tendsto_eq_zero (hv : LipschitzWith K v) (hr : 0 < r)
    (hA : ∀ x ∈ closedBall e r, v x = A *ᵥ (x - e)) {y : ι → ℝ}
    (hy : ∀ C, ∃ t : ℝ, 0 ≤ t ∧ C < ‖exp (t • A) *ᵥ y‖) :
    volume {a | ∃ x : ℝ → ι → ℝ, x 0 = a ∧ IsIntegralCurveOn x (fun _ => v) (Ici 0) ∧
      Tendsto x atTop (𝓝 e)} = 0 :=
  measure_mono_null (ofPred_subset_ofPred.2 fun _ ⟨x, hx₀, hx, hlim⟩ =>
    ⟨x, hx₀, hx, hlim.eventually (closedBall_mem_nhds e hr)⟩)
    (volume_setOf_eventually_mem_closedBall_eq_zero hv hA hy)

/-- **The starts of solutions that do not converge to an unstable equilibrium are dense**: under the
assumptions of `volume_setOf_tendsto_eq_zero`, arbitrarily near to every point there is the start of
a solution of `ẋ = v x`, on all of `ℝ`, that does not converge to `e`. -/
theorem dense_not_tendsto_of_eq_mulVec (hv : LipschitzWith K v) (hr : 0 < r)
    (hA : ∀ x ∈ closedBall e r, v x = A *ᵥ (x - e)) {y : ι → ℝ}
    (hy : ∀ C, ∃ t : ℝ, 0 ≤ t ∧ C < ‖exp (t • A) *ᵥ y‖) :
    Dense {a | ∃ x : ℝ → ι → ℝ, x 0 = a ∧ IsIntegralCurve x (fun _ => v) ∧
      ¬Tendsto x atTop (𝓝 e)} := by
  refine Measure.dense_of_ae (μ := volume)
    (measure_mono_null (fun a ha => ?_) (volume_setOf_tendsto_eq_zero hv hr hA hy))
  obtain ⟨x, hx₀, hx⟩ := exists_isIntegralCurve_of_lipschitzWith hv a
  exact ⟨x, hx₀, hx.isIntegralCurveOn _, by_contra fun h => ha ⟨x, hx₀, hx, h⟩⟩

end Cslib.ForMathlib
