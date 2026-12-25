/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Topology/MetricSpace/Brouwer.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Homotopy.Contractible
import CslibFrontier.Foundations.Analysis.Brouwer.NoRetraction
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Piecewise

/-!
# Topological consequences of the no-retraction theorem

Using the no-retraction theorems from `CslibFrontier.Foundations.Analysis.Brouwer.NoRetraction`,
we establish standard topological consequences:

* `Cslib.Brouwer.not_contractibleSpace_frontier`: the frontier of a compact convex set with
  nonempty interior in a real normed space is not contractible (reduced to
  `not_exists_retraction_frontier` via the cone quotient map `[0, 1] × frontier K → K`).
* `Cslib.Brouwer.not_contractibleSpace_sphere`: a sphere of positive radius in a
  finite-dimensional real normed space is not contractible.
* `Cslib.Brouwer.subset_image_of_eqOn_frontier`: any continuous map defined on a compact set `K`
  in a real normed space that fixes `frontier K` pointwise covers `K` (including non-convex `K`, by
  extending via `id` outside `K` and projecting radially onto a large enclosing sphere).
-/

public section

open Set Function Metric Topology

namespace Cslib.Brouwer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem coneQuotient_surjective {K : Set E} (hcomp : IsCompact K) (hconv : Convex ℝ K)
    {c : E} (hc : c ∈ interior K) (h0 : (c + ·) ⁻¹' K ∈ 𝓝 0)
    (hSb : Bornology.IsVonNBounded ℝ ((c + ·) ⁻¹' K)) (p₀ : ↥(frontier K)) :
    Function.Surjective (fun p : unitInterval × ↥(frontier K) =>
      (⟨(p.1 : ℝ) • c + (1 - (p.1 : ℝ)) • p.2.val,
        hconv (interior_subset hc) (hcomp.isClosed.frontier_subset p.2.property)
          p.1.property.1 (sub_nonneg.2 p.1.property.2) (add_sub_cancel _ _)⟩ : ↥K)) := by
  rintro ⟨x, hx⟩
  by_cases hxc : x = c
  · exact ⟨(1, p₀), Subtype.ext (by simp [hxc])⟩
  · set μ : ℝ := gauge ((c + ·) ⁻¹' K) (x - c)
    have hμpos : 0 < μ := (gauge_pos (absorbent_nhds_zero h0) hSb).2 (sub_ne_zero.2 hxc)
    have hμle : μ ≤ 1 := gauge_le_one_of_mem (by simpa)
    have hyfr : c + μ⁻¹ • (x - c) ∈ frontier K := by
      have hg : gauge ((c + ·) ⁻¹' K) ((c + μ⁻¹ • (x - c)) - c) = 1 := by
        rw [add_sub_cancel_left, gauge_smul_of_nonneg (inv_nonneg.2 hμpos.le), smul_eq_mul,
          inv_mul_cancel₀ hμpos.ne']
      rw [gauge_eq_one_iff_mem_frontier (hconv.translate_preimage_right c) h0,
        ← Homeomorph.coe_addLeft, ← Homeomorph.preimage_frontier] at hg
      simpa using hg
    refine ⟨(⟨1 - μ, sub_nonneg.2 hμle, sub_le_self _ hμpos.le⟩,
      ⟨c + μ⁻¹ • (x - c), hyfr⟩), Subtype.ext ?_⟩
    simp only [sub_sub_cancel, smul_add, smul_smul, mul_inv_cancel₀ hμpos.ne', one_smul, sub_smul]
    abel

private theorem coneQuotient_fibers {K : Set E} (hconv : Convex ℝ K) {c : E}
    (h0 : (c + ·) ⁻¹' K ∈ 𝓝 0)
    {p₀ : ↥(frontier K)} (H : (ContinuousMap.id ↥(frontier K)).Homotopy (.const _ p₀))
    {p₁ p₂ : unitInterval × ↥(frontier K)}
    (heq : (p₁.1 : ℝ) • c + (1 - (p₁.1 : ℝ)) • p₁.2.val =
      (p₂.1 : ℝ) • c + (1 - (p₂.1 : ℝ)) • p₂.2.val) :
    H p₁ = H p₂ := by
  have hsub : (1 - (p₁.1 : ℝ)) • (p₁.2.val - c) = (1 - (p₂.1 : ℝ)) • (p₂.2.val - c) := by
    have h := congrArg (· - c) heq
    calc (1 - (p₁.1 : ℝ)) • (p₁.2.val - c)
        = ((p₁.1 : ℝ) • c + (1 - (p₁.1 : ℝ)) • p₁.2.val) - c := by module
      _ = ((p₂.1 : ℝ) • c + (1 - (p₂.1 : ℝ)) • p₂.2.val) - c := h
      _ = (1 - (p₂.1 : ℝ)) • (p₂.2.val - c) := by module
  have hgauge (y : ↥(frontier K)) : gauge ((c + ·) ⁻¹' K) (y.val - c) = 1 := by
    rw [gauge_eq_one_iff_mem_frontier (hconv.translate_preimage_right c) h0,
      ← Homeomorph.coe_addLeft, ← Homeomorph.preimage_frontier]
    simp [y.property]
  have ht : p₁.1 = p₂.1 := by
    have hg := congrArg (gauge ((c + ·) ⁻¹' K)) hsub
    rw [gauge_smul_of_nonneg (sub_nonneg.2 p₁.1.property.2),
      gauge_smul_of_nonneg (sub_nonneg.2 p₂.1.property.2),
      hgauge p₁.2, hgauge p₂.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hg
    exact Subtype.ext (by linarith)
  by_cases h1 : p₁.1 = 1
  · have h2 : p₂.1 = 1 := ht.symm.trans h1
    calc H p₁ = H (1, p₁.2) := by rw [← h1]
      _ = p₀ := H.apply_one p₁.2
      _ = H (1, p₂.2) := (H.apply_one p₂.2).symm
      _ = H p₂ := by rw [← h2]
  · have hne : 1 - (p₁.1 : ℝ) ≠ 0 := sub_ne_zero.2 fun h => h1 (Subtype.ext h.symm)
    rw [← ht] at hsub
    have hy : p₁.2 = p₂.2 := Subtype.ext (sub_left_inj.1 ((smul_right_inj hne).1 hsub))
    rw [Prod.ext ht hy]

/-- The frontier of a compact convex set with nonempty interior in a real normed space is not
contractible. -/
theorem not_contractibleSpace_frontier {K : Set E} (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) : ¬ ContractibleSpace ↥(frontier K) := by
  classical
  intro _
  obtain ⟨c, hc⟩ := hint
  obtain ⟨p₀, ⟨H⟩⟩ := id_nullhomotopic ↥(frontier K)
  have h0 : (c + ·) ⁻¹' K ∈ 𝓝 0 := (continuous_const_add c).continuousAt.preimage_mem_nhds
    (by rw [add_zero]; exact mem_interior_iff_mem_nhds.mp hc)
  have hSb : Bornology.IsVonNBounded ℝ ((c + ·) ⁻¹' K) := (NormedSpace.isVonNBounded_iff ℝ).2
    ((Homeomorph.addLeft c).isCompact_preimage.2 hcomp).isBounded
  let q : unitInterval × ↥(frontier K) → ↥K := fun p =>
    ⟨(p.1 : ℝ) • c + (1 - (p.1 : ℝ)) • p.2.val,
      hconv (interior_subset hc) (hcomp.isClosed.frontier_subset p.2.property)
        p.1.property.1 (sub_nonneg.2 p.1.property.2) (add_sub_cancel _ _)⟩
  have hq_cont : Continuous q := Continuous.subtype_mk (by fun_prop) _
  have hq_surj : Function.Surjective q := coneQuotient_surjective hcomp hconv hc h0 hSb p₀
  have : CompactSpace ↥(frontier K) := isCompact_iff_compactSpace.mp
    (hcomp.of_isClosed_subset isClosed_frontier hcomp.isClosed.frontier_subset)
  have hquot : Topology.IsQuotientMap q := .of_surjective_continuous hq_surj hq_cont
  let r₀ : ↥K → ↥(frontier K) := fun x => H (Function.surjInv hq_surj x)
  have hr₀_eq (p : unitInterval × ↥(frontier K)) : r₀ (q p) = H p :=
    coneQuotient_fibers hconv h0 H (congrArg Subtype.val (Function.surjInv_eq hq_surj (q p)))
  have hr₀ : Continuous r₀ := hquot.continuous_iff.mpr <| by
    simpa only [Function.comp_def, hr₀_eq] using H.continuous
  let r : E → E := fun x => if hx : x ∈ K then (r₀ ⟨x, hx⟩).val else x
  refine not_exists_retraction_frontier hcomp hconv ⟨c, hc⟩ ⟨r, ?_, ?_, ?_⟩
  · have hdom : K.domRestrict r = Subtype.val ∘ r₀ := funext fun x => by
      simp [r, x.property]
    rw [continuousOn_iff_continuous_domRestrict, hdom]
    exact continuous_subtypeVal.comp hr₀
  · intro x hx
    have hrx : r x = (r₀ ⟨x, hx⟩).val := by simp [r, hx]
    rw [hrx]
    exact (r₀ ⟨x, hx⟩).property
  · intro x hx
    have hxK : x ∈ K := hcomp.isClosed.frontier_subset hx
    have hxq : (⟨x, hxK⟩ : ↥K) = q (0, ⟨x, hx⟩) := Subtype.ext (by simp [q])
    have hfix : r₀ ⟨x, hxK⟩ = ⟨x, hx⟩ := by
      rw [hxq, hr₀_eq]
      exact H.apply_zero ⟨x, hx⟩
    simp [r, hxK, hfix]

/-- A sphere of positive radius in a finite-dimensional real normed space is not contractible. -/
theorem not_contractibleSpace_sphere [FiniteDimensional ℝ E] (c : E) {R : ℝ} (hR : 0 < R) :
    ¬ ContractibleSpace ↥(sphere c R) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [← frontier_closedBall c hR.ne']
  exact not_contractibleSpace_frontier (isCompact_closedBall c R) (convex_closedBall c R)
    ⟨c, ball_subset_interior_closedBall (mem_ball_self hR)⟩

/-- Any continuous map defined on a compact set `K` in a real normed space that fixes `frontier K`
pointwise covers `K`. -/
theorem subset_image_of_eqOn_frontier {K : Set E} (hcomp : IsCompact K) {f : E → E}
    (hc : ContinuousOn f K) (hfix : ∀ x ∈ frontier K, f x = x) : K ⊆ f '' K := by
  classical
  intro y hy
  by_contra hyf
  have hyi : y ∈ interior K := by_contra fun h => hyf ⟨y, hy, hfix y ⟨subset_closure hy, h⟩⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hyi)
  have : FiniteDimensional ℝ E := FiniteDimensional.of_isCompact_closedBall ℝ hε
    (hcomp.of_isClosed_subset isClosed_closedBall hball)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨R, hR, hKR⟩ := hcomp.isBounded.subset_ball_lt 0 y
  let g : E → E := fun x => if x ∈ K then f x else x
  have hg : Continuous g := continuous_if (fun x hx => hfix x (by simpa using hx))
    (by simpa [hcomp.isClosed.closure_eq] using hc) continuousOn_id
  have hgne : ∀ x, g x ≠ y := fun x => by
    by_cases hx : x ∈ K
    · simp only [g, hx, ↓reduceIte]
      exact fun h => hyf ⟨x, hx, h⟩
    · simp only [g, hx, ↓reduceIte]
      exact fun h => hx (h ▸ hy)
  let r : E → E := fun x => y + (R / dist (g x) y) • (g x - y)
  refine not_exists_retraction_sphere y hR ⟨r, ?_, ?_, ?_⟩
  · exact Continuous.continuousOn <| continuous_const.add <|
      (continuous_const.div (hg.dist continuous_const) fun x => dist_ne_zero.2 (hgne x)).smul
        (hg.sub continuous_const)
  · intro x _
    simp only [r, mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR (dist_pos.2 (hgne x)))]
    rw [← dist_eq_norm, div_mul_cancel₀ _ (dist_ne_zero.2 (hgne x))]
  · intro x hx
    have hxK : x ∉ K := fun h => (mem_ball.1 (hKR h)).ne (mem_sphere.1 hx)
    have hgx : g x = x := by simp [g, hxK]
    have hdist : dist x y = R := mem_sphere.1 hx
    dsimp only [r]
    rw [hgx, hdist, div_self hR.ne', one_smul, add_sub_cancel]

end Cslib.Brouwer
