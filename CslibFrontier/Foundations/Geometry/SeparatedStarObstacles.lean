/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Monotone

/-!
# Paths around star-convex obstacles in separated rectangles

A point in a rectangle escapes along a segment from the star center's direction. Outside
the open rectangles, horizontal and vertical segments connect the escapes through a
vertical line missing all the rectangles. The boundaries are available to these paths.

From a point in a compact convex region but outside a star-convex obstacle, continue the ray
from the star center to the region's frontier. Star convexity keeps the entire segment beyond
the starting point clear of the obstacle. This applies to a union of straight spokes at a
common center inside a bounding region.
-/

public section

namespace Cslib

/-- From a point of a compact convex region outside a star-convex obstacle, a straight
segment in the region reaches its frontier without touching the obstacle. -/
theorem exists_segment_to_frontier_avoiding_starConvex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K S : Set E} {c z : E}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hstar : StarConvex ℝ c S)
    (hc : c ∈ S) (hz : z ∈ K) (hzS : z ∉ S) :
    ∃ y ∈ frontier K, segment ℝ z y ⊆ K \ S := by
  have hnorm : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hzS (h.symm ▸ hc))
  let ray (u : ℝ) : E := c + u • (z - c)
  have hray : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have hone : ray 1 = z := by
    change c + (1 : ℝ) • (z - c) = z
    rw [one_smul, add_sub_cancel]
  let T : Set ℝ := Set.Ici 1 ∩ ray ⁻¹' K
  have hT : IsClosed T := isClosed_Ici.inter (hK.isClosed.preimage hray)
  have hTne : T.Nonempty := ⟨1, le_rfl, by simpa only [Set.mem_preimage, hone] using hz⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball c
  have hTb : BddAbove T := ⟨R / ‖z - c‖, fun u ⟨hu, huK⟩ => by
    have hd := Metric.mem_ball.mp (hR huK)
    rw [dist_eq_norm, show ray u - c = u • (z - c) from add_sub_cancel_left _ _, norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans hu)] at hd
    exact ((lt_div_iff₀ hnorm).mpr hd).le⟩
  let t := sSup T
  have ht : t ∈ T := hT.csSup_mem hTne hTb
  refine ⟨ray t, ?_, fun w hw => ⟨hconv.segment_subset hz ht.2 hw, ?_⟩⟩
  · rw [hK.isClosed.frontier_eq]
    refine ⟨ht.2, fun hi => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hray) t hi
    have hlt : t < t + ε / 2 := lt_add_of_pos_right _ (half_pos hε)
    have hnear : t + ε / 2 ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    exact (le_csSup hTb ⟨ht.1.trans hlt.le, interior_subset (s := K) (hball hnear)⟩).not_gt hlt
  · obtain ⟨s, hs, rfl⟩ := segment_eq_image_lineMap ℝ z (ray t) ▸ hw
    let u := 1 + s * (t - 1)
    have hu : 1 ≤ u := le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.mpr ht.1))
    have hupos : 0 < u := zero_lt_one.trans_le hu
    have heq : AffineMap.lineMap z (ray t) s = ray u := calc
      _ = (1 - s) • ray 1 + s • ray t := by rw [AffineMap.lineMap_apply_module, hone]
      _ = ray u := by
        dsimp only [ray, u]
        module
    rw [heq]
    intro huS
    have hback := hstar.add_smul_sub_mem huS (inv_nonneg.mpr hupos.le) (inv_le_one_of_one_le₀ hu)
    rw [show ray u - c = u • (z - c) from add_sub_cancel_left _ _, smul_smul,
      inv_mul_cancel₀ hupos.ne', one_smul, add_sub_cancel] at hback
    exact hzS hback

end Cslib

/-! ### Paths around star-convex obstacles in separated rectangles -/

namespace Cslib

private theorem isPathConnected_outside_vertical_band (A : Set ℝ) {x : ℝ} (hx : x ∉ A)
    (bottom top : ℝ) : IsPathConnected {z : ℂ | ¬(z.re ∈ A ∧ z.im ∈ Set.Ioo bottom top)} := by
  let U : Set ℂ := {z | ¬(z.re ∈ A ∧ z.im ∈ Set.Ioo bottom top)}
  have along (f : ℂ →ₗ[ℝ] ℝ) (z w : ℂ) (hw : f w = f z) (h : ∀ p, f p = f z → p ∈ U) :
      JoinedIn U z w :=
    JoinedIn.of_segment_subset fun p hp =>
      h p (((convex_singleton (𝕜 := ℝ) (f z)).linear_preimage f).segment_subset rfl hw hp)
  have vert (z : ℂ) (hz : z.re ∉ A) (y : ℝ) : JoinedIn U z ⟨z.re, y⟩ :=
    along Complex.reCLM.toLinearMap z ⟨z.re, y⟩ rfl fun p hp hb =>
      hz ((show p.re = z.re from hp) ▸ hb.1)
  have horiz (z : ℂ) (hz : z.im ∉ Set.Ioo bottom top) : JoinedIn U z ⟨x, z.im⟩ :=
    along Complex.imCLM.toLinearMap z ⟨x, z.im⟩ rfl fun p hp hb =>
      hz ((show p.im = z.im from hp) ▸ hb.2)
  refine ⟨⟨x, top⟩, fun h => hx h.1, fun z hz => ?_⟩
  by_cases h : z.re ∈ A
  · exact ((horiz z fun hh => hz ⟨h, hh⟩).trans (vert ⟨x, z.im⟩ hx top)).symm
  · exact ((vert z h top).trans (horiz ⟨z.re, top⟩ fun ht => lt_irrefl top ht.2)).symm

/-- The complement of star-convex obstacles in horizontally separated open rectangles is
path connected. All rectangles have the same vertical bounds, and a single vertical line
is assumed available outside their open horizontal intervals. -/
theorem isPathConnected_compl_iUnion_starConvex_of_separated_rectangles {ι : Type*}
    (S : ι → Set ℂ) (center : ι → ℂ) (left right : ι → ℝ) (bottom top : ℝ)
    (hstar : ∀ i, StarConvex ℝ (center i) (S i)) (hcenter : ∀ i, center i ∈ S i)
    (hinside : ∀ i z, z ∈ S i →
      z.re ∈ Set.Ioo (left i) (right i) ∧ z.im ∈ Set.Ioo bottom top)
    (hsep : Pairwise fun i j =>
      Disjoint (Set.Icc (left i) (right i)) (Set.Icc (left j) (right j)))
    {x : ℝ} (hgap : ∀ i, x ∉ Set.Ioo (left i) (right i)) :
    IsPathConnected (⋃ i, S i)ᶜ := by
  classical
  let A := ⋃ i, Set.Ioo (left i) (right i)
  let U : Set ℂ := {z | ¬(z.re ∈ A ∧ z.im ∈ Set.Ioo bottom top)}
  let W := (⋃ i, S i)ᶜ
  have hUW : U ⊆ W := fun z hz hb =>
    let ⟨i, hi⟩ := Set.mem_iUnion.mp hb
    hz ⟨Set.mem_iUnion.mpr ⟨i, (hinside i z hi).1⟩, (hinside i z hi).2⟩
  let box (i : ι) : Set ℂ := {z | z.re ∈ Set.Icc (left i) (right i) ∧ z.im ∈ Set.Icc bottom top}
  have compactBox (i : ι) : IsCompact (box i) :=
    Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have convexBox (i : ι) : Convex ℝ (box i) :=
    ((convex_Icc _ _).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap)
  have boundary_clear (i : ι) {y : ℂ} (hy : y ∈ frontier (box i)) : y ∈ U := by
    obtain ⟨hybox, hyint⟩ : y ∈ box i \ interior (box i) :=
      (compactBox i).isClosed.frontier_eq ▸ hy
    rintro ⟨hre, him⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hre
    by_cases he : i = j
    · subst j
      exact hyint <| ((((isOpen_Ioo (a := left i) (b := right i)).preimage
        Complex.continuous_re).inter ((isOpen_Ioo (a := bottom) (b := top)).preimage
          Complex.continuous_im)).subset_interior_iff (t := box i) |>.mpr
            fun _ hz => ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩) ⟨hj, him⟩
    · exact Set.disjoint_left.mp (hsep he) hybox.1 (Set.Ioo_subset_Icc_self hj)
  obtain ⟨a, ha, hconnect⟩ := isPathConnected_outside_vertical_band A
    (fun h => (Set.mem_iUnion.mp h).elim hgap) bottom top
  refine ⟨a, hUW ha, fun z hz => ?_⟩
  by_cases hzU : z ∈ U
  · exact (hconnect hzU).mono hUW
  · obtain ⟨⟨i, hi⟩, him⟩ : (∃ i, z.re ∈ Set.Ioo (left i) (right i)) ∧ z.im ∈ Set.Ioo bottom top :=
      by simpa only [U, Set.mem_ofPred_eq, not_not, A, Set.mem_iUnion] using hzU
    obtain ⟨y, hy, hseg⟩ := exists_segment_to_frontier_avoiding_starConvex (compactBox i)
      (convexBox i) (hstar i) (hcenter i) ⟨Set.Ioo_subset_Icc_self hi, Set.Ioo_subset_Icc_self him⟩
      fun h => hz (Set.mem_iUnion.mpr ⟨i, h⟩)
    refine ((hconnect (boundary_clear i hy)).mono hUW).trans (JoinedIn.of_segment_subset ?_).symm
    intro w hw hbad
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hbad
    by_cases he : i = j
    · subst he
      exact (hseg hw).2 hj
    · exact Set.disjoint_left.mp (hsep he) (hseg hw).1.1
        (Set.Ioo_subset_Icc_self (hinside j w hj).1)

end Cslib
