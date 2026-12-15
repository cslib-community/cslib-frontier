/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.Visibility
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Left Empty Triangles of Maximal Crossing-Free Straight-Line Drawings

Proves existence, uniqueness, and angular emptiness of the unique left-adjacent empty triangle
`IsLeftEmptyTri` attached to any directed edge of a maximal crossing-free straight-line drawing
that has at least one vertex strictly to its left.

## Main definitions

* `Cslib.Incidence.PlanarEuler.IsLeftEmptyTri`: `Prop`-valued structure packaging a positively
  oriented empty triangle `(u, v, w)` whose sides `(u, w)` and `(v, w)` are edges of `H`.

## Main results

* `Cslib.Incidence.PlanarEuler.exists_adj_in_leftHalf`: in a maximal crossing-free drawing, every
  directed edge `(u, v)` with a vertex strictly to its left bounds a left empty triangle.
* `Cslib.Incidence.PlanarEuler.exists_adj_in_leftHalf_unique`: the left empty triangle on `(u, v)`
  is unique.
* `Cslib.Incidence.PlanarEuler.no_neighbor_between_of_leftTri`: no neighbor `v'` of `u` can lie
  strictly inside the angular sector from `(u, v)` to `(u, w)`.

## Implementation notes

* Modeling `IsLeftEmptyTri` as a `Prop`-valued `structure` with named fields (`pos_area`, `adj_uw`,
  `adj_vw`, `empty`) replaces multi-conjunct projection chains throughout the triangulation proof.
-/

namespace Cslib.Incidence.PlanarEuler

/-- `w` forms a positively oriented empty triangle on the left of directed edge `(u, v)` in `H`. -/
public structure IsLeftEmptyTri {V : Type*} (p : V → ℂ) (H : SimpleGraph V) (u v w : V) :
    Prop where
  /-- The oriented triangle `(u, v, w)` has strictly positive signed area. -/
  pos_area : 0 < zcross (p v - p u) (p w - p u)
  /-- Vertex `w` is adjacent to `u` in `H`. -/
  adj_uw : H.Adj u w
  /-- Vertex `w` is adjacent to `v` in `H`. -/
  adj_vw : H.Adj v w
  /-- No vertex other than `u, v, w` lies in `closedTri (p u) (p v) (p w)`. -/
  empty : ∀ z : V, z ≠ u → z ≠ v → z ≠ w → p z ∉ closedTri (p u) (p v) (p w)

section LeftEmptyTriangle

variable {V : Type*} {H : SimpleGraph V}

private theorem leftTri_adj_side (D : StraightLineDrawing V H) (hmcf : IsMaxCrossingFree D)
    {u v w a₀ : V} {m a₁ c₁ : ℂ} (huv : H.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hm : m = midC (zpos D.pos u) (zpos D.pos v))
    (hw_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u))
    (hw_disj : ∀ c d : V, H.Adj c d →
      Disjoint (openSegC m (zpos D.pos w)) (openSegC (zpos D.pos c) (zpos D.pos d)))
    (ha₀ : a₀ = u ∨ a₀ = v)
    (hΔ : 0 < zcross (m - a₁) (c₁ - a₁))
    (hac : (a₁ = zpos D.pos a₀ ∧ c₁ = zpos D.pos w) ∨
      (a₁ = zpos D.pos w ∧ c₁ = zpos D.pos a₀))
    (hsub_tri : closedTri a₁ m c₁ ⊆ closedTri (zpos D.pos u) (zpos D.pos v) (zpos D.pos w))
    (hsdiff_ok : ∀ y : V, zpos D.pos y ∈ closedTri a₁ m c₁ \ {a₁, m, c₁} →
      y ≠ u ∧ y ≠ v ∧ y ≠ w)
    (hempty : ∀ z : V, z ≠ u → z ≠ v → z ≠ w →
      zpos D.pos z ∉ closedTri (zpos D.pos u) (zpos D.pos v) (zpos D.pos w)) :
    H.Adj a₀ w := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hm_seg : m ∈ openSegC (p u) (p v) := hm ▸ midC_mem_openSegC (p u) (p v)
  have hm_not_v : ∀ z : V, m ≠ p z := hm ▸ midC_ne_zpos D huv
  by_contra hnadj
  have ha0w : a₀ ≠ w := ha₀.elim (fun h => h ▸ hwu.symm) (fun h => h ▸ hwv.symm)
  have seg_lh : ∀ {q : ℂ}, q ∈ openSegC (p a₀) (p w) → 0 < zcross (p v - p u) (q - p u) := by
    rintro q ⟨t, ht0, _, hqe⟩
    rw [hqe, zcross_sub_combo]
    rcases ha₀ with rfl | rfl
    · rw [sub_self, zcross_zero_right, mul_zero, zero_add]
      exact mul_pos ht0 hw_lh
    · rw [zcross_self, mul_zero, zero_add]
      exact mul_pos ht0 hw_lh
  rcases hmcf.maximal a₀ w ha0w hnadj with ⟨z, _, hzw, hzseg⟩ | ⟨c, d, hcd, hnd⟩
  · have hz_segC : p z ∈ openSegC (p a₀) (p w) := (zpos_mem_openSegC_iff D.pos a₀ w z).mpr hzseg
    have hzlh : 0 < zcross (p v - p u) (p z - p u) := seg_lh hz_segC
    have hzu : z ≠ u := fun h => by
      rw [h, sub_self, zcross_zero_right] at hzlh
      exact lt_irrefl 0 hzlh
    have hzv : z ≠ v := fun h => by
      rw [h, zcross_self] at hzlh
      exact lt_irrefl 0 hzlh
    have hztri : p z ∈ closedTri (p u) (p v) (p w) := by
      rcases hz_segC with ⟨t, ht0, ht1, hzeq⟩
      rcases ha₀ with rfl | rfl
      · exact hzeq ▸ closedTri_convex (left_mem_closedTri hw_lh.le)
          (right_mem_closedTri hw_lh.le) ht0.le ht1.le
      · exact hzeq ▸ closedTri_convex (mid_mem_closedTri hw_lh.le)
          (right_mem_closedTri hw_lh.le) ht0.le ht1.le
    exact hempty z hzu hzv hzw hztri
  · rcases exists_mem_openSegC_of_not_disjoint D hnd with ⟨q, hqaw, hqcd⟩
    have hqac : q ∈ openSegC a₁ c₁ := by
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hqaw
      · rw [openSegC_symm]
        exact hqaw
    have hqlh : 0 < zcross (p v - p u) (q - p u) := seg_lh hqaw
    have hsne_uv : s(c, d) ≠ s(u, v) := fun heq => by
      have hquv : q ∈ openSegC (p u) (p v) := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hqcd
        · rwa [openSegC_symm]
      exact hqlh.ne' (zcross_of_mem_openSegC hquv)
    have hsne_aw : s(c, d) ≠ s(a₀, w) := fun heq => hnadj <| by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcd
      · exact hcd.symm
    have hne_pair : ¬ ((a₁ = p c ∧ c₁ = p d) ∨ (a₁ = p d ∧ c₁ = p c)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply hsne_aw <;> rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hp_inj h1.symm, hp_inj h2.symm⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hp_inj h1.symm, hp_inj h2.symm⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hp_inj h2.symm, hp_inj h1.symm⟩)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hp_inj h2.symm, hp_inj h1.symm⟩)
    have hdisj_muv := hm ▸ openSegC_disjoint_mid_side D hmcf.disjoint huv ha₀ hcd hsne_uv
    have hdisjAB : Disjoint (openSegC (p c) (p d)) (openSegC a₁ m) := by
      rcases hac with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hdisj_muv
      · rw [openSegC_symm (p w) m]
        exact (hw_disj c d hcd).symm
    have hdisjBC : Disjoint (openSegC (p c) (p d)) (openSegC m c₁) := by
      rcases hac with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (hw_disj c d hcd).symm
      · rw [openSegC_symm m (p a₀)]
        exact hdisj_muv
    have ha₁_not : a₁ ∉ openSegC (p c) (p d) :=
      hac.elim (fun h => h.1 ▸ zpos_notMem_openSegC_of_adj D hcd a₀)
        (fun h => h.1 ▸ zpos_notMem_openSegC_of_adj D hcd w)
    have hc₁_not : c₁ ∉ openSegC (p c) (p d) :=
      hac.elim (fun h => h.2 ▸ zpos_notMem_openSegC_of_adj D hcd w)
        (fun h => h.2 ▸ zpos_notMem_openSegC_of_adj D hcd a₀)
    have hm_not : m ∉ openSegC (p c) (p d) := fun h =>
      Set.disjoint_left.mp (openSegC_disjoint_of_adj D hmcf.disjoint hcd huv hsne_uv) h hm_seg
    have hnot_in : ∀ y : V, p y ∉ closedTri a₁ m c₁ \ {a₁, m, c₁} := fun y hy => by
      obtain ⟨hyu, hyv, hyw⟩ := hsdiff_ok y hy
      exact hempty y hyu hyv hyw (hsub_tri hy.1)
    exact tri_boundary_ac_no_cross hΔ (fun h => hcd.ne (hp_inj h)) hne_pair
      hdisjAB hdisjBC ha₁_not hm_not hc₁_not (hnot_in c) (hnot_in d)
      (hm_not_v c).symm (hm_not_v d).symm hqac hqcd

private theorem leftTri_half_ray_cross_has_vertex (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v w a₀ z₀ x₂ y₂ : V} {m a₁ c₁ r₂ : ℂ}
    (huv : H.Adj u v) (hm : m = midC (zpos D.pos u) (zpos D.pos v))
    (hw_disj : ∀ c d : V, H.Adj c d → Disjoint (openSegC m (zpos D.pos w))
      (openSegC (zpos D.pos c) (zpos D.pos d)))
    (hw_nov : ∀ z : V, zpos D.pos z ∉ openSegC m (zpos D.pos w))
    (ha₀ : a₀ = u ∨ a₀ = v) (hΔ : 0 < zcross (m - a₁) (c₁ - a₁))
    (hac : (a₁ = zpos D.pos a₀ ∧ c₁ = zpos D.pos w) ∨ (a₁ = zpos D.pos w ∧ c₁ = zpos D.pos a₀))
    (hz0_tri : zpos D.pos z₀ ∈ closedTri a₁ m c₁) (hz0u : z₀ ≠ u) (hz0v : z₀ ≠ v) (hz0w : z₀ ≠ w)
    (hx₂y₂ : H.Adj x₂ y₂) (hr₂mz : r₂ ∈ openSegC m (zpos D.pos z₀))
    (hr₂xy : r₂ ∈ openSegC (zpos D.pos x₂) (zpos D.pos y₂))
    (hr₂_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (r₂ - zpos D.pos u))
    (hm_nc : m ∉ openSegC (zpos D.pos x₂) (zpos D.pos y₂)) :
    zpos D.pos x₂ ∈ closedTri a₁ m c₁ \ {a₁, m, c₁} ∨
      zpos D.pos y₂ ∈ closedTri a₁ m c₁ \ {a₁, m, c₁} := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hm_seg : m ∈ openSegC (p u) (p v) := hm ▸ midC_mem_openSegC (p u) (p v)
  have hm_not_v : ∀ z : V, m ≠ p z := fun z => hm ▸ midC_ne_zpos D huv z
  have hno_uv : p z₀ ∉ openSegC (p a₀) m := fun hy =>
    ha₀.elim (fun h => zpos_notMem_openSegC_of_adj D huv z₀ (openSegC_left_sub hm_seg (h ▸ hy)))
      (fun h => zpos_notMem_openSegC_of_adj D huv z₀
        (openSegC_symm (p u) (p v) ▸
          openSegC_left_sub (openSegC_symm (p u) (p v) ▸ hm_seg) (h ▸ hy)))
  have h_not_sides : p z₀ ∉ openSegC a₁ m ∧ p z₀ ∉ openSegC m c₁ := by
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hno_uv, hw_nov z₀⟩
    · exact ⟨fun h => hw_nov z₀ (by rwa [← openSegC_symm]),
        fun h => hno_uv (by rwa [openSegC_symm])⟩
  have hz0_ne_a0 : p z₀ ≠ p a₀ := fun h =>
    ha₀.elim (fun hu => hz0u (hp_inj (hu ▸ h))) (fun hv => hz0v (hp_inj (hv ▸ h)))
  have hz0A := baryA_pos_of_not_edge_bc hΔ hz0_tri (hm_not_v z₀).symm
    (hac.elim (fun h => h.2 ▸ fun he => hz0w (hp_inj he)) (fun h => h.2 ▸ hz0_ne_a0)) h_not_sides.2
  have hz0C := baryC_pos_of_not_edge_ab hΔ hz0_tri
    (hac.elim (fun h => h.1 ▸ hz0_ne_a0) (fun h => h.1 ▸ fun he => hz0w (hp_inj he)))
    (hm_not_v z₀).symm h_not_sides.1
  obtain ⟨_, hz0B, _⟩ := (mem_closedTri_iff_bary hΔ).mp hz0_tri
  rcases hr₂mz with ⟨tr, htr0, htr1, hr2_eq⟩
  have hr2A : 0 < baryA a₁ m c₁ r₂ := by
    rw [hr2_eq, baryA_combo, baryA_self_b hΔ.ne', mul_zero, zero_add]
    exact mul_pos htr0 hz0A
  have hr2B : 0 < baryB a₁ m c₁ r₂ := by
    rw [hr2_eq, baryB_combo, baryB_self_b hΔ.ne', mul_one]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr htr1) (mul_nonneg htr0.le hz0B)
  have hr2C : 0 < baryC a₁ m c₁ r₂ := by
    rw [hr2_eq, baryC_combo, baryC_self_b, mul_zero, zero_add]
    exact mul_pos htr0 hz0C
  have hsne_uv : s(x₂, y₂) ≠ s(u, v) := fun heq =>
    hr₂_lh.ne' (zcross_of_mem_openSegC <| (Sym2.eq_iff.mp heq).elim
      (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hr₂xy) (fun ⟨h1, h2⟩ => openSegC_symm _ _ ▸ h1 ▸ h2 ▸ hr₂xy))
  have hdisj_ab : Disjoint (openSegC (p x₂) (p y₂)) (openSegC a₁ m) :=
    hac.elim (fun h => h.1 ▸ hm ▸ openSegC_disjoint_mid_side D hdisj huv ha₀ hx₂y₂ hsne_uv)
      (fun h => h.1 ▸ (openSegC_symm (p w) m ▸ (hw_disj x₂ y₂ hx₂y₂).symm))
  have hdisj_bc : Disjoint (openSegC (p x₂) (p y₂)) (openSegC m c₁) :=
    hac.elim (fun h => h.2 ▸ (hw_disj x₂ y₂ hx₂y₂).symm)
      (fun h => h.2 ▸ (openSegC_symm m (p a₀) ▸
        hm ▸ openSegC_disjoint_mid_side D hdisj huv ha₀ hx₂y₂ hsne_uv))
  exact tri_strict_inter_vertex_mem hΔ (fun h => hx₂y₂.ne (hp_inj h)) hdisj_ab hdisj_bc
    (hac.elim (fun h => h.1 ▸ zpos_notMem_openSegC_of_adj D hx₂y₂ a₀)
      (fun h => h.1 ▸ zpos_notMem_openSegC_of_adj D hx₂y₂ w)) hm_nc
    (hac.elim (fun h => h.2 ▸ zpos_notMem_openSegC_of_adj D hx₂y₂ w)
      (fun h => h.2 ▸ zpos_notMem_openSegC_of_adj D hx₂y₂ a₀))
    (hm_not_v x₂).symm (hm_not_v y₂).symm hr2A hr2B hr2C hr₂xy

private theorem leftTri_half_empty [Finite V] (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v w a₀ z : V} {m a₁ c₁ : ℂ} (huv : H.Adj u v)
    (hm : m = midC (zpos D.pos u) (zpos D.pos v))
    (hw_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u))
    (hw_nov : ∀ y : V, zpos D.pos y ∉ openSegC m (zpos D.pos w))
    (hw_disj : ∀ c d : V, H.Adj c d → Disjoint (openSegC m (zpos D.pos w))
      (openSegC (zpos D.pos c) (zpos D.pos d)))
    (hmin_contra : ∀ w' : V,
      0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w' - zpos D.pos u) →
      (∀ y : V, zpos D.pos y ∉ openSegC m (zpos D.pos w')) →
      (∀ c d : V, H.Adj c d → Disjoint (openSegC m (zpos D.pos w'))
        (openSegC (zpos D.pos c) (zpos D.pos d))) →
      zpos D.pos w' ∈ closedTri (zpos D.pos u) (zpos D.pos v) (zpos D.pos w) →
      w' ≠ u → w' ≠ v → w' ≠ w → False)
    (ha₀ : a₀ = u ∨ a₀ = v) (hΔ : 0 < zcross (m - a₁) (c₁ - a₁))
    (hac : (a₁ = zpos D.pos a₀ ∧ c₁ = zpos D.pos w) ∨ (a₁ = zpos D.pos w ∧ c₁ = zpos D.pos a₀))
    (hsub_tri : closedTri a₁ m c₁ ⊆ closedTri (zpos D.pos u) (zpos D.pos v) (zpos D.pos w))
    (hsdiff_ok : ∀ y : V, zpos D.pos y ∈ closedTri a₁ m c₁ \ {a₁, m, c₁} → y ≠ u ∧ y ≠ v ∧ y ≠ w)
    (hzu : z ≠ u) (hzv : z ≠ v) (hzw : z ≠ w) (hz₁ : zpos D.pos z ∈ closedTri a₁ m c₁) : False := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hm_not_v : ∀ y : V, m ≠ p y := fun y => hm ▸ midC_ne_zpos D huv y
  have hm0 : zcross (p v - p u) (m - p u) = 0 := hm ▸ zcross_mid_zero (p u) (p v)
  have hne_uv (y : V) (hy : 0 < zcross (p v - p u) (p y - p u)) : y ≠ u ∧ y ≠ v :=
    ⟨fun h => lt_irrefl (0 : ℝ) (by rwa [h, sub_self, zcross_zero_right] at hy),
     fun h => lt_irrefl (0 : ℝ) (by rwa [h, zcross_self] at hy)⟩
  -- Identify the half-triangle `closedTri a₁ m c₁` with `triSet m (p a₀) (p w)`.
  have hnc_a0w : zcross (p a₀ - m) (p w - m) ≠ 0 := by
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [zcross_sub_swap]
      exact neg_ne_zero.mpr hΔ.ne'
    · rw [zcross_tri_rot (p w) m (p a₀)]
      exact hΔ.ne'
  have htri_a1c1 : triSet m (p a₀) (p w) = closedTri a₁ m c₁ := by
    dsimp only [triSet]
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hneg : ¬ 0 ≤ zcross (p a₀ - m) (p w - m) := by
        rw [zcross_sub_swap]
        linarith only [hΔ]
      rw [ite_eq_right hneg]
      exact (closedTri_rot_eq m (p w) (p a₀)).trans (closedTri_rot_eq (p w) (p a₀) m)
    · have hpos : 0 ≤ zcross (p a₀ - m) (p w - m) := by
        rw [zcross_tri_rot (p w) m (p a₀)]
        exact hΔ.le
      rw [ite_eq_left hpos]
      exact (closedTri_rot_eq m (p a₀) (p w)).trans (closedTri_rot_eq (p a₀) (p w) m)
  -- Pick the closest interior vertex `z₀` along its ray from `m` and run visibility descent.
  let S0 : Finset V := Finset.univ.filter fun y : V =>
    y ≠ u ∧ y ≠ v ∧ y ≠ w ∧ p y ∈ closedTri a₁ m c₁
  rcases ray_closest_vertex p m S0 (fun y _ h => hm_not_v y h.symm)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hzv, hzw, hz₁⟩) with
    ⟨z₀, hz0S0, _, _, hz0_close⟩
  obtain ⟨hz0u, hz0v, hz0w, hz0_tri⟩ := (Finset.mem_filter.mp hz0S0).2
  have hlh_of_mem {y : V} (hyu : y ≠ u) (hyv : y ≠ v) (hyt : p y ∈ closedTri (p u) (p v) (p w)) :
      0 < zcross (p v - p u) (p y - p u) := by
    have hC := baryC_pos_of_not_edge_ab hw_lh hyt (fun h => hyu (hp_inj h))
      (fun h => hyv (hp_inj h)) (zpos_notMem_openSegC_of_adj D huv y)
    rw [← baryC_mul (p u) (p v) (p w) (p y) hw_lh.ne']
    exact mul_pos hC hw_lh
  have hz0_lh := hlh_of_mem hz0u hz0v (hsub_tri hz0_tri)
  have hno_v_z0 : ∀ y : V, p y ∉ openSegC m (p z₀) := by
    rintro y ⟨t, ht0, ht1, hy_eq⟩
    have hylh : 0 < zcross (p v - p u) (p y - p u) := by
      rw [hy_eq, zcross_sub_combo, hm0, mul_zero, zero_add]
      exact mul_pos ht0 hz0_lh
    have ⟨hyu, hyv⟩ := hne_uv y hylh
    have hyw : y ≠ w := fun hyw => by
      have h1 : zcross (p w - m) (p a₀ - m) ≠ 0 := by
        rw [zcross_antisymm]
        exact neg_ne_zero.mpr hnc_a0w
      have hseg : p w ∈ openSegC m (p z₀) := hyw ▸ ⟨t, ht0, ht1, hy_eq⟩
      have h2 := not_z_mem_triSet_of_subseg h1 (c := p a₀) hseg
      rw [triSet_swap_bc hnc_a0w, htri_a1c1] at h2
      exact h2 hz0_tri
    exact hz0_close y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu, hyv, hyw,
      hy_eq ▸ closedTri_convex (mid_mem_closedTri hΔ.le) hz0_tri ht0.le ht1.le⟩)
      ⟨t, ht0, ht1, hy_eq⟩
  by_cases hex : ∃ c d : V, H.Adj c d ∧ ¬ Disjoint (openSegC m (p z₀)) (openSegC (p c) (p d))
  · rcases first_edge_crossing_leftHalf D hdisj huv hm hz0_lh hno_v_z0 hex with
      ⟨x₂, y₂, r₂, hx₂y₂, hr₂mz, hr₂xy, hr₂_lh, hm_nc, hmr₂⟩
    by_cases h_in_S0 : x₂ ∈ S0 ∨ y₂ ∈ S0
    · rcases exists_oriented_edge_of_or (p := p) h_in_S0 hx₂y₂ hr₂xy with
        ⟨c₂, d₂, hc₂S, hc₂d₂, hr₂c₂d₂⟩
      obtain ⟨hc₂u, hc₂v, hc₂w, hc₂_tri⟩ := (Finset.mem_filter.mp hc₂S).2
      have hm_nc2 : m ∉ openSegC (p c₂) (p d₂) :=
        notMem_openSegC_of_mid_ray D hdisj huv (hm ▸ midC_mem_openSegC (p u) (p v)) hz0_lh
          hc₂d₂ (Set.not_disjoint_iff.mpr ⟨r₂, hr₂mz, hr₂c₂d₂⟩)
      have hnc₂ := zcross_sub_edge_endpoint_ne_zero D hc₂d₂ (Or.inl rfl) (hm_not_v z₀) hr₂mz hr₂c₂d₂
        hm_not_v hno_v_z0 hm_nc2 (zpos_notMem_openSegC_of_adj D hc₂d₂ z₀)
      have hr₂_tri0 : r₂ ∈ closedTri a₁ m c₁ :=
        let ⟨_, ht0, ht1, h⟩ := hr₂mz
        h ▸ closedTri_convex (mid_mem_closedTri hΔ.le) hz0_tri ht0.le ht1.le
      rcases exists_unblocked_ray_in_tri D hdisj huv _ r₂ c₂ c₂ d₂ hc₂d₂ (Or.inl rfl) hr₂c₂d₂
          hr₂_lh (hlh_of_mem hc₂u hc₂v (hsub_tri hc₂_tri)) (hm ▸ hnc₂) (hm ▸ hmr₂) le_rfl with
        ⟨w', hw'T, hw'lh, hw'nov, hw'disj⟩
      have hw'tri0 : p w' ∈ closedTri a₁ m c₁ := htri_a1c1 ▸
        triSet_subset_of_vertices hnc₂ (htri_a1c1 ▸ mid_mem_closedTri hΔ.le)
          (htri_a1c1 ▸ hr₂_tri0) (htri_a1c1 ▸ hc₂_tri) (hm.symm ▸ hw'T)
      have ⟨hw'u, hw'v⟩ := hne_uv w' hw'lh
      have hw'w : w' ≠ w := fun h => not_c_mem_triSet_of_sub hnc_a0w hnc₂ (htri_a1c1 ▸ hr₂_tri0)
        (htri_a1c1 ▸ hc₂_tri) (not_eq_zpos_of_mem_openSegC D hx₂y₂ hr₂xy w)
        (fun heq => hc₂w (hp_inj heq)) (h ▸ hm.symm ▸ hw'T)
      exact hmin_contra w' hw'lh (hm.symm ▸ hw'nov) (hm.symm ▸ hw'disj) (hsub_tri hw'tri0)
        hw'u hw'v hw'w
    · push Not at h_in_S0
      rcases leftTri_half_ray_cross_has_vertex D hdisj huv hm hw_disj hw_nov ha₀ hΔ hac hz0_tri
          hz0u hz0v hz0w hx₂y₂ hr₂mz hr₂xy hr₂_lh hm_nc with hx2 | hy2
      · obtain ⟨h1, h2, h3⟩ := hsdiff_ok x₂ hx2
        exact h_in_S0.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, hx2.1⟩)
      · obtain ⟨h1, h2, h3⟩ := hsdiff_ok y₂ hy2
        exact h_in_S0.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, hy2.1⟩)
  · push Not at hex
    exact hmin_contra z₀ hz0_lh hno_v_z0 hex (hsub_tri hz0_tri) hz0u hz0v hz0w

/-- In a maximal crossing-free drawing, every directed edge `(u, v)` with a vertex strictly in its
left half-plane bounds a left empty triangle `(u, v, w)`. -/
public theorem exists_adj_in_leftHalf [Finite V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D) {u v w₀ : V} (huv : H.Adj u v)
    (hw₀ : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)) :
    ∃ w : V, IsLeftEmptyTri (zpos D.pos) H u v w := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  let m : ℂ := midC (p u) (p v)
  -- Among vertices visible from `m` in the left half-plane, minimize the number of vertices inside
  -- `closedTri (p u) (p v) (p w)`.
  let good : Finset V := Finset.univ.filter fun w : V =>
    0 < zcross (p v - p u) (p w - p u) ∧ (∀ z : V, p z ∉ openSegC m (p w)) ∧
      ∀ c d : V, H.Adj c d → Disjoint (openSegC m (p w)) (openSegC (p c) (p d))
  let S (w : V) : Finset V := Finset.univ.filter fun z : V =>
    z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ p z ∈ closedTri (p u) (p v) (p w)
  have hgood_ne : good.Nonempty :=
    let ⟨w, h1, h2, h3⟩ := exists_unblocked_ray_from_mid D hmcf.disjoint huv hw₀
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩⟩
  rcases Finset.exists_min_image good (fun w => (S w).card) hgood_ne with ⟨w, hwg, hmin⟩
  obtain ⟨hw_lh, hw_nov, hw_disj⟩ := (Finset.mem_filter.mp hwg).2
  have hp_inj := zpos_inj D.inj
  have hwu : w ≠ u := fun h => lt_irrefl (0 : ℝ) (by rwa [h, sub_self, zcross_zero_right] at hw_lh)
  have hwv : w ≠ v := fun h => lt_irrefl (0 : ℝ) (by rwa [h, zcross_self] at hw_lh)
  have hhalf_lt (w' : V) (hw'_lh : 0 < zcross (p v - p u) (p w' - p u))
      (hw'_nov : ∀ y : V, p y ∉ openSegC m (p w'))
      (hw'_disj : ∀ c d : V, H.Adj c d → Disjoint (openSegC m (p w')) (openSegC (p c) (p d)))
      (hw'tri : p w' ∈ closedTri (p u) (p v) (p w)) (hw'u : w' ≠ u) (hw'v : w' ≠ v)
      (hw'w : w' ≠ w) : False := by
    have htri_eq : triSet (p u) (p v) (p w) = closedTri (p u) (p v) (p w) := ite_eq_left hw_lh.le
    have htri'_eq : triSet (p u) (p v) (p w') = closedTri (p u) (p v) (p w') :=
      ite_eq_left hw'_lh.le
    have hsub : closedTri (p u) (p v) (p w') ⊆ closedTri (p u) (p v) (p w) := by
      have h1 := triSet_subset_of_vertices hw'_lh.ne' (a := p u) (b := p v) (c := p w)
        (htri_eq ▸ left_mem_closedTri hw_lh.le) (htri_eq ▸ mid_mem_closedTri hw_lh.le)
        (htri_eq ▸ hw'tri)
      rwa [htri_eq, htri'_eq] at h1
    have hnotw : p w ∉ closedTri (p u) (p v) (p w') := htri'_eq ▸
      not_c_mem_triSet_of_sub hw_lh.ne' hw'_lh.ne' (htri_eq ▸ mid_mem_closedTri hw_lh.le)
        (htri_eq ▸ hw'tri) (fun h => hwv (hp_inj h.symm)) (fun h => hw'w (hp_inj h))
    have hss : S w' ⊂ S w := (Finset.ssubset_iff_of_subset fun z hz =>
      let ⟨h1, h2, _, h4⟩ := (Finset.mem_filter.mp hz).2
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, fun hzw => hnotw (hzw ▸ h4), hsub h4⟩).mpr
      ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'u, hw'v, hw'w, hw'tri⟩, by simp⟩
    exact (Finset.card_lt_card hss).not_ge
      (hmin w' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'_lh, hw'_nov, hw'_disj⟩))
  -- Split `(p u, p v, p w)` along the median `m → p w` into two half-triangles and show both empty.
  have hposL : 0 < zcross (m - p u) (p w - p u) := by
    rw [zcross_mid_left (p u) (p v) (p w)]
    linarith only [hw_lh]
  have hposR : 0 < zcross (m - p w) (p v - p w) := by
    rw [zcross_tri_rot (p v) (p w) m, zcross_tri_rot m (p v) (p w),
      zcross_mid_right (p u) (p v) (p w)]
    linarith only [hw_lh]
  have hp_not_L : p u ∉ closedTri (p w) m (p v) := fun h => by
    have heq : zcross (m - p w) (p u - p w) = -(1 / 2 : ℝ) * zcross (p v - p u) (p w - p u) := by
      rw [zcross_tri_rot (p u) (p w) m, zcross_tri_rot m (p u) (p w),
        zcross_sub_swap (p u) m (p w), zcross_mid_left (p u) (p v) (p w)]
      ring
    linarith only [h.1, heq, hw_lh]
  have hp_not_R : p v ∉ closedTri (p u) m (p w) := fun h => by
    obtain ⟨_, h2, _⟩ := h
    have heq : zcross (p w - m) (p v - m) = -(1 / 2 : ℝ) * zcross (p v - p u) (p w - p u) := by
      rw [zcross_antisymm, zcross_mid_right (p u) (p v) (p w)]
      ring
    linarith only [h2, heq, hw_lh]
  have hm_tri_w : m ∈ closedTri (p u) (p v) (p w) := by
    have h := closedTri_convex (left_mem_closedTri hw_lh.le) (mid_mem_closedTri hw_lh.le)
      (t := 1 / 2) (by norm_num) (by norm_num)
    norm_num [m, midC] at h ⊢
    exact h
  have hsubL := closedTri_subset_of_vertices hposL (left_mem_closedTri hw_lh.le) hm_tri_w
    (right_mem_closedTri hw_lh.le)
  have hsubR := closedTri_subset_of_vertices hposR (right_mem_closedTri hw_lh.le) hm_tri_w
    (mid_mem_closedTri hw_lh.le)
  have hsdiffL : ∀ y : V, p y ∈ closedTri (p u) m (p w) \ {p u, m, p w} →
      y ≠ u ∧ y ≠ v ∧ y ≠ w := fun y ⟨hy1, hy2⟩ =>
    ⟨fun h => hy2 (Or.inl (congrArg p h)), fun h => hp_not_R (h ▸ hy1),
     fun h => hy2 (Or.inr (Or.inr (congrArg p h)))⟩
  have hsdiffR : ∀ y : V, p y ∈ closedTri (p w) m (p v) \ {p w, m, p v} →
      y ≠ u ∧ y ≠ v ∧ y ≠ w := fun y ⟨hy1, hy2⟩ =>
    ⟨fun h => hp_not_L (h ▸ hy1), fun h => hy2 (Or.inr (Or.inr (congrArg p h))),
     fun h => hy2 (Or.inl (congrArg p h))⟩
  have hempty : ∀ z : V, z ≠ u → z ≠ v → z ≠ w → p z ∉ closedTri (p u) (p v) (p w) :=
    fun z hzu hzv hzw hztri => by
      have htri_uvw : triSet (p u) (p v) (p w) = closedTri (p u) (p v) (p w) := ite_eq_left hw_lh.le
      rcases triSet_split_mid (u := p u) (v := p v) (w := p w) (m := m) rfl
          (htri_uvw.symm ▸ hztri) with hzL | hzR
      · have htri_umw : triSet (p u) m (p w) = closedTri (p u) m (p w) := ite_eq_left hposL.le
        exact leftTri_half_empty D hmcf.disjoint huv rfl hw_lh hw_nov hw_disj hhalf_lt (Or.inl rfl)
          hposL (Or.inl ⟨rfl, rfl⟩) hsubL hsdiffL hzu hzv hzw (htri_umw ▸ hzL)
      · have htri_mv : triSet m (p v) (p w) = closedTri (p w) m (p v) := by
          have hpos' : 0 ≤ zcross (p v - m) (p w - m) :=
            (zcross_tri_rot (p w) m (p v)).symm ▸ hposR.le
          exact (ite_eq_left hpos').trans
            ((closedTri_rot_eq m (p v) (p w)).trans (closedTri_rot_eq (p v) (p w) m))
        exact leftTri_half_empty D hmcf.disjoint huv rfl hw_lh hw_nov hw_disj hhalf_lt (Or.inr rfl)
          hposR (Or.inr ⟨rfl, rfl⟩) hsubR hsdiffR hzu hzv hzw (htri_mv ▸ hzR)
  exact ⟨w, ⟨hw_lh,
    leftTri_adj_side D hmcf huv hwu hwv rfl hw_lh hw_disj (Or.inl rfl) hposL
      (Or.inl ⟨rfl, rfl⟩) hsubL hsdiffL hempty,
    leftTri_adj_side D hmcf huv hwu hwv rfl hw_lh hw_disj (Or.inr rfl) hposR
      (Or.inr ⟨rfl, rfl⟩) hsubR hsdiffR hempty, hempty⟩⟩

/-- In a crossing-free drawing, at most one vertex forms a left empty triangle with `(u, v)`. -/
public theorem exists_adj_in_leftHalf_unique (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v w₁ w₂ : V} (huv : H.Adj u v)
    (hw₁ : IsLeftEmptyTri (zpos D.pos) H u v w₁)
    (hw₂ : IsLeftEmptyTri (zpos D.pos) H u v w₂) :
    w₁ = w₂ := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  by_contra hne
  have hlt_contra : ∀ {a b : V}, IsLeftEmptyTri p H u v a → IsLeftEmptyTri p H u v b →
      a ≠ b → 0 < zcross (p a - p u) (p b - p u) → False := by
    intro a b ha hb hab hlt
    rcases le_or_gt 0 (zcross (p b - p v) (p a - p v)) with hle | hgt
    · exact hb.empty a ha.adj_uw.ne' ha.adj_vw.ne' hab
        ⟨ha.pos_area.le, hle,
          zcross_tri_rot (p a) (p b) (p u) ▸ zcross_tri_rot (p u) (p a) (p b) ▸ hlt.le⟩
    · let A := zcross (p v - p u) (p a - p u)
      let B := zcross (p v - p u) (p b - p u)
      let C := zcross (p a - p u) (p b - p u)
      have hD : 0 < A + C - B := by
        have hID : A + C - B = -zcross (p b - p v) (p a - p v) := by
          simp only [A, B, C, zcross, Complex.sub_re, Complex.sub_im]
          ring
        linarith only [hgt, hID]
      have hden : 0 < A + C := add_pos ha.pos_area hlt
      let t := B / (A + C)
      let s := A / (A + C)
      have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith only [hD])
      have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith only [hlt])
      have hq_eq : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p a =
          ((1 - s : ℝ) : ℂ) * p v + (s : ℂ) * p b := by
        have hcr : ((A + C : ℝ) : ℂ) * (((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p a -
            (((1 - s : ℝ) : ℂ) * p v + (s : ℂ) * p b)) = 0 := by
          apply Complex.ext
          · simp only [Complex.zero_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.add_re]
            dsimp only [t, s]
            field_simp [hden.ne']
            simp only [A, B, C, zcross, Complex.sub_re, Complex.sub_im]
            ring
          · simp only [Complex.zero_im, Complex.im_ofReal_mul, Complex.sub_im, Complex.add_im]
            dsimp only [t, s]
            field_simp [hden.ne']
            simp only [A, B, C, zcross, Complex.sub_re, Complex.sub_im]
            ring
        exact sub_eq_zero.mp
          ((mul_eq_zero.mp hcr).resolve_left (Complex.ofReal_ne_zero.mpr hden.ne'))
      have hqu : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p a ∈ openSegC (p u) (p a) :=
        ⟨t, div_pos hb.pos_area hden, ht1, rfl⟩
      have hqv : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p a ∈ openSegC (p v) (p b) :=
        ⟨s, div_pos ha.pos_area hden, hs1, hq_eq⟩
      have hsne : s(u, a) ≠ s(v, b) := by
        simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun h1 _ => huv.ne h1, fun h1 _ => hb.adj_uw.ne h1⟩
      rw [mem_openSegC_iff_openSegment] at hqu hqv
      exact Set.disjoint_left.mp (hdisj u a v b ha.adj_uw hb.adj_vw hsne) hqu hqv
  rcases lt_trichotomy (zcross (p w₁ - p u) (p w₂ - p u)) 0 with hlt | heq | hgt
  · have hgt' : 0 < zcross (p w₂ - p u) (p w₁ - p u) := by
      rw [zcross_antisymm]
      linarith only [hlt]
    exact hlt_contra hw₂ hw₁ (Ne.symm hne) hgt'
  · let t₁ := zcross (p v - p u) (p w₁ - p u)
    let t₂ := zcross (p v - p u) (p w₂ - p u)
    have hvec : (t₂ : ℂ) * (p w₁ - p u) = (t₁ : ℂ) * (p w₂ - p u) := by
      simp only [zcross, Complex.sub_re, Complex.sub_im] at heq
      apply Complex.ext
      · simp only [t₁, t₂, zcross, Complex.re_ofReal_mul, Complex.sub_re, Complex.sub_im]
        linear_combination ((p v).re - (p u).re) * heq
      · simp only [t₁, t₂, zcross, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]
        linear_combination ((p v).im - (p u).im) * heq
    have hseg_contra : ∀ {x y : V} {tx ty : ℝ}, 0 < tx → 0 < ty → tx < ty →
        (ty : ℂ) * (p x - p u) = (tx : ℂ) * (p y - p u) → H.Adj u y → False := by
      intro x y tx ty htx hty hlt hv hadj
      have htyc : (ty : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hty.ne'
      have hseg : p x ∈ openSegC (p u) (p y) := by
        refine ⟨tx / ty, div_pos htx hty, (div_lt_one hty).mpr hlt, ?_⟩
        apply mul_left_cancel₀ htyc
        push_cast
        have hmul : (ty : ℂ) * ((1 - (tx : ℂ) / (ty : ℂ)) * p u + (tx : ℂ) / (ty : ℂ) * p y) =
            (ty : ℂ) * p u + (tx : ℂ) * (p y - p u) := by
          field_simp [htyc]
          ring
        linear_combination hv - hmul
      exact zpos_notMem_openSegC_of_adj D hadj x hseg
    rcases lt_trichotomy t₁ t₂ with h12 | h12 | h12
    · exact hseg_contra hw₁.pos_area hw₂.pos_area h12 hvec hw₂.adj_uw
    · have hpeq : p w₁ = p w₂ := by
        rw [h12] at hvec
        have hsub : (t₂ : ℂ) * (p w₁ - p w₂) = 0 := by linear_combination hvec
        exact sub_eq_zero.mp
          ((mul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr hw₂.pos_area.ne'))
      exact hne (hp_inj hpeq)
    · exact hseg_contra hw₂.pos_area hw₁.pos_area h12 hvec.symm hw₁.adj_uw
  · exact hlt_contra hw₁ hw₂ hne hgt

/-- No neighbor `v'` of `u` can lie strictly inside the sector between `(u, v)` and the left
empty-triangle edge `(u, w)`. -/
public theorem no_neighbor_between_of_leftTri (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v w v' : V} (hw : IsLeftEmptyTri (zpos D.pos) H u v w)
    (hadj : H.Adj u v')
    (h1 : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos v' - zpos D.pos u))
    (h2 : 0 < zcross (zpos D.pos v' - zpos D.pos u) (zpos D.pos w - zpos D.pos u)) :
    False := by
  let p := zpos D.pos
  have hv'u : v' ≠ u := hadj.ne'
  have hv'v : v' ≠ v := fun h => by
    rw [h, zcross_self] at h1
    linarith only [h1]
  have hv'w : v' ≠ w := fun h => by
    rw [h, zcross_self] at h2
    linarith only [h2]
  have hnot_tri : p v' ∉ closedTri (p u) (p v) (p w) := hw.empty v' hv'u hv'v hv'w
  have hbC : 0 < baryC (p u) (p v) (p w) (p v') :=
    (mul_pos_iff_of_pos_right hw.pos_area).mp
      ((baryC_mul (p u) (p v) (p w) (p v') hw.pos_area.ne').symm ▸ h1)
  have hbB : 0 < baryB (p u) (p v) (p w) (p v') := by
    refine (mul_pos_iff_of_pos_right hw.pos_area).mp ?_
    rw [baryB_mul (p u) (p v) (p w) (p v') hw.pos_area.ne']
    have hrot : zcross (p u - p w) (p v' - p w) = zcross (p v' - p u) (p w - p u) := by
      simp only [zcross, Complex.sub_re, Complex.sub_im]
      ring
    linarith only [h2, hrot]
  have hbA : baryA (p u) (p v) (p w) (p v') < 0 := by
    by_contra hge
    exact hnot_tri ((mem_closedTri_iff_bary hw.pos_area).mpr ⟨not_lt.mp hge, hbB.le, hbC.le⟩)
  have hsum_gt : 1 < baryB (p u) (p v) (p w) (p v') + baryC (p u) (p v) (p w) (p v') := by
    dsimp only [baryA] at hbA
    linarith only [hbA]
  have hden : 0 < baryB (p u) (p v) (p w) (p v') + baryC (p u) (p v) (p w) (p v') := by
    linarith only [hsum_gt]
  let t := 1 / (baryB (p u) (p v) (p w) (p v') + baryC (p u) (p v) (p w) (p v'))
  let s := baryC (p u) (p v) (p w) (p v') /
    (baryB (p u) (p v) (p w) (p v') + baryC (p u) (p v) (p w) (p v'))
  have hrep := bary_repr hw.pos_area.ne' (p v')
  have hq_eq : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p v' =
      ((1 - s : ℝ) : ℂ) * p v + (s : ℂ) * p w := by
    nth_rw 1 [hrep]
    dsimp only [t, s, baryA]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.re_ofReal_mul]
      field_simp [hden.ne']
      ring
    · simp only [Complex.add_im, Complex.im_ofReal_mul]
      field_simp [hden.ne']
      ring
  have hqu : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p v' ∈ openSegC (p u) (p v') :=
    ⟨t, div_pos zero_lt_one hden, (div_lt_one hden).mpr hsum_gt, rfl⟩
  have hqv : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p v' ∈ openSegC (p v) (p w) :=
    ⟨s, div_pos hbC hden, (div_lt_one hden).mpr (by linarith), hq_eq⟩
  have huv_ne : u ≠ v := fun h => by
    rw [h, sub_self, zcross_zero_left] at h1
    linarith only [h1]
  have hsne : s(u, v') ≠ s(v, w) := by
    simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
    exact ⟨fun h _ => huv_ne h, fun h _ => hw.adj_uw.ne h⟩
  rw [mem_openSegC_iff_openSegment] at hqu hqv
  exact Set.disjoint_left.mp (hdisj u v' v w hadj hw.adj_vw hsne) hqu hqv

end LeftEmptyTriangle

end Cslib.Incidence.PlanarEuler
