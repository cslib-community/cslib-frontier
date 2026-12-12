/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.Barycentric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unoriented Triangles, Visibility Descent, and Unblocked Midpoint Rays

Internal ray-visibility machinery for the planar straight-line Euler bound in
`CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter`: defines orientation-free
closed triangles (`triSet`), proves sub-triangle exclusion and midpoint splitting, and runs a
finite-vertex visibility descent from the midpoint of an edge to construct a vertex strictly in the
left half-plane whose segment from the midpoint crosses neither vertices nor edges
(`exists_unblocked_ray_from_mid`).

## Main definitions

* `Cslib.Incidence.PlanarEuler.triSet`: closed triangle `a, b, c` normalized to positive
  orientation.

## Main results

* `Cslib.Incidence.PlanarEuler.exists_unblocked_ray_from_mid`: given an edge `(u, v)` and any
  vertex strictly to its left, there is a vertex `w` strictly to the left whose open segment from
  `midC (p u) (p v)` avoids all vertices and graph edges.
* `Cslib.Incidence.PlanarEuler.triSet_split_mid`: splitting a triangle along the median from `w` to
  the midpoint of `(u, v)` covers `triSet u v w`.
* `Cslib.Incidence.PlanarEuler.tri_strict_inter_vertex_mem`: an edge meeting the strict interior of
  a triangle without crossing sides `ab` or `bc` has an endpoint in `closedTri a b c \ {a, b, c}`.
* `Cslib.Incidence.PlanarEuler.tri_boundary_ac_no_cross`: an edge cannot cross side `ac` of an
  empty triangle without crossing sides `ab` or `bc`.

## Implementation notes

* The visibility descent (`exists_unblocked_ray_in_tri`) inducts on the number of vertices inside
  the current wedge `triSet m r (p a)`, maintaining an unobstructed prefix `openSegC m r` and
  shrinking the wedge strictly at every blocking edge.
-/

namespace Cslib.Incidence.PlanarEuler

/-! ### Unoriented triangles (`triSet`) and sub-triangle exclusion -/

/-- Closed triangle on `a, b, c : ℂ`, automatically oriented positively. -/
@[expose] public noncomputable def triSet (a b c : ℂ) : Set ℂ :=
  if 0 ≤ zcross (b - a) (c - a) then closedTri a b c else closedTri a c b

private theorem a_mem_triSet {a b c : ℂ} : a ∈ triSet a b c := by
  dsimp only [triSet]
  split_ifs with h
  · exact left_mem_closedTri h
  · have h' : 0 ≤ zcross (c - a) (b - a) := by
      rw [zcross_antisymm]
      linarith only [not_le.mp h]
    exact left_mem_closedTri h'

private theorem c_mem_triSet {a b c : ℂ} : c ∈ triSet a b c := by
  dsimp only [triSet]
  split_ifs with h
  · exact right_mem_closedTri h
  · have h' : 0 ≤ zcross (c - a) (b - a) := by
      rw [zcross_antisymm]
      linarith only [not_le.mp h]
    exact mid_mem_closedTri h'

private theorem triSet_convex {a b c x y : ℂ} (hx : x ∈ triSet a b c) (hy : y ∈ triSet a b c)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y ∈ triSet a b c := by
  dsimp only [triSet] at hx hy ⊢
  by_cases h : 0 ≤ zcross (b - a) (c - a)
  · rw [ite_eq_left h] at hx hy ⊢
    exact closedTri_convex hx hy ht0 ht1
  · rw [ite_eq_right h] at hx hy ⊢
    exact closedTri_convex hx hy ht0 ht1

/-- Any nondegenerate sub-triangle with vertices in `triSet a b c` is contained in
`triSet a b c`. -/
public theorem triSet_subset_of_vertices {a b c x y z : ℂ} (hΔ : zcross (y - x) (z - x) ≠ 0)
    (hx : x ∈ triSet a b c) (hy : y ∈ triSet a b c) (hz : z ∈ triSet a b c) :
    triSet x y z ⊆ triSet a b c := by
  have sub_tri : ∀ {u v : ℂ}, 0 < zcross (u - x) (v - x) →
      u ∈ triSet a b c → v ∈ triSet a b c → closedTri x u v ⊆ triSet a b c := by
    intro u v huv hu hv
    dsimp only [triSet] at hx hu hv ⊢
    by_cases h1 : 0 ≤ zcross (b - a) (c - a)
    · rw [ite_eq_left h1] at hx hu hv ⊢
      exact closedTri_subset_of_vertices huv hx hu hv
    · rw [ite_eq_right h1] at hx hu hv ⊢
      exact closedTri_subset_of_vertices huv hx hu hv
  dsimp only [triSet]
  by_cases h2 : 0 ≤ zcross (y - x) (z - x)
  · rw [ite_eq_left h2]
    exact sub_tri (lt_of_le_of_ne h2 hΔ.symm) hy hz
  · rw [ite_eq_right h2]
    have h2' : 0 < zcross (z - x) (y - x) := by
      rw [zcross_antisymm]
      linarith only [not_le.mp h2]
    exact sub_tri h2' hz hy

/-- Swapping `b` and `c` leaves a nondegenerate `triSet a b c` unchanged. -/
public theorem triSet_swap_bc {a b c : ℂ} (h : zcross (b - a) (c - a) ≠ 0) :
    triSet a c b = triSet a b c := by
  dsimp only [triSet]
  have hneg : zcross (c - a) (b - a) = -zcross (b - a) (c - a) := zcross_antisymm _ _
  by_cases h1 : 0 ≤ zcross (b - a) (c - a)
  · have h2 : ¬ 0 ≤ zcross (c - a) (b - a) := by
      have hpos := lt_of_le_of_ne h1 h.symm
      linarith only [hneg, hpos]
    rw [ite_eq_right h2, ite_eq_left h1]
  · have h2 : 0 ≤ zcross (c - a) (b - a) := by linarith only [hneg, not_le.mp h1]
    rw [ite_eq_left h2, ite_eq_right h1]

/-- If `x, y ∈ triSet a b c` are distinct from `c`, then `c ∉ triSet a x y`. -/
public theorem not_c_mem_triSet_of_sub {a b c x y : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0)
    (hxy : zcross (x - a) (y - a) ≠ 0)
    (hx : x ∈ triSet a b c) (hy : y ∈ triSet a b c) (hxc : x ≠ c) (hyc : y ≠ c) :
    c ∉ triSet a x y := by
  have lt1_of_triSet : ∀ {p : ℂ}, p ∈ triSet a b c → p ≠ c → baryC a b c p < 1 := by
    intro p hp hpc
    dsimp only [triSet] at hp
    by_cases h1 : 0 ≤ zcross (b - a) (c - a)
    · rw [ite_eq_left h1] at hp
      have hpos := lt_of_le_of_ne h1 hΔ.symm
      obtain ⟨hA, hB, _⟩ := (mem_closedTri_iff_bary hpos).mp hp
      dsimp only [baryA] at hA
      refine lt_of_le_of_ne (by linarith only [hA, hB]) fun heq => by
        have hA0 : baryA a b c p = 0 := by
          dsimp only [baryA]
          linarith only [hA, hB, heq]
        exact hpc (bary_eq_c hΔ hA0 (by linarith only [hA, hB, heq]))
    · rw [ite_eq_right h1] at hp
      have hpos : 0 < zcross (c - a) (b - a) := by
        rw [zcross_antisymm]
        linarith only [not_le.mp h1]
      obtain ⟨hA, _, hC⟩ := (mem_closedTri_iff_bary hpos).mp hp
      dsimp only [baryA] at hA
      have heq_bc : baryB a c b p = baryC a b c p := by
        dsimp only [baryB, baryC]
        rw [zcross_antisymm (b - a) (p - a), zcross_antisymm (b - a) (c - a)]
        exact neg_div_neg_eq _ _
      refine lt_of_le_of_ne (by linarith only [hA, hC, heq_bc]) fun heq => by
        have hA0 : baryA a c b p = 0 := by
          dsimp only [baryA]
          linarith only [hA, hC, heq_bc, heq]
        exact hpc (bary_eq_b hpos.ne' hA0 (by linarith only [hA, hC, heq_bc, heq]))
  have hxlt := lt1_of_triSet hx hxc
  have hylt := lt1_of_triSet hy hyc
  have sub_xy : ∀ {x' y' : ℂ}, 0 < zcross (x' - a) (y' - a) →
      baryC a b c x' < 1 → baryC a b c y' < 1 → c ∈ closedTri a x' y' → False := by
    intro x' y' hxypos hx'lt hy'lt hc'
    obtain ⟨hA, hB, hC⟩ := (mem_closedTri_iff_bary hxypos).mp hc'
    have hnum : zcross (b - a) (c - a) = baryB a x' y' c * zcross (b - a) (x' - a) +
        baryC a x' y' c * zcross (b - a) (y' - a) := by
      have hsub : c - a = (baryB a x' y' c : ℂ) * (x' - a) +
          (baryC a x' y' c : ℂ) * (y' - a) := by
        have hsum : baryA a x' y' c = 1 - baryB a x' y' c - baryC a x' y' c := rfl
        have hrep := bary_repr hxypos.ne' c
        conv_lhs => rw [hrep, hsum]
        push_cast
        ring
      conv_lhs => rw [hsub]
      rw [zcross_add_right, zcross_real_mul_right, zcross_real_mul_right]
    have hlin : baryC a b c c = baryB a x' y' c * baryC a b c x' +
        baryC a x' y' c * baryC a b c y' := by
      have baryC_eq : ∀ q : ℂ,
          baryC a b c q = zcross (b - a) (q - a) / zcross (b - a) (c - a) := fun _ => rfl
      rw [baryC_eq c]
      conv_lhs =>
        arg 1
        rw [hnum]
      rw [baryC_eq x', baryC_eq y']
      ring
    rw [baryC_self_c hΔ] at hlin
    have hsum : baryA a x' y' c + baryB a x' y' c + baryC a x' y' c = 1 := by
      dsimp only [baryA]
      ring
    rcases eq_or_lt_of_le hB with hB0 | hBpos
    · rcases eq_or_lt_of_le hC with hC0 | hCpos
      · rw [← hB0, ← hC0, zero_mul, zero_mul, add_zero] at hlin
        linarith only [hlin]
      · have h1 := mul_lt_mul_of_pos_left hy'lt hCpos
        rw [mul_one] at h1
        rw [← hB0, zero_mul, zero_add] at hlin
        linarith only [h1, hlin, hsum, hA, hB0]
    · have h1 := mul_lt_mul_of_pos_left hx'lt hBpos
      have h2 := mul_le_mul_of_nonneg_left hy'lt.le hC
      rw [mul_one] at h1 h2
      linarith only [h1, h2, hlin, hsum, hA]
  intro hc
  dsimp only [triSet] at hc
  by_cases h2 : 0 ≤ zcross (x - a) (y - a)
  · rw [ite_eq_left h2] at hc
    exact sub_xy (lt_of_le_of_ne h2 hxy.symm) hxlt hylt hc
  · rw [ite_eq_right h2] at hc
    have h2' : 0 < zcross (y - a) (x - a) := by
      rw [zcross_antisymm]
      linarith only [not_le.mp h2]
    exact sub_xy h2' hylt hxlt hc

/-- If `r ∈ openSegC a z` and `(a, r, c)` is nondegenerate, then `z ∉ triSet a r c`. -/
public theorem not_z_mem_triSet_of_subseg {a r c z : ℂ} (hrc : zcross (r - a) (c - a) ≠ 0)
    (hr : r ∈ openSegC a z) : z ∉ triSet a r c := by
  rcases hr with ⟨t, ht0, ht1, hr_eq⟩
  have hzc_eq : zcross (c - r) (z - r) = -((1 - t) / t) * zcross (r - a) (c - a) := by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hz1 : z - r = (((1 - t) / t : ℝ) : ℂ) * (r - a) := by
      apply mul_left_cancel₀ htC
      rw [hr_eq]
      push_cast
      field_simp [htC]
      ring
    have hc1 : c - r = (c - a) - (r - a) := by ring
    rw [hz1, hc1, zcross_real_mul_right]
    simp only [zcross, Complex.sub_re, Complex.sub_im]
    ring
  intro hz
  dsimp only [triSet] at hz
  have hfac : 0 < (1 - t) / t := div_pos (sub_pos.mpr ht1) ht0
  by_cases hpos : 0 ≤ zcross (r - a) (c - a)
  · rw [ite_eq_left hpos] at hz
    have hpos' : 0 < zcross (r - a) (c - a) := lt_of_le_of_ne hpos hrc.symm
    obtain ⟨_, hle, _⟩ := hz
    rw [hzc_eq] at hle
    nlinarith only [hfac, hpos', hle]
  · rw [ite_eq_right hpos] at hz
    have hneg' : zcross (r - a) (c - a) < 0 := lt_of_not_ge hpos
    obtain ⟨_, hle, _⟩ := hz
    rw [zcross_sub_swap, hzc_eq] at hle
    nlinarith only [hfac, hneg', hle]

private theorem triSet_cross_endpoints {a b c x y q z : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0)
    (hxy : x ≠ y)
    (hz : z ∈ triSet a b c) (hza : z ≠ a) (hzb : z ≠ b) (hz_not_ab : z ∉ openSegC a b)
    (hqaz : q ∈ openSegC a z) (hqxy : q ∈ openSegC x y)
    (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (ha_not : a ∉ openSegC x y) (hb_not : b ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hx_not : x ∉ triSet a b c \ {a, b, c})
    (hy_not : y ∉ triSet a b c \ {a, b, c})
    (hxb : x ≠ b) (hyb : y ≠ b) :
    x = a ∨ y = a ∨ x = c ∨ y = c := by
  have hseg_bary : ∀ {a' b' c' v : ℂ}, 0 < zcross (b' - a') (c' - a') →
      z ∈ closedTri a' b' c' → q ∈ openSegC v z →
      ((v = a' ∧ 0 < baryC a' b' c' z) ∨ (v = c' ∧ 0 < baryA a' b' c' z)) →
      q ∈ closedTri a' b' c' ∧ 0 < baryA a' b' c' q ∧ 0 < baryC a' b' c' q := by
    rintro a' b' c' v hpos hz' ⟨t, ht0, ht1, hq_eq⟩ hvc
    obtain ⟨hzA, hzB, hzC⟩ := (mem_closedTri_iff_bary hpos).mp hz'
    have hlin_pos : ∀ {u w : ℝ}, (u = 1 ∧ 0 ≤ w) ∨ (u = 0 ∧ 0 < w) → 0 < (1 - t) * u + t * w := by
      rintro u w (⟨rfl, hw⟩ | ⟨rfl, hw⟩)
      · rw [mul_one]
        exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht1) (mul_nonneg ht0.le hw)
      · rw [mul_zero, zero_add]
        exact mul_pos ht0 hw
    have hqA : 0 < baryA a' b' c' q := by
      rw [hq_eq, baryA_combo]
      exact hlin_pos (match hvc with
        | Or.inl ⟨rfl, _⟩ => Or.inl ⟨baryA_self_a, hzA⟩
        | Or.inr ⟨rfl, hzA_pos⟩ => Or.inr ⟨baryA_self_c hpos.ne', hzA_pos⟩)
    have hqB : 0 ≤ baryB a' b' c' q := by
      have hvB : baryB a' b' c' v = 0 := match hvc with
        | Or.inl ⟨rfl, _⟩ => baryB_self_a
        | Or.inr ⟨rfl, _⟩ => baryB_self_c
      rw [hq_eq, baryB_combo, hvB, mul_zero, zero_add]
      exact mul_nonneg ht0.le hzB
    have hqC : 0 < baryC a' b' c' q := by
      rw [hq_eq, baryC_combo]
      exact hlin_pos (match hvc with
        | Or.inl ⟨rfl, hzC_pos⟩ => Or.inr ⟨baryC_self_a, hzC_pos⟩
        | Or.inr ⟨rfl, _⟩ => Or.inl ⟨baryC_self_c hpos.ne', hzC⟩)
    exact ⟨(mem_closedTri_iff_bary hpos).mpr ⟨hqA.le, hqB, hqC.le⟩, hqA, hqC⟩
  dsimp only [triSet] at hz hx_not hy_not
  split_ifs at hz hx_not hy_not with hpos
  · have hpos' := lt_of_le_of_ne hpos hΔ.symm
    have hzC_pos := baryC_pos_of_not_edge_ab hpos' hz hza hzb hz_not_ab
    obtain ⟨hq_tri, hqA, hqC⟩ := hseg_bary hpos' hz hqaz (Or.inl ⟨rfl, hzC_pos⟩)
    exact tri_cross_endpoints hpos' hxy hdisjAB hdisjBC ha_not hb_not hc_not
      hx_not hy_not hxb hyb hq_tri hqA hqC hqxy
  · have hpos_cba : 0 < zcross (b - c) (a - c) := by
      rw [zcross_tri_rot, zcross_antisymm]
      linarith only [not_le.mp hpos]
    have htri_eq : closedTri a c b = closedTri c b a := closedTri_rot_eq a c b
    rw [htri_eq] at hz hx_not hy_not
    have hzA_pos := baryA_pos_of_not_edge_bc hpos_cba hz hzb hza (openSegC_symm a b ▸ hz_not_ab)
    obtain ⟨hq_tri, hqA, hqC⟩ := hseg_bary hpos_cba hz hqaz (Or.inr ⟨rfl, hzA_pos⟩)
    have hnot_swap : ∀ {w : ℂ}, w ∉ closedTri c b a \ {a, b, c} →
        w ∉ closedTri c b a \ {c, b, a} := fun hw ⟨h1, h2⟩ => hw ⟨h1, by
      rintro (rfl | rfl | rfl)
      · exact h2 (Or.inr (Or.inr rfl))
      · exact h2 (Or.inr (Or.inl rfl))
      · exact h2 (Or.inl rfl)⟩
    rcases tri_cross_endpoints hpos_cba hxy
        (openSegC_symm c b ▸ hdisjBC) (openSegC_symm b a ▸ hdisjAB)
        hc_not hb_not ha_not (hnot_swap hx_not) (hnot_swap hy_not) hxb hyb hq_tri hqA hqC hqxy
      with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private theorem leftHalf_of_mem_triSet {u v : ℂ} {m r a q : ℂ}
    (hm : m = midC u v) (hΔ : zcross (r - m) (a - m) ≠ 0)
    (hr : 0 < zcross (v - u) (r - u)) (ha : 0 < zcross (v - u) (a - u))
    (hq : q ∈ triSet m r a) (hqm : q ≠ m) :
    0 < zcross (v - u) (q - u) := by
  have hm0 : zcross (v - u) (m - u) = 0 := by
    rw [hm]
    exact zcross_mid_zero u v
  have sub_pos : ∀ {b' c' : ℂ}, 0 < zcross (b' - m) (c' - m) →
      0 < zcross (v - u) (b' - u) → 0 < zcross (v - u) (c' - u) →
      q ∈ closedTri m b' c' → 0 < zcross (v - u) (q - u) := by
    intro b' c' hpos hb' hc' hqc
    obtain ⟨_, hB, hC⟩ := (mem_closedTri_iff_bary hpos).mp hqc
    have hsplit : q - u = (baryA m b' c' q : ℂ) * (m - u) +
        (baryB m b' c' q : ℂ) * (b' - u) + (baryC m b' c' q : ℂ) * (c' - u) := by
      have hrep := bary_repr hpos.ne' q
      nth_rw 1 [hrep]
      dsimp only [baryA]
      push_cast
      ring
    have hz : zcross (v - u) (q - u) = baryB m b' c' q * zcross (v - u) (b' - u) +
        baryC m b' c' q * zcross (v - u) (c' - u) := by
      rw [hsplit, zcross_add_right, zcross_add_right, zcross_real_mul_right,
        zcross_real_mul_right, zcross_real_mul_right, hm0, mul_zero, zero_add]
    rw [hz]
    rcases eq_or_lt_of_le hB with hB0 | hBpos
    · rcases eq_or_lt_of_le hC with hC0 | hCpos
      · exact False.elim (hqm (bary_eq_a hpos.ne' hB0.symm hC0.symm))
      · rw [← hB0, zero_mul, zero_add]
        exact mul_pos hCpos hc'
    · exact add_pos_of_pos_of_nonneg (mul_pos hBpos hb') (mul_nonneg hC hc'.le)
  dsimp only [triSet] at hq
  split_ifs at hq with hpos
  · exact sub_pos (lt_of_le_of_ne hpos hΔ.symm) hr ha hq
  · have hpos' : 0 < zcross (a - m) (r - m) := by
      rw [zcross_antisymm]
      linarith only [not_le.mp hpos]
    exact sub_pos hpos' ha hr hq

private theorem zcross_seg_collinear {m a b q : ℂ}
    (hqma : q ∈ openSegC m a) (hqab : q ∈ openSegC a b) :
    zcross (a - m) (b - m) = 0 := by
  rcases hqma with ⟨t, _, _, hteq⟩
  rcases hqab with ⟨s, hs0, _, hseq⟩
  have hdiff : ((1 - t : ℝ) : ℂ) * (m - a) = (s : ℂ) * (b - a) := by
    have h1 : q - a = ((1 - t : ℝ) : ℂ) * (m - a) := by
      rw [hteq]
      push_cast
      ring
    have h2 : q - a = (s : ℂ) * (b - a) := by
      rw [hseq]
      push_cast
      ring
    exact h1.symm.trans h2
  have hz0 : s * zcross (a - m) (b - a) = 0 := by
    have hcon := congrArg (zcross (a - m)) hdiff
    have hma : m - a = -(a - m) := by ring
    rw [zcross_real_mul_right, zcross_real_mul_right, hma, zcross_neg_right, zcross_self, neg_zero,
      mul_zero] at hcon
    exact hcon.symm
  have hba : zcross (a - m) (b - a) = 0 := (mul_eq_zero.mp hz0).resolve_left hs0.ne'
  have hbm : b - m = (b - a) + (a - m) := by ring
  rw [hbm, zcross_add_right, hba, zcross_self, add_zero]

/-! ### Disjoint-edge ray helpers and visibility descent -/

section DisjointEdges

variable {V : Type*} {H : SimpleGraph V}

/-- Complex-segment form of `HasDisjointEdges`. -/
public theorem openSegC_disjoint_of_adj (D : StraightLineDrawing V H) (hdisj : HasDisjointEdges D)
    {c₁ d₁ c₂ d₂ : V} (h1 : H.Adj c₁ d₁) (h2 : H.Adj c₂ d₂) (hne : s(c₁, d₁) ≠ s(c₂, d₂)) :
    Disjoint (openSegC (zpos D.pos c₁) (zpos D.pos d₁))
      (openSegC (zpos D.pos c₂) (zpos D.pos d₂)) := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  rintro q ⟨hq1, hq2⟩
  rw [mem_openSegC_iff_openSegment] at hq1 hq2
  exact Set.disjoint_left.mp (hdisj c₁ d₁ c₂ d₂ h1 h2 hne) hq1 hq2

/-- Every edge distinct from `(u, v)` is disjoint from either half-edge `(u, midC)` or
`(v, midC)`. -/
public theorem openSegC_disjoint_mid_side (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v a' c d : V} (huv : H.Adj u v) (ha' : a' = u ∨ a' = v)
    (hcd : H.Adj c d) (hsne : s(c, d) ≠ s(u, v)) :
    Disjoint (openSegC (zpos D.pos c) (zpos D.pos d))
      (openSegC (zpos D.pos a') (midC (zpos D.pos u) (zpos D.pos v))) := by
  have hm_seg := midC_mem_openSegC (zpos D.pos u) (zpos D.pos v)
  rcases ha' with ha'u | ha'v
  · rw [ha'u]
    exact (openSegC_disjoint_of_adj D hdisj hcd huv hsne).mono_right (openSegC_left_sub hm_seg)
  · rw [ha'v]
    have hm_seg' : midC (zpos D.pos u) (zpos D.pos v) ∈
        openSegC (zpos D.pos v) (zpos D.pos u) :=
      openSegC_symm (zpos D.pos u) (zpos D.pos v) ▸ hm_seg
    exact (openSegC_symm (zpos D.pos u) (zpos D.pos v) ▸
      openSegC_disjoint_of_adj D hdisj hcd huv hsne).mono_right (openSegC_left_sub hm_seg')

/-- If a ray from `m ∈ openSegC (p u) (p v)` into the strict left half-plane meets an edge `(c, d)`,
then `m` cannot lie on `openSegC (p c) (p d)`. -/
public theorem notMem_openSegC_of_mid_ray (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v c d : V} {m b : ℂ} (huv : H.Adj u v)
    (hm_seg : m ∈ openSegC (zpos D.pos u) (zpos D.pos v))
    (hb : 0 < zcross (zpos D.pos v - zpos D.pos u) (b - zpos D.pos u))
    (hcd : H.Adj c d) (hnd : ¬ Disjoint (openSegC m b) (openSegC (zpos D.pos c) (zpos D.pos d))) :
    m ∉ openSegC (zpos D.pos c) (zpos D.pos d) := by
  let p := zpos D.pos
  have hm0 : zcross (p v - p u) (m - p u) = 0 := zcross_of_mem_openSegC hm_seg
  intro hmcd
  have hsne : s(c, d) ≠ s(u, v) := by
    intro heq
    rcases Set.not_disjoint_iff.mp hnd with ⟨q, hqmb, hqcd⟩
    have hquv : q ∈ openSegC (p u) (p v) := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hqcd
      · rwa [openSegC_symm]
    have hz0 : zcross (p v - p u) (q - p u) = 0 := zcross_of_mem_openSegC hquv
    rcases hqmb with ⟨t, ht0, _, rfl⟩
    rw [zcross_sub_combo, hm0, mul_zero, zero_add] at hz0
    exact (mul_pos ht0 hb).ne' hz0
  exact Set.disjoint_left.mp (openSegC_disjoint_of_adj D hdisj hcd huv hsne) hmcd hm_seg

/-- An edge `(c, d)` crossing a vertex-free segment `openSegC m q` at `r` cannot be collinear with
`m` and `r`, so `zcross (r - m) (p a - m) ≠ 0` for either endpoint `a ∈ {c, d}`. -/
public theorem zcross_sub_edge_endpoint_ne_zero (D : StraightLineDrawing V H) {m q r : ℂ}
    {a c d : V} (hcd : H.Adj c d) (ha : a = c ∨ a = d) (hmq : m ≠ q) (hrmq : r ∈ openSegC m q)
    (hrcd : r ∈ openSegC (zpos D.pos c) (zpos D.pos d))
    (hm_not_v : ∀ x : V, m ≠ zpos D.pos x)
    (hno_v : ∀ x : V, zpos D.pos x ∉ openSegC m q)
    (hm_not_edge : m ∉ openSegC (zpos D.pos c) (zpos D.pos d))
    (hq_not_edge : q ∉ openSegC (zpos D.pos c) (zpos D.pos d)) :
    zcross (r - m) (zpos D.pos a - m) ≠ 0 := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  intro hz0
  have hfa : zcross (q - m) (p a - m) = 0 := by
    rcases hrmq with ⟨t, ht0, _, hreq⟩
    have hsub : r - m = (t : ℂ) * (q - m) := by
      rw [hreq]
      push_cast
      ring
    rw [hsub, zcross_real_mul_left] at hz0
    exact (mul_eq_zero.mp hz0).resolve_left ht0.ne'
  have hother : ∀ {a' b' : V}, r ∈ openSegC (p a') (p b') →
      zcross (q - m) (p a' - m) = 0 → zcross (q - m) (p b' - m) = 0 := by
    intro a' b' hrab hza
    rcases hrab with ⟨s, hs0, _, hrs⟩
    have hz_r : zcross (q - m) (r - m) = 0 := zcross_of_mem_openSegC hrmq
    have hdiff : r - m = ((1 - s : ℝ) : ℂ) * (p a' - m) + (s : ℂ) * (p b' - m) := by
      rw [hrs]
      push_cast
      ring
    rw [hdiff, zcross_combo, hza, mul_zero, zero_add] at hz_r
    exact (mul_eq_zero.mp hz_r).resolve_left hs0.ne'
  have ⟨hc_col, hd_col⟩ : zcross (q - m) (p c - m) = 0 ∧ zcross (q - m) (p d - m) = 0 := by
    rcases ha with rfl | rfl
    · exact ⟨hfa, hother hrcd hfa⟩
    · refine ⟨hother ?_ hfa, hfa⟩
      rw [openSegC_symm]
      exact hrcd
  have hne_pair : ¬ ((m = p c ∧ q = p d) ∨ (m = p d ∧ q = p c)) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hm_not_v c h
    · exact hm_not_v d h
  rcases mem_openSegC_or_of_collinear_inter hmq (fun h => hcd.ne (hp_inj h))
      hne_pair hc_col hd_col ⟨r, hrmq, hrcd⟩ with h | h | h | h
  · exact hno_v c h
  · exact hno_v d h
  · exact hm_not_edge h
  · exact hq_not_edge h

private theorem openSegC_disjoint_edge_of_mem_triSet {m r a xa ya w : ℂ}
    (hra : a = xa ∨ a = ya) (hr_seg : r ∈ openSegC xa ya)
    (hnoncol : zcross (r - m) (a - m) ≠ 0) (hw : w ∈ triSet m r a) :
    Disjoint (openSegC m w) (openSegC xa ya) := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  rintro q ⟨⟨t, ht0, ht1, hq_eq⟩, hqe⟩
  have hc0 : zcross (a - r) (q - r) = 0 := by
    rcases hr_seg with ⟨tr, _, _, hr_eq⟩
    rcases hqe with ⟨tq, _, _, hq_eq'⟩
    have hqr : q - r = ((tq - tr : ℝ) : ℂ) * (ya - xa) := by
      rw [hq_eq', hr_eq]
      push_cast
      ring
    rcases hra with rfl | rfl
    · have har : a - r = ((-tr : ℝ) : ℂ) * (ya - a) := by
        rw [hr_eq]
        push_cast
        ring
      rw [har, hqr, zcross_real_mul_left, zcross_real_mul_right, zcross_self, mul_zero, mul_zero]
    · have har : a - r = ((1 - tr : ℝ) : ℂ) * (a - xa) := by
        rw [hr_eq]
        push_cast
        ring
      rw [har, hqr, zcross_real_mul_left, zcross_real_mul_right, zcross_self, mul_zero, mul_zero]
  have hzm : zcross (a - r) (m - r) = zcross (r - m) (a - m) := zcross_tri_rot m r a
  have hzq : zcross (a - r) (q - r) =
      (1 - t) * zcross (a - r) (m - r) + t * zcross (a - r) (w - r) :=
    hq_eq ▸ zcross_sub_combo r (a - r) m w t
  dsimp only [triSet] at hw
  split_ifs at hw with hpos
  · have hpos' : 0 < zcross (a - r) (m - r) := hzm ▸ lt_of_le_of_ne hpos hnoncol.symm
    obtain ⟨_, hw2, _⟩ := hw
    nlinarith only [hc0, hzq, ht0, ht1, hpos', hw2]
  · have hneg' : zcross (a - r) (m - r) < 0 := hzm ▸ lt_of_not_ge hpos
    obtain ⟨_, hw2, _⟩ := hw
    have hw0 : zcross (a - r) (w - r) ≤ 0 := by
      rw [zcross_sub_swap r a w] at hw2
      linarith only [hw2]
    nlinarith only [hc0, hzq, ht0, ht1, hneg', hw0]

private theorem mem_openSegC_of_zcross_zero_mem_triSet {m r a q : ℂ}
    (hnoncol : zcross (r - m) (a - m) ≠ 0) (hq : q ∈ triSet m r a)
    (hqm : q ≠ m) (hqa : q ≠ a) (hcol : zcross (a - m) (q - m) = 0) :
    q ∈ openSegC m a := by
  dsimp only [triSet] at hq
  split_ifs at hq with hpos
  · have hpos' := lt_of_le_of_ne hpos hnoncol.symm
    obtain ⟨hA, _, hC⟩ := (mem_closedTri_iff_bary hpos').mp hq
    have hB0 : baryB m r a q = 0 := by
      dsimp only [baryB]
      rw [zcross_antisymm, hcol, neg_zero, zero_div]
    exact mem_openSegC_ac_of_bary_pos hpos' hB0
      (lt_of_le_of_ne hA fun hA0 => hqa (bary_eq_c hpos'.ne' hA0.symm hB0))
      (lt_of_le_of_ne hC fun hC0 => hqm (bary_eq_a hpos'.ne' hB0 hC0.symm))
  · have hpos' : 0 < zcross (a - m) (r - m) := by
      rw [zcross_antisymm]
      linarith only [not_le.mp hpos]
    obtain ⟨hA, hB, _⟩ := (mem_closedTri_iff_bary hpos').mp hq
    have hC0 : baryC m a r q = 0 := by
      dsimp only [baryC]
      rw [hcol, zero_div]
    exact mem_openSegC_ab_of_bary_pos hpos' hC0
      (lt_of_le_of_ne hA fun hA0 => hqa (bary_eq_b hpos'.ne' hA0.symm hC0))
      (lt_of_le_of_ne hB fun hB0 => hqm (bary_eq_a hpos'.ne' hB0.symm hC0))

private theorem exists_endpoint_on_side_ma {m a c d q : ℂ}
    (hma : m ≠ a) (hcd : c ≠ d) (ha_end : a = c ∨ a = d)
    (hm_ne_c : m ≠ c) (hm_ne_d : m ≠ d)
    (hm_nc : m ∉ openSegC c d) (ha_nc : a ∉ openSegC c d)
    (hqma : q ∈ openSegC m a) (hqcd : q ∈ openSegC c d) :
    c ∈ openSegC m a ∨ d ∈ openSegC m a := by
  have ⟨hc_col, hd_col⟩ : zcross (a - m) (c - m) = 0 ∧ zcross (a - m) (d - m) = 0 := by
    rcases ha_end with rfl | rfl
    · exact ⟨zcross_self _, zcross_seg_collinear hqma hqcd⟩
    · exact ⟨zcross_seg_collinear hqma (openSegC_symm c a ▸ hqcd), zcross_self _⟩
  have hne_pair : ¬ ((m = c ∧ a = d) ∨ (m = d ∧ a = c)) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hm_ne_c h
    · exact hm_ne_d h
  rcases mem_openSegC_or_of_collinear_inter hma hcd hne_pair hc_col hd_col ⟨q, hqma, hqcd⟩
      with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (hm_nc h).elim
  · exact (ha_nc h).elim

private theorem openSegC_sub_of_endpoint {r a x y : ℂ} (ha : a = x ∨ a = y)
    (hr : r ∈ openSegC x y) : openSegC r a ⊆ openSegC x y := by
  rcases ha with rfl | rfl
  · rw [openSegC_symm]
    exact openSegC_left_sub hr
  · rw [openSegC_symm x a, openSegC_symm r a]
    exact openSegC_left_sub (openSegC_symm x a ▸ hr)

private theorem triSet_crossing_edge_hits_a (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v a xa ya w c d : V} {r q : ℂ}
    (huv : H.Adj u v) (hxa : H.Adj xa ya) (hra : a = xa ∨ a = ya)
    (hr_seg : r ∈ openSegC (zpos D.pos xa) (zpos D.pos ya))
    (hnoncol : zcross (r - midC (zpos D.pos u) (zpos D.pos v))
      (zpos D.pos a - midC (zpos D.pos u) (zpos D.pos v)) ≠ 0)
    (hmr : ∀ x y : V, H.Adj x y →
      Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) r)
        (openSegC (zpos D.pos x) (zpos D.pos y)))
    (hwT : zpos D.pos w ∈ triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a))
    (hcd : H.Adj c d)
    (hqmw : q ∈ openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w))
    (hqcd : q ∈ openSegC (zpos D.pos c) (zpos D.pos d))
    (hm_nc : midC (zpos D.pos u) (zpos D.pos v) ∉ openSegC (zpos D.pos c) (zpos D.pos d))
    (hnot_sdiff_c : zpos D.pos c ∉
      triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a) \
        {midC (zpos D.pos u) (zpos D.pos v), r, zpos D.pos a})
    (hnot_sdiff_d : zpos D.pos d ∉
      triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a) \
        {midC (zpos D.pos u) (zpos D.pos v), r, zpos D.pos a}) :
    a = c ∨ a = d := by
  let p := zpos D.pos
  let m : ℂ := midC (p u) (p v)
  have hp_inj := zpos_inj D.inj
  have hm_not_v : ∀ z : V, m ≠ p z := midC_ne_zpos D huv
  have hr_not_v : ∀ z : V, r ≠ p z := not_eq_zpos_of_mem_openSegC D hxa hr_seg
  have hsne : s(c, d) ≠ s(xa, ya) := fun h =>
    Set.disjoint_left.mp (openSegC_disjoint_edge_of_mem_triSet
      (hra.imp (congrArg p) (congrArg p)) hr_seg hnoncol hwT) hqmw <|
      (Sym2.eq_iff.mp h).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hqcd)
        (fun ⟨h1, h2⟩ => openSegC_symm _ _ ▸ h1 ▸ h2 ▸ hqcd)
  have hdx := openSegC_disjoint_of_adj D hdisj hcd hxa hsne
  have hres := triSet_cross_endpoints hnoncol (fun h => hcd.ne (hp_inj h)) hwT
    (hm_not_v w).symm (hr_not_v w).symm
    (fun h => Set.disjoint_left.mp (hmr c d hcd) (openSegC_left_sub h hqmw) hqcd)
    hqmw hqcd (hmr c d hcd).symm
    (hdx.mono_right (openSegC_sub_of_endpoint (hra.imp (congrArg p) (congrArg p)) hr_seg))
    hm_nc (fun h => Set.disjoint_left.mp hdx h hr_seg) (zpos_notMem_openSegC_of_adj D hcd a)
    hnot_sdiff_c hnot_sdiff_d (hr_not_v c).symm (hr_not_v d).symm
  exact hres.elim (fun h => (hm_not_v c h.symm).elim)
    (fun h => h.elim (fun h => (hm_not_v d h.symm).elim)
      (fun h => h.imp (fun h' => hp_inj h'.symm) (fun h' => hp_inj h'.symm)))

private theorem unblocked_ray_of_empty_tri (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v a xa ya : V} {r : ℂ}
    (huv : H.Adj u v) (hxa : H.Adj xa ya) (hra : a = xa ∨ a = ya)
    (hr_seg : r ∈ openSegC (zpos D.pos xa) (zpos D.pos ya))
    (ha_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos a - zpos D.pos u))
    (hnoncol : zcross (r - midC (zpos D.pos u) (zpos D.pos v))
      (zpos D.pos a - midC (zpos D.pos u) (zpos D.pos v)) ≠ 0)
    (hmr : ∀ c d : V, H.Adj c d →
      Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) r)
        (openSegC (zpos D.pos c) (zpos D.pos d)))
    (hempty : ∀ w : V, w ≠ a →
      zpos D.pos w ∉ triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a)) :
    (∀ z : V, zpos D.pos z ∉ openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos a)) ∧
    ∀ c d : V, H.Adj c d →
      Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos a))
        (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  classical
  let p := zpos D.pos
  let m : ℂ := midC (p u) (p v)
  let T := triSet m r (p a)
  have hm_not_v : ∀ z : V, m ≠ p z := midC_ne_zpos D huv
  have hnot_ma : ∀ z : V, p z ∉ openSegC m (p a) := by
    rintro z ⟨t, ht0, ht1, hzeq⟩
    have hza : z ≠ a := fun h =>
      left_notMem_openSegC (hm_not_v a).symm (openSegC_symm m (p a) ▸ ⟨t, ht0, ht1, h ▸ hzeq⟩)
    have hzt : p z ∈ T := by
      rw [hzeq]
      exact triSet_convex a_mem_triSet c_mem_triSet ht0.le ht1.le
    exact hempty z hza hzt
  refine ⟨hnot_ma, fun c d hcd => by_contra fun hnd => ?_⟩
  have hm_nc : m ∉ openSegC (p c) (p d) :=
    notMem_openSegC_of_mid_ray D hdisj huv (midC_mem_openSegC (p u) (p v)) ha_lh hcd hnd
  have hnot_sdiff (v₀ : V) : p v₀ ∉ T \ {m, r, p a} := fun ⟨h1, h2⟩ =>
    if hva : v₀ = a then h2 (Or.inr (Or.inr (congrArg p hva))) else hempty v₀ hva h1
  rcases Set.not_disjoint_iff.mp hnd with ⟨q, hqma, hqcd⟩
  have ha_end := triSet_crossing_edge_hits_a D hdisj huv hxa hra hr_seg hnoncol hmr
    c_mem_triSet hcd hqma hqcd hm_nc (hnot_sdiff c) (hnot_sdiff d)
  exact (exists_endpoint_on_side_ma (hm_not_v a) (fun h => hcd.ne (zpos_inj D.inj h))
    (ha_end.imp (congrArg p) (congrArg p)) (hm_not_v c) (hm_not_v d) hm_nc
    (zpos_notMem_openSegC_of_adj D hcd a) hqma hqcd).elim (hnot_ma c) (hnot_ma d)

/-- Specialization of `first_edge_crossing` for a ray from `m = midC (p u) (p v)` into the strict
left half-plane of `(u, v)`. -/
public theorem first_edge_crossing_leftHalf [Finite V] (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v z : V} {m : ℂ} (huv : H.Adj u v)
    (hm : m = midC (zpos D.pos u) (zpos D.pos v))
    (hz_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos z - zpos D.pos u))
    (hno_v : ∀ w : V, zpos D.pos w ∉ openSegC m (zpos D.pos z))
    (hex : ∃ c d : V, H.Adj c d ∧
      ¬ Disjoint (openSegC m (zpos D.pos z)) (openSegC (zpos D.pos c) (zpos D.pos d))) :
    ∃ x₂ y₂ : V, ∃ r₂ : ℂ, H.Adj x₂ y₂ ∧ r₂ ∈ openSegC m (zpos D.pos z) ∧
      r₂ ∈ openSegC (zpos D.pos x₂) (zpos D.pos y₂) ∧
      0 < zcross (zpos D.pos v - zpos D.pos u) (r₂ - zpos D.pos u) ∧
      m ∉ openSegC (zpos D.pos x₂) (zpos D.pos y₂) ∧
      ∀ c d : V, H.Adj c d → Disjoint (openSegC m r₂) (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  have := Fintype.ofFinite V
  let p := zpos D.pos
  have hm_not_v : ∀ w : V, m ≠ p w := fun w => hm ▸ midC_ne_zpos D huv w
  have hm0 : zcross (p v - p u) (m - p u) = 0 := hm ▸ zcross_mid_zero (p u) (p v)
  have hm_ne_edge (c d : V) (hcd : H.Adj c d)
      (hnd : ¬ Disjoint (openSegC m (p z)) (openSegC (p c) (p d))) :=
    notMem_openSegC_of_mid_ray D hdisj huv (hm ▸ midC_mem_openSegC (p u) (p v)) hz_lh hcd hnd
  rcases first_edge_crossing D m (p z) (hm_not_v z) hno_v hm_not_v hm_ne_edge
      (fun _ _ hcd => zpos_notMem_openSegC_of_adj D hcd z) hex with
    ⟨x₂, y₂, r₂, hx₂y₂, hr₂mz, hr₂xy, hmr₂⟩
  have hr₂_lh : 0 < zcross (p v - p u) (r₂ - p u) := by
    rcases hr₂mz with ⟨t, ht0, _, rfl⟩
    rw [zcross_sub_combo, hm0, mul_zero, zero_add]
    exact mul_pos ht0 hz_lh
  exact ⟨x₂, y₂, r₂, hx₂y₂, hr₂mz, hr₂xy, hr₂_lh,
    hm_ne_edge x₂ y₂ hx₂y₂ (Set.not_disjoint_iff.mpr ⟨r₂, hr₂mz, hr₂xy⟩), hmr₂⟩

open Classical in
/-- Strong-induction visibility descent inside a triangle wedge `triSet (midC (p u) (p v)) r (p a)`:
produces a vertex `w` in the wedge whose segment from the midpoint is completely unobstructed. -/
public theorem exists_unblocked_ray_in_tri [Fintype V] (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v : V} (huv : H.Adj u v)
    (k : ℕ) : ∀ (r : ℂ) (a xa ya : V),
    H.Adj xa ya → (a = xa ∨ a = ya) →
    r ∈ openSegC (zpos D.pos xa) (zpos D.pos ya) →
    0 < zcross (zpos D.pos v - zpos D.pos u) (r - zpos D.pos u) →
    0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos a - zpos D.pos u) →
    zcross (r - midC (zpos D.pos u) (zpos D.pos v))
      (zpos D.pos a - midC (zpos D.pos u) (zpos D.pos v)) ≠ 0 →
    (∀ c d : V, H.Adj c d →
      Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) r)
        (openSegC (zpos D.pos c) (zpos D.pos d))) →
    (Finset.univ.filter fun w : V => zpos D.pos w ∈
      triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a)).card ≤ k →
    ∃ w : V,
      zpos D.pos w ∈ triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a) ∧
      0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u) ∧
      (∀ z : V, zpos D.pos z ∉ openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w)) ∧
      ∀ c d : V, H.Adj c d →
        Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w))
          (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r a xa ya hxa hra hr_seg hr_lh ha_lh hnoncol hmr hk
    let p := zpos D.pos
    let m : ℂ := midC (p u) (p v)
    let T := triSet m r (p a)
    let S := Finset.univ.filter fun w : V => w ≠ a ∧ p w ∈ T
    have hp_inj := zpos_inj D.inj
    have hm_not_v : ∀ z : V, m ≠ p z := midC_ne_zpos D huv
    by_cases hS : S.Nonempty
    · -- Case 1: `T` contains a vertex `z ≠ a`; pick the closest one along its ray from `m`.
      rcases ray_closest_vertex p m S (fun w _ h => hm_not_v w h.symm) hS.choose_spec with
        ⟨z, hzS, _, _, hz_closest⟩
      obtain ⟨hza, hzT⟩ := (Finset.mem_filter.mp hzS).2
      have hz_lh := leftHalf_of_mem_triSet rfl hnoncol hr_lh ha_lh hzT (hm_not_v z).symm
      have hno_v_z : ∀ w : V, p w ∉ openSegC m (p z) := fun w hw => by
        by_cases hwa : w = a
        · have h1 : zcross (p a - m) (r - m) ≠ 0 := by
            rw [zcross_antisymm]
            exact neg_ne_zero.mpr hnoncol
          exact (triSet_swap_bc hnoncol ▸ not_z_mem_triSet_of_subseg h1 (hwa ▸ hw)) hzT
        · rcases hw with ⟨tw, htw0, htw1, hw_eq⟩
          exact hz_closest w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa,
            hw_eq ▸ triSet_convex a_mem_triSet hzT htw0.le htw1.le⟩) ⟨tw, htw0, htw1, hw_eq⟩
      by_cases hex : ∃ c d : V, H.Adj c d ∧ ¬ Disjoint (openSegC m (p z)) (openSegC (p c) (p d))
      · -- Ray `m → z` is blocked by a first crossing edge `(x₂, y₂)` at `r₂`; shrink `T`.
        rcases first_edge_crossing_leftHalf D hdisj huv rfl hz_lh hno_v_z hex with
          ⟨x₂, y₂, r₂, hx₂y₂, hr₂mz, hr₂xy, hr₂_lh, hm_nc, hmr₂⟩
        have hr₂_tri : r₂ ∈ T :=
          let ⟨_, ht0, ht1, h⟩ := hr₂mz
          h ▸ triSet_convex a_mem_triSet hzT ht0.le ht1.le
        have hcard_lt {T₂ : Set ℂ} {v₀ : V} (hsub : T₂ ⊆ T) (hvT : p v₀ ∈ T) (hvnot : p v₀ ∉ T₂) :
            (Finset.univ.filter fun w : V => p w ∈ T₂).card < k :=
          (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hw).2⟩).mpr
            ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩,
              fun h => hvnot (Finset.mem_filter.mp h).2⟩)).trans_le hk
        by_cases h_in_S : x₂ ∈ S ∨ y₂ ∈ S
        · -- Subcase 1a: an endpoint `c₂` of the blocking edge lies in `S`; drop `a` from `T₂`.
          rcases exists_oriented_edge_of_or (p := p) h_in_S hx₂y₂ hr₂xy with
            ⟨c₂, d₂, hc₂S, hc₂d₂, hr₂c₂d₂⟩
          obtain ⟨hc₂a, hc₂T⟩ := (Finset.mem_filter.mp hc₂S).2
          have hm_nc2 : m ∉ openSegC (p c₂) (p d₂) :=
            notMem_openSegC_of_mid_ray D hdisj huv (midC_mem_openSegC (p u) (p v))
              hz_lh hc₂d₂ (Set.not_disjoint_iff.mpr ⟨r₂, hr₂mz, hr₂c₂d₂⟩)
          have hnc₂ := zcross_sub_edge_endpoint_ne_zero D hc₂d₂ (Or.inl rfl) (hm_not_v z) hr₂mz
            hr₂c₂d₂ hm_not_v hno_v_z hm_nc2 (zpos_notMem_openSegC_of_adj D hc₂d₂ z)
          have hT₂_sub := triSet_subset_of_vertices hnc₂ a_mem_triSet hr₂_tri hc₂T
          have ha_not := not_c_mem_triSet_of_sub hnoncol hnc₂ hr₂_tri hc₂T
            (not_eq_zpos_of_mem_openSegC D hx₂y₂ hr₂xy a) (fun h => hc₂a (hp_inj h))
          rcases ih _ (hcard_lt hT₂_sub c_mem_triSet ha_not) r₂ c₂ c₂ d₂ hc₂d₂ (Or.inl rfl)
              hr₂c₂d₂ hr₂_lh
              (leftHalf_of_mem_triSet rfl hnoncol hr_lh ha_lh hc₂T (hm_not_v c₂).symm)
              hnc₂ hmr₂ le_rfl with ⟨w, hwT₂, hwlh, hwnov, hwdisj⟩
          exact ⟨w, hT₂_sub hwT₂, hwlh, hwnov, hwdisj⟩
        · -- Subcase 1b: neither endpoint lies in `S`, so the edge hits `a`; drop `z` from `T₂`.
          push Not at h_in_S
          have hnot_sdiff {v₀ : V} (hv₀ : v₀ ∉ S) : p v₀ ∉ T \ {m, r, p a} := fun ⟨h1, h2⟩ =>
            if hva : v₀ = a then h2 (Or.inr (Or.inr (congrArg p hva)))
            else hv₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, h1⟩)
          have ha_end := triSet_crossing_edge_hits_a D hdisj huv hxa hra hr_seg hnoncol hmr hzT
            hx₂y₂ hr₂mz hr₂xy hm_nc (hnot_sdiff h_in_S.1) (hnot_sdiff h_in_S.2)
          have hnc₂ : zcross (r₂ - m) (p a - m) ≠ 0 := fun hz0 => by
            rcases hr₂mz with ⟨t, ht0, ht1, hr2_eq⟩
            have hsub : r₂ - m = (t : ℂ) * (p z - m) := by
              rw [hr2_eq]
              dsimp only [m, p]
              push_cast
              ring
            have hcol : zcross (p a - m) (p z - m) = 0 := by
              rw [hsub, zcross_real_mul_left] at hz0
              rw [zcross_antisymm, (mul_eq_zero.mp hz0).resolve_left ht0.ne', neg_zero]
            have hz_ma := mem_openSegC_of_zcross_zero_mem_triSet hnoncol hzT (hm_not_v z).symm
              (fun h => hza (hp_inj h)) hcol
            have hnot_ma {v₀ : V} (hv₀ : v₀ ∉ S) : p v₀ ∉ openSegC m (p a) :=
              fun ⟨tv, htv0, htv1, hveq⟩ => hv₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun hv => left_notMem_openSegC (hm_not_v a).symm
                  (openSegC_symm m (p a) ▸ ⟨tv, htv0, htv1, hv ▸ hveq⟩),
                hveq ▸ triSet_convex a_mem_triSet c_mem_triSet htv0.le htv1.le⟩)
            exact (exists_endpoint_on_side_ma (hm_not_v a) (fun h => hx₂y₂.ne (hp_inj h))
              (ha_end.imp (congrArg p) (congrArg p)) (hm_not_v x₂) (hm_not_v y₂) hm_nc
              (zpos_notMem_openSegC_of_adj D hx₂y₂ a)
              (openSegC_left_sub hz_ma ⟨t, ht0, ht1, hr2_eq⟩) hr₂xy).elim
              (hnot_ma h_in_S.1) (hnot_ma h_in_S.2)
          have hT₂_sub := triSet_subset_of_vertices hnc₂ a_mem_triSet hr₂_tri c_mem_triSet
          rcases ih _ (hcard_lt hT₂_sub hzT (not_z_mem_triSet_of_subseg hnc₂ hr₂mz)) r₂ a x₂ y₂
              hx₂y₂ ha_end hr₂xy hr₂_lh ha_lh hnc₂ hmr₂ le_rfl with ⟨w, hwT₂, hwlh, hwnov, hwdisj⟩
          exact ⟨w, hT₂_sub hwT₂, hwlh, hwnov, hwdisj⟩
      · push Not at hex
        exact ⟨z, hzT, hz_lh, hno_v_z, hex⟩
    · -- Case 2: `T` contains no vertex other than `a`, so `m → a` itself is unobstructed.
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      obtain ⟨hnov, hdisj_a⟩ := unblocked_ray_of_empty_tri D hdisj huv hxa hra hr_seg ha_lh hnoncol
        hmr fun w hwa hwT => Finset.notMem_empty w
          (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa, hwT⟩)
      exact ⟨a, c_mem_triSet, ha_lh, hnov, hdisj_a⟩

/-- Given an edge `(u, v)` and any vertex `w₀` strictly in its left half-plane, there exists a
vertex `w` strictly to the left whose open segment from `midC (p u) (p v)` avoids all vertices and
graph edges. -/
public theorem exists_unblocked_ray_from_mid [Finite V] (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v w₀ : V} (huv : H.Adj u v)
    (hw₀ : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)) :
    ∃ w : V,
      0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u) ∧
      (∀ z : V, zpos D.pos z ∉ openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w)) ∧
      ∀ c d : V, H.Adj c d →
        Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w))
          (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  let m : ℂ := midC (p u) (p v)
  let L := Finset.univ.filter fun w : V => 0 < zcross (p v - p u) (p w - p u)
  have hm_seg : m ∈ openSegC (p u) (p v) := midC_mem_openSegC (p u) (p v)
  have hm_not_v : ∀ z : V, m ≠ p z := midC_ne_zpos D huv
  have hm_not_L : ∀ z ∈ L, p z ≠ m := fun z _ h => hm_not_v z h.symm
  have hw₀L : w₀ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩
  rcases ray_closest_vertex p m L hm_not_L hw₀L with ⟨z, hzL, _, _, hz_close⟩
  have hz_lh : 0 < zcross (p v - p u) (p z - p u) := (Finset.mem_filter.mp hzL).2
  have hm0 : zcross (p v - p u) (m - p u) = 0 := zcross_mid_zero (p u) (p v)
  have hno_v_z : ∀ x : V, p x ∉ openSegC m (p z) := by
    intro x ⟨t, ht0, ht1, hx_eq⟩
    have hx_lh : 0 < zcross (p v - p u) (p x - p u) := by
      rw [hx_eq, zcross_sub_combo, hm0, mul_zero, zero_add]
      exact mul_pos ht0 hz_lh
    exact hz_close x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lh⟩) ⟨t, ht0, ht1, hx_eq⟩
  by_cases hex : ∃ c d : V, H.Adj c d ∧ ¬ Disjoint (openSegC m (p z)) (openSegC (p c) (p d))
  · have hm_no : ∀ c d : V, H.Adj c d →
        ¬ Disjoint (openSegC m (p z)) (openSegC (p c) (p d)) →
        m ∉ openSegC (p c) (p d) := fun c d hcd hnd =>
      notMem_openSegC_of_mid_ray D hdisj huv hm_seg hz_lh hcd hnd
    have hb_no : ∀ c d : V, H.Adj c d → p z ∉ openSegC (p c) (p d) := fun c d hcd h =>
      D.no_vertex_on_edge c d z hcd ((zpos_mem_openSegC_iff D.pos c d z).mp h)
    rcases first_edge_crossing D m (p z) (hm_not_v z) hno_v_z hm_not_v hm_no hb_no hex with
      ⟨x₁, y₁, r₁, hx₁y₁, hr₁mz, hr₁xy, hmr₁⟩
    have hr₁_lh : 0 < zcross (p v - p u) (r₁ - p u) := by
      rcases hr₁mz with ⟨t, ht0, _, rfl⟩
      rw [zcross_sub_combo, hm0, mul_zero, zero_add]
      exact mul_pos ht0 hz_lh
    have hx₁_lh_or : 0 < zcross (p v - p u) (p x₁ - p u) ∨
        0 < zcross (p v - p u) (p y₁ - p u) := by
      rcases hr₁xy with ⟨s, hs0, hs1, hrs⟩
      have hsc := zcross_sub_combo (p u) (p v - p u) (p x₁) (p y₁) s
      rw [← hrs] at hsc
      by_contra hnot
      push Not at hnot
      nlinarith only [hr₁_lh, hsc, hs0, hs1, hnot.1, hnot.2]
    rcases exists_oriented_edge_of_or (p := p) (P := fun a => 0 < zcross (p v - p u) (p a - p u))
        hx₁_lh_or hx₁y₁ hr₁xy with ⟨a, ya, ha_lh, hxa, hr₁xa⟩
    have hnoncol : zcross (r₁ - m) (p a - m) ≠ 0 :=
      zcross_sub_edge_endpoint_ne_zero D hxa (Or.inl rfl) (hm_not_v z) hr₁mz hr₁xa hm_not_v
        hno_v_z (hm_no a ya hxa (Set.not_disjoint_iff.mpr ⟨r₁, hr₁mz, hr₁xa⟩)) (hb_no a ya hxa)
    rcases exists_unblocked_ray_in_tri D hdisj huv _ r₁ a a ya hxa (Or.inl rfl) hr₁xa hr₁_lh
        ha_lh hnoncol hmr₁ le_rfl with ⟨w, _, hwlh, hwnov, hwdisj⟩
    exact ⟨w, hwlh, hwnov, hwdisj⟩
  · push Not at hex
    exact ⟨z, hz_lh, hno_v_z, hex⟩

end DisjointEdges

/-! ### Triangle splitting and boundary non-crossing -/

/-- Splitting `triSet u v w` along the median from `w` to `midC u v` covers `triSet u v w`. -/
public theorem triSet_split_mid {u v w m q : ℂ}
    (hm : m = midC u v) (hq : q ∈ triSet u v w) :
    q ∈ triSet u m w ∨ q ∈ triSet m v w := by
  subst hm
  have h1 := zcross_mid_left u v q
  have h2 := zcross_mid_right u v q
  have hpos_m := zcross_mid_left u v w
  have hpos_mv := zcross_mid_right u v w
  have hmw := zcross_sub_swap (midC u v) w q
  dsimp only [triSet] at hq ⊢
  by_cases h0 : 0 ≤ zcross (v - u) (w - u)
  · have h0m : 0 ≤ zcross (midC u v - u) (w - u) := by linarith only [h0, hpos_m]
    have h0v : 0 ≤ zcross (v - midC u v) (w - midC u v) := by linarith only [h0, hpos_mv]
    rw [ite_eq_left h0] at hq
    rw [ite_eq_left h0m, ite_eq_left h0v]
    obtain ⟨hq1, hq2, hq3⟩ := hq
    simp only [closedTri, Set.mem_ofPred_eq]
    rcases le_total 0 (zcross (w - midC u v) (q - midC u v)) with hwmq | hwmq
    · left
      exact ⟨by linarith only [h1, hq1], hwmq, hq3⟩
    · right
      exact ⟨by linarith only [h2, hq1], hq2, by linarith only [hmw, hwmq]⟩
  · have h0m : ¬ 0 ≤ zcross (midC u v - u) (w - u) := by linarith only [h0, hpos_m]
    have h0v : ¬ 0 ≤ zcross (v - midC u v) (w - midC u v) := by linarith only [h0, hpos_mv]
    rw [ite_eq_right h0] at hq
    rw [ite_eq_right h0m, ite_eq_right h0v]
    obtain ⟨hq1, hq2, hq3⟩ := hq
    simp only [closedTri, Set.mem_ofPred_eq]
    have hsum := zcross_sub_swap u v q
    have hum : zcross (u - midC u v) (q - midC u v) = (1 / 2 : ℝ) * zcross (u - v) (q - v) := by
      rw [zcross_sub_swap, h1, hsum]
      ring
    have hmv : zcross (midC u v - v) (q - v) = (1 / 2 : ℝ) * zcross (u - v) (q - v) := by
      rw [zcross_sub_swap, h2, hsum]
      ring
    rcases le_total 0 (zcross (w - midC u v) (q - midC u v)) with hwmq | hwmq
    · right
      exact ⟨hwmq, hq2, by linarith only [hmv, hq3]⟩
    · left
      exact ⟨hq1, by linarith only [hmw, hwmq], by linarith only [hum, hq3]⟩

private theorem tri_baryB_pos_no_exit {a b c x y q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (hb_not : b ∉ openSegC x y) (hq_tri : q ∈ closedTri a b c)
    (hqA : 0 < baryA a b c q) (hqC : 0 < baryC a b c q)
    (hsub : openSegC q y ⊆ openSegC x y)
    (hy_not : y ∉ closedTri a b c \ {a, b, c}) (hyb : y ≠ b) (hyB : 0 < baryB a b c y) :
    False := by
  have hy0 : y ∉ closedTri a b c := fun hy => by
    refine hy_not ⟨hy, ?_⟩
    rintro (rfl | rfl | rfl)
    · rw [baryB_self_a] at hyB
      linarith only [hyB]
    · exact hyb rfl
    · rw [baryB_self_c] at hyB
      linarith only [hyB]
  obtain ⟨_, hBq, _⟩ := (mem_closedTri_iff_bary hΔ).mp hq_tri
  obtain ⟨p, hpseg, hpcases⟩ := triExitRay hΔ hq_tri hy0
    (fun h => by linarith only [h, hqA]) (fun _ => hyB.le) (fun h => by linarith only [h, hqC])
  have hpxy : p ∈ openSegC x y := hsub hpseg
  have hpB : 0 < baryB a b c p := by
    rcases hpseg with ⟨t, ht0, ht1, rfl⟩
    rw [baryB_combo]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1.le) hBq) (mul_pos ht0 hyB)
  have hB0_of_ac : ∀ z ∈ openSegC a c, baryB a b c z = 0 := fun z ⟨t, _, _, hz⟩ => by
    rw [hz, baryB_combo, baryB_self_a, baryB_self_c]
    ring
  rcases hpcases with hp | hp | hp | rfl | rfl | rfl
  · exact Set.disjoint_left.mp hdisjAB hpxy hp
  · exact Set.disjoint_left.mp hdisjBC hpxy hp
  · linarith only [hpB, hB0_of_ac p hp]
  · rw [baryB_self_a] at hpB
    linarith only [hpB]
  · exact hb_not hpxy
  · rw [baryB_self_c] at hpB
    linarith only [hpB]

/-- A segment meeting the strict interior of `closedTri a b c` without intersecting `openSegC a b`,
`openSegC b c`, or any vertex must have at least one endpoint in `closedTri a b c \ {a, b, c}`. -/
public theorem tri_strict_inter_vertex_mem {a b c x y q : ℂ}
    (hΔ : 0 < zcross (b - a) (c - a)) (hxy : x ≠ y)
    (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (ha_not : a ∉ openSegC x y) (hb_not : b ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hxb : x ≠ b) (hyb : y ≠ b)
    (hqA : 0 < baryA a b c q) (hqB : 0 < baryB a b c q) (hqC : 0 < baryC a b c q)
    (hqxy : q ∈ openSegC x y) :
    x ∈ closedTri a b c \ {a, b, c} ∨ y ∈ closedTri a b c \ {a, b, c} := by
  have hq_tri : q ∈ closedTri a b c :=
    (mem_closedTri_iff_bary hΔ).mpr ⟨hqA.le, hqB.le, hqC.le⟩
  by_contra hnot
  simp only [not_or] at hnot
  have hres := tri_cross_endpoints hΔ hxy hdisjAB hdisjBC ha_not hb_not hc_not
    hnot.1 hnot.2 hxb hyb hq_tri hqA hqC hqxy
  have exit_ac : ∀ {u v : ℂ}, u = a ∨ u = c → q ∈ openSegC u v →
      Disjoint (openSegC u v) (openSegC a b) → Disjoint (openSegC u v) (openSegC b c) →
      b ∉ openSegC u v → v ∉ closedTri a b c \ {a, b, c} → v ≠ b → False := by
    intro u v hu hquv hAB hBC hbn hvnot hvb
    have huB0 : baryB a b c u = 0 :=
      hu.elim (fun h => h ▸ baryB_self_a) (fun h => h ▸ baryB_self_c)
    have hvB : 0 < baryB a b c v := by
      rcases hquv with ⟨s, hs0, _, hqe⟩
      have hc := baryB_combo (a := a) (b := b) (c := c) (x := u) (y := v) s
      rw [← hqe, huB0, mul_zero, zero_add] at hc
      exact pos_of_mul_pos_right (hc ▸ hqB) hs0.le
    exact tri_baryB_pos_no_exit hΔ hAB hBC hbn hq_tri hqA hqC
      (openSegC_sub_of_endpoint (Or.inr rfl) hquv) hvnot hvb hvB
  have hxy_or : (x = a ∨ x = c) ∨ (y = a ∨ y = c) := by
    rcases hres with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  rcases hxy_or with hxac | hyac
  · exact exit_ac hxac hqxy hdisjAB hdisjBC hb_not hnot.2 hyb
  · exact exit_ac hyac (openSegC_symm x y ▸ hqxy) (openSegC_symm x y ▸ hdisjAB)
      (openSegC_symm x y ▸ hdisjBC) (openSegC_symm x y ▸ hb_not) hnot.1 hxb

/-- A segment disjoint from sides `ab`, `bc` and having no endpoint in `closedTri a b c \ {a, b, c}`
cannot cross side `openSegC a c`. -/
public theorem tri_boundary_ac_no_cross {a b c x y q : ℂ}
    (hΔ : 0 < zcross (b - a) (c - a)) (hxy : x ≠ y)
    (hne_pair : ¬ ((a = x ∧ c = y) ∨ (a = y ∧ c = x)))
    (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (ha_not : a ∉ openSegC x y) (hb_not : b ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hx_not : x ∉ closedTri a b c \ {a, b, c}) (hy_not : y ∉ closedTri a b c \ {a, b, c})
    (hxb : x ≠ b) (hyb : y ≠ b) (hqac : q ∈ openSegC a c) (hqxy : q ∈ openSegC x y) :
    False := by
  rcases hqac with ⟨tq, htq0, htq1, hq_eq⟩
  have hqA : 0 < baryA a b c q := by
    rw [hq_eq, baryA_combo, baryA_self_a, baryA_self_c hΔ.ne']
    linarith only [htq1]
  have hqB : baryB a b c q = 0 := by
    rw [hq_eq, baryB_combo, baryB_self_a, baryB_self_c]
    ring
  have hqC : 0 < baryC a b c q := by
    rw [hq_eq, baryC_combo, baryC_self_a, baryC_self_c hΔ.ne']
    linarith only [htq0]
  have hq_tri : q ∈ closedTri a b c :=
    (mem_closedTri_iff_bary hΔ).mpr ⟨hqA.le, hqB.symm.le, hqC.le⟩
  rcases hqxy with ⟨s, hs0, hs1, hqxy_eq⟩
  have hBc := baryB_combo (a := a) (b := b) (c := c) (x := x) (y := y) s
  rw [← hqxy_eq, hqB] at hBc
  rcases lt_trichotomy (baryB a b c y) 0 with hy_neg | hy_zero | hy_pos
  · have hx_pos : 0 < baryB a b c x := by nlinarith only [hs0, hs1, hy_neg, hBc]
    have hqyx : q ∈ openSegC y x := openSegC_symm x y ▸ ⟨s, hs0, hs1, hqxy_eq⟩
    exact tri_baryB_pos_no_exit hΔ (openSegC_symm x y ▸ hdisjAB)
      (openSegC_symm x y ▸ hdisjBC) (openSegC_symm x y ▸ hb_not)
      hq_tri hqA hqC (openSegC_sub_of_endpoint (Or.inr rfl) hqyx) hx_not hxb hx_pos
  · have hx_zero : baryB a b c x = 0 := by
      rw [hy_zero, mul_zero, add_zero] at hBc
      exact (mul_eq_zero.mp hBc.symm).resolve_left (sub_pos.mpr hs1).ne'
    exact tri_baryB_zero_collinear_false hΔ hxy hne_pair ha_not hc_not hx_not hy_not
      hx_zero hy_zero ⟨tq, htq0, htq1, hq_eq⟩ ⟨s, hs0, hs1, hqxy_eq⟩
  · exact tri_baryB_pos_no_exit hΔ hdisjAB hdisjBC hb_not hq_tri hqA hqC
      (openSegC_sub_of_endpoint (Or.inr rfl) ⟨s, hs0, hs1, hqxy_eq⟩) hy_not hyb hy_pos

end Cslib.Incidence.PlanarEuler
