/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.GridHalfplane
import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Inscribed

/-!
# Strict-Slope Probability Lorenz Polygon Geometry

Coalesces collinear generators of any probability Lorenz polygon into a hull-equivalent polygon
with strictly increasing generator slopes (`exists_strictSlope_equiv_lorenzPolygon`), and develops
the cyclic `2 * K`-vertex / `2 * K`-edge geometry, outward-normal half-plane characterization,
boundary-face coefficient uniqueness, and directional normal-cone decomposition supporting
piecewise-affine Euclidean projections ([SteinbergerZhang2026], Section 5, Lemma 4, pp. 4–5).

## Main definitions

* `Cslib.Analysis.Convex.LorenzHull.AffineFun`: planar affine functional `a * t.1 + b * t.2 + c`.
* `Cslib.Analysis.Convex.LorenzHull.polyVCoeff`, `polyNext`, `polyPrev`, `polyVert`, `polyEdge`,
  `polyNormOut`: cyclic boundary vertices, edge vectors, and outward normals of a strict-slope
  Lorenz polygon.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.exists_strictSlope_equiv_lorenzPolygon`: reduction of any
  probability Lorenz polygon to a hull-equivalent strictly slope-ordered polygon.
* `Cslib.Analysis.Convex.LorenzHull.poly_geom_basics`: vertex membership, edge steps, outward
  normal support, strict interiority of `(1/2, 1/2)`, positive edge lengths, and strict corner
  convexity.
* `Cslib.Analysis.Convex.LorenzHull.poly_boundary_unique`: unique coefficient representation on
  every boundary edge.
* `Cslib.Analysis.Convex.LorenzHull.poly_dir_region`, `poly_hull_iff_normOut`: directional
  normal-cone partition and outward-normal half-plane characterization of the hull.

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Section 5, Lemma 4, pp. 4–5.
-/

public section

open scoped BigOperators
open Cslib.Probability

namespace Cslib.Analysis.Convex.LorenzHull

private theorem det2_eq_zero_dot2_sign {a b u : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a ≠ (0, 0)) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0))
    (hdet : det2 a b = 0) :
    max 0 (dot2 u (a + b)) = max 0 (dot2 u a) + max 0 (dot2 u b) := by
  have h1 : a.1 * dot2 u b = b.1 * dot2 u a := by
    simp only [det2_def, dot2_def] at hdet ⊢
    linear_combination u.2 * hdet
  have h2 : a.2 * dot2 u b = b.2 * dot2 u a := by
    simp only [det2_def, dot2_def] at hdet ⊢
    linear_combination -u.1 * hdet
  have hsame : (0 ≤ dot2 u a ∧ 0 ≤ dot2 u b) ∨ (dot2 u a ≤ 0 ∧ dot2 u b ≤ 0) := by
    by_cases ha1 : a.1 = 0
    · have ha2 : 0 < a.2 := by
        rcases ha.2.1.eq_or_lt with h0 | hpos
        · exact absurd (Prod.ext ha1 h0.symm) ha.2.2
        · exact hpos
      have hb1 : b.1 = 0 := by
        simp only [det2_def, ha1, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left ha2.ne'
      have hb2 : 0 < b.2 := by
        rcases hb.2.1.eq_or_lt with h0 | hpos
        · exact absurd (Prod.ext hb1 h0.symm) hb.2.2
        · exact hpos
      rcases le_total 0 (dot2 u a) with h | h
      · exact Or.inl ⟨h, by nlinarith⟩
      · exact Or.inr ⟨h, by nlinarith⟩
    · have ha1p : 0 < a.1 := lt_of_le_of_ne ha.1 (Ne.symm ha1)
      have hb1p : 0 < b.1 := by
        rcases hb.1.eq_or_lt with hb1 | hpos
        · exfalso
          have hb2 : 0 < b.2 := by
            rcases hb.2.1.eq_or_lt with h0 | hp
            · exact absurd (Prod.ext hb1.symm h0.symm) hb.2.2
            · exact hp
          simp only [det2_def, ← hb1, mul_zero, sub_zero] at hdet
          exact absurd (mul_pos ha1p hb2).ne' (not_not.mpr hdet)
        · exact hpos
      rcases le_total 0 (dot2 u a) with h | h
      · exact Or.inl ⟨h, by nlinarith⟩
      · exact Or.inr ⟨h, by nlinarith⟩
  rw [dot2_add_right]
  rcases hsame with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rw [max_eq_right hA, max_eq_right hB, max_eq_right (add_nonneg hA hB)]
  · rw [max_eq_left hA, max_eq_left hB, max_eq_left (add_nonpos hA hB), add_zero]

private theorem det2_pos_of_det2_eq_zero_left {a b c : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a ≠ (0, 0)) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0))
    (hc : 0 ≤ c.1 ∧ 0 ≤ c.2) (hab : det2 a b = 0) (hbc : 0 < det2 b c) :
    0 < det2 a c := by
  by_cases hb1 : b.1 = 0
  · have hb2 : 0 < b.2 := by
      rcases hb.2.1.eq_or_lt with h0 | hp
      · exact absurd (Prod.ext hb1 h0.symm) hb.2.2
      · exact hp
    simp only [det2_def, hb1, zero_mul, zero_sub] at hbc
    nlinarith [hc.1]
  · have hb1p : 0 < b.1 := lt_of_le_of_ne hb.1 (Ne.symm hb1)
    have ha1p : 0 < a.1 := by
      rcases ha.1.eq_or_lt with ha1 | hp
      · exfalso
        have ha2 : 0 < a.2 := by
          rcases ha.2.1.eq_or_lt with h0 | hpos
          · exact absurd (Prod.ext ha1.symm h0.symm) ha.2.2
          · exact hpos
        simp only [det2_def, ← ha1, zero_mul, zero_sub, neg_eq_zero] at hab
        exact absurd (mul_pos ha2 hb1p).ne' (not_not.mpr hab)
      · exact hp
    have hid : b.1 * det2 a c = a.1 * det2 b c := by
      simp only [det2_def] at hab ⊢
      linear_combination c.1 * hab
    nlinarith

private theorem det2_pos_trans_le {a b c : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0))
    (hc : 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c ≠ (0, 0))
    (hab : 0 < det2 a b) (hbc : 0 ≤ det2 b c) :
    0 < det2 a c := by
  by_cases hb1 : b.1 = 0
  · have hb2 : 0 < b.2 := by
      rcases hb.2.1.eq_or_lt with h0 | hp
      · exact absurd (Prod.ext hb1 h0.symm) hb.2.2
      · exact hp
    have hc1 : c.1 = 0 := by
      simp only [det2_def, hb1, zero_mul, zero_sub, Left.nonneg_neg_iff] at hbc
      exact le_antisymm (nonpos_of_mul_nonpos_right hbc hb2) hc.1
    have ha1 : 0 < a.1 := by
      simp only [det2_def, hb1, mul_zero, sub_zero] at hab
      exact pos_of_mul_pos_left hab hb2.le
    have hc2 : 0 < c.2 := by
      rcases hc.2.1.eq_or_lt with h0 | hp
      · exact absurd (Prod.ext hc1 h0.symm) hc.2.2
      · exact hp
    simp only [det2_def, hc1, mul_zero, sub_zero]
    exact mul_pos ha1 hc2
  · have hb1p : 0 < b.1 := lt_of_le_of_ne hb.1 (Ne.symm hb1)
    have hmul : 0 < det2 a c * b.1 := by
      have hid : det2 a c * b.1 = det2 a b * c.1 + a.1 * det2 b c := by
        simp only [det2_def]; ring
      by_cases hc1 : c.1 = 0
      · have ha1 : 0 < a.1 := by
          simp only [det2_def] at hab
          by_contra h0
          have ha10 : a.1 = 0 := le_antisymm (not_lt.mp h0) ha.1
          rw [ha10, zero_mul, zero_sub] at hab
          nlinarith [ha.2, hb.1]
        have hc2 : 0 < c.2 := by
          rcases hc.2.1.eq_or_lt with h0 | hp
          · exact absurd (Prod.ext hc1 h0.symm) hc.2.2
          · exact hp
        rw [hid, hc1, mul_zero, zero_add]
        simp only [det2_def, hc1, mul_zero, sub_zero]
        exact mul_pos ha1 (mul_pos hb1p hc2)
      · have hc1p : 0 < c.1 := lt_of_le_of_ne hc.1 (Ne.symm hc1)
        rw [hid]
        nlinarith [ha.1]
    exact pos_of_mul_pos_left hmul hb1p.le

private noncomputable def mergeSlopeGroupsGo (rep : ℝ × ℝ) (cur : List (ℝ × ℝ)) :
    List (ℝ × ℝ) → List (List (ℝ × ℝ))
  | [] => [cur]
  | v :: vs =>
    open scoped Classical in
    if det2 rep v = 0 then mergeSlopeGroupsGo rep (cur ++ [v]) vs
    else cur :: mergeSlopeGroupsGo v [v] vs

private noncomputable def mergeSlopeGroups : List (ℝ × ℝ) → List (List (ℝ × ℝ))
  | [] => []
  | v :: vs => mergeSlopeGroupsGo v [v] vs

private theorem mergeSlopeGroupsGo_flatten (rep : ℝ × ℝ) (cur vs : List (ℝ × ℝ)) :
    (mergeSlopeGroupsGo rep cur vs).flatten = cur ++ vs := by
  classical
  induction vs generalizing rep cur with
  | nil => simp only [mergeSlopeGroupsGo, List.flatten_singleton, List.append_nil]
  | cons v vs ih =>
    unfold mergeSlopeGroupsGo
    split_ifs
    · rw [ih, List.append_assoc, List.singleton_append]
    · simp only [List.flatten_cons, ih, List.singleton_append]

private theorem mergeSlopeGroupsGo_length_le (rep : ℝ × ℝ) (cur vs : List (ℝ × ℝ)) :
    (mergeSlopeGroupsGo rep cur vs).length ≤ vs.length + 1 := by
  classical
  induction vs generalizing rep cur with
  | nil => simp only [mergeSlopeGroupsGo, List.length_singleton, List.length_nil, le_rfl]
  | cons v vs ih =>
    unfold mergeSlopeGroupsGo
    split_ifs
    · exact (ih rep (cur ++ [v])).trans (by simp only [List.length_cons]; omega)
    · simp only [List.length_cons]
      have := ih v [v]
      omega

private theorem list_sum_nonneg_nonzero {l : List (ℝ × ℝ)} (hne : l ≠ [])
    (hmem : ∀ v ∈ l, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) :
    0 ≤ l.sum.1 ∧ 0 ≤ l.sum.2 ∧ l.sum ≠ (0, 0) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha := hmem a (List.mem_cons_self ..)
    cases t with
    | nil => simpa only [List.sum_cons, List.sum_nil, add_zero] using ha
    | cons b t' =>
      have ht := ih (List.cons_ne_nil _ _) (fun w hw => hmem w (List.mem_cons_of_mem a hw))
      simp only [List.sum_cons, Prod.fst_add, Prod.snd_add]
      refine ⟨add_nonneg ha.1 ht.1, add_nonneg ha.2.1 ht.2.1, fun h0 => ?_⟩
      have h1 : a.1 = 0 := by
        have hx := congrArg Prod.fst h0
        have ht1 := ht.1
        simp only [List.sum_cons, Prod.fst_add] at hx ht1
        linarith [ha.1]
      have h2 : a.2 = 0 := by
        have hy := congrArg Prod.snd h0
        have ht2 := ht.2.1
        simp only [List.sum_cons, Prod.snd_add] at hy ht2
        linarith [ha.2.1]
      exact ha.2.2 (Prod.ext h1 h2)

private theorem det2_sum_right {a : ℝ × ℝ} (l : List (ℝ × ℝ)) :
    det2 a l.sum = (l.map fun b => det2 a b).sum := by
  induction l with
  | nil => simp only [List.sum_nil, List.map_nil, det2_def, Prod.fst_zero, Prod.snd_zero,
      mul_zero, sub_self]
  | cons b t ih =>
    simp only [List.sum_cons, List.map_cons, det2_def, Prod.fst_add, Prod.snd_add] at ih ⊢
    linarith

private theorem det2_sum_left (l : List (ℝ × ℝ)) (b : ℝ × ℝ) :
    det2 l.sum b = (l.map fun a => det2 a b).sum := by
  induction l with
  | nil => simp only [List.sum_nil, List.map_nil, det2_def, Prod.fst_zero, Prod.snd_zero,
      zero_mul, sub_self]
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons, det2_def, Prod.fst_add, Prod.snd_add] at ih ⊢
    linarith

private theorem list_sum_pos_of_pos {l : List ℝ} (hne : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) :
    0 < l.sum := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha := hpos a (List.mem_cons_self ..)
    cases t with
    | nil => simpa only [List.sum_cons, List.sum_nil, add_zero] using ha
    | cons b t' =>
      rw [List.sum_cons]
      exact add_pos ha (ih (List.cons_ne_nil _ _) fun x hx => hpos x (List.mem_cons_of_mem a hx))

private theorem list_sum_eq_zero_of_all_zero {l : List ℝ} (hz : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.sum_cons, hz a (List.mem_cons_self ..), zero_add]
    exact ih fun x hx => hz x (List.mem_cons_of_mem a hx)

private theorem det2_eq_zero_of_collinear_right {a b rep : ℝ × ℝ}
    (hrep : 0 ≤ rep.1 ∧ 0 ≤ rep.2 ∧ rep ≠ (0, 0))
    (ha : det2 a rep = 0) (hb : det2 b rep = 0) : det2 a b = 0 := by
  by_cases h1 : rep.1 = 0
  · have hr2 : 0 < rep.2 := by
      rcases hrep.2.1.eq_or_lt with h0 | hp
      · exact absurd (Prod.ext h1 h0.symm) hrep.2.2
      · exact hp
    have ha1 : a.1 = 0 := by
      simp only [det2_def, h1, mul_zero, sub_zero] at ha
      exact (mul_eq_zero.mp ha).resolve_right hr2.ne'
    have hb1 : b.1 = 0 := by
      simp only [det2_def, h1, mul_zero, sub_zero] at hb
      exact (mul_eq_zero.mp hb).resolve_right hr2.ne'
    simp only [det2_def, ha1, hb1, zero_mul, mul_zero, sub_self]
  · have hid : rep.1 * det2 a b = b.1 * det2 a rep - a.1 * det2 b rep := by
      simp only [det2_def]; ring
    rw [ha, hb, mul_zero, mul_zero, sub_self] at hid
    exact (mul_eq_zero.mp hid).resolve_left h1

private theorem mergeSlopeGroupsGo_props (rep : ℝ × ℝ) (cur vs : List (ℝ × ℝ))
    (hrep : 0 ≤ rep.1 ∧ 0 ≤ rep.2 ∧ rep ≠ (0, 0))
    (hcur_ne : cur ≠ [])
    (hcur : ∀ w ∈ cur, 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0) ∧ det2 w rep = 0)
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0))
    (hrep_vs : ∀ v ∈ vs, slopeLe rep v)
    (hvs_pw : vs.Pairwise slopeLe) :
    (∀ G ∈ mergeSlopeGroupsGo rep cur vs,
      G ≠ [] ∧ (∀ v ∈ G, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) ∧
        (∀ v ∈ G, ∀ w ∈ G, det2 v w = 0)) ∧
    ((mergeSlopeGroupsGo rep cur vs).Pairwise fun G₁ G₂ =>
      ∀ v ∈ G₁, ∀ w ∈ G₂, 0 < det2 v w) := by
  classical
  have hcur_col : ∀ a ∈ cur, ∀ b ∈ cur, det2 a b = 0 := fun a ha b hb =>
    det2_eq_zero_of_collinear_right hrep (hcur a ha).2.2.2 (hcur b hb).2.2.2
  induction vs generalizing rep cur with
  | nil =>
    refine ⟨fun G hG => ?_, List.pairwise_singleton _ _⟩
    simp only [mergeSlopeGroupsGo, List.mem_singleton] at hG
    subst hG
    exact ⟨hcur_ne, fun v hv => ⟨(hcur v hv).1, (hcur v hv).2.1, (hcur v hv).2.2.1⟩, hcur_col⟩
  | cons v vs ih =>
    have hv := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ w ∈ vs, 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0) :=
      fun w hw => hvs w (List.mem_cons_of_mem v hw)
    rcases List.pairwise_cons.mp hvs_pw with ⟨hv_vs, hvs_pw'⟩
    unfold mergeSlopeGroupsGo
    split_ifs with hdet
    · have hcur' : ∀ w ∈ cur ++ [v], 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0) ∧ det2 w rep = 0 := by
        intro w hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · exact hcur w hw1
        · simp only [List.mem_singleton] at hw2
          subst hw2
          exact ⟨hv.1, hv.2.1, hv.2.2, by simp only [det2_def] at hdet ⊢; linarith⟩
      exact ih rep (cur ++ [v]) hrep (List.append_ne_nil_of_left_ne_nil hcur_ne _) hcur' hvs'
        (fun w hw => hrep_vs w (List.mem_cons_of_mem v hw)) hvs_pw'
        fun a ha b hb => det2_eq_zero_of_collinear_right hrep (hcur' a ha).2.2.2 (hcur' b hb).2.2.2
    · have hlt_rv : 0 < det2 rep v := by
        have hle : 0 ≤ det2 rep v := by
          have := hrep_vs v (List.mem_cons_self ..)
          simp only [slopeLe, det2_def] at this ⊢; linarith
        exact lt_of_le_of_ne hle (Ne.symm hdet)
      have hrec := ih v [v] hv (List.cons_ne_nil _ _)
        (fun w hw => by
          simp only [List.mem_singleton] at hw; subst hw
          exact ⟨hv.1, hv.2.1, hv.2.2, det2_self _⟩)
        hvs' hv_vs hvs_pw'
        (fun a ha b hb => by
          simp only [List.mem_singleton] at ha hb; subst ha; subst hb; exact det2_self _)
      refine ⟨fun G hG => ?_, List.pairwise_cons.mpr ⟨fun G hG a ha b hb => ?_, hrec.2⟩⟩
      · rcases List.mem_cons.mp hG with rfl | hG'
        · exact ⟨hcur_ne, fun w hw => ⟨(hcur w hw).1, (hcur w hw).2.1, (hcur w hw).2.2.1⟩, hcur_col⟩
        · exact hrec.1 G hG'
      · have haP := hcur a ha
        have hlt_av : 0 < det2 a v :=
          det2_pos_of_det2_eq_zero_left ⟨haP.1, haP.2.1, haP.2.2.1⟩ hrep ⟨hv.1, hv.2.1⟩
            haP.2.2.2 hlt_rv
        have hb_fl : b ∈ (mergeSlopeGroupsGo v [v] vs).flatten := List.mem_flatten.mpr ⟨G, hG, hb⟩
        rw [mergeSlopeGroupsGo_flatten, List.singleton_append] at hb_fl
        rcases List.mem_cons.mp hb_fl with rfl | hb_vs
        · exact hlt_av
        · have hbP := hvs' b hb_vs
          have hvb : 0 ≤ det2 v b := by
            have := hv_vs b hb_vs; simp only [slopeLe, det2_def] at this ⊢; linarith
          exact det2_pos_trans_le ⟨haP.1, haP.2.1⟩ hv hbP hlt_av hvb

private theorem collinear_group_supportFn_eq (u : ℝ × ℝ) {G : List (ℝ × ℝ)}
    (hne : G ≠ []) (hmem : ∀ v ∈ G, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0))
    (hdet0 : ∀ v ∈ G, ∀ w ∈ G, det2 v w = 0) :
    (G.map fun v => max 0 (dot2 u v)).sum = max 0 (dot2 u G.sum) := by
  induction G with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    | cons b t' =>
      rw [List.map_cons, List.sum_cons, List.sum_cons,
        ih (List.cons_ne_nil _ _) (fun w hw => hmem w (List.mem_cons_of_mem a hw))
          (fun x hx y hy => hdet0 x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))]
      have hdet_sum : det2 a (b :: t').sum = 0 := by
        rw [det2_sum_right]
        refine list_sum_eq_zero_of_all_zero fun z hz => ?_
        rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
        exact hdet0 a (List.mem_cons_self ..) y (List.mem_cons_of_mem a hy)
      exact (det2_eq_zero_dot2_sign (hmem a (List.mem_cons_self ..))
        (list_sum_nonneg_nonzero (List.cons_ne_nil _ _)
          fun w hw => hmem w (List.mem_cons_of_mem a hw)) hdet_sum).symm

private theorem filter_flatten_groups_sum :
    ∀ (idx : ℕ) (bs : List (List (ℝ × ℝ))) (hidx : idx < bs.length),
      (∀ G ∈ bs, G ≠ [] ∧ (∀ v ∈ G, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) ∧
        (∀ v ∈ G, ∀ w ∈ G, det2 v w = 0)) →
      (bs.Pairwise fun G₁ G₂ => ∀ v ∈ G₁, ∀ w ∈ G₂, 0 < det2 v w) →
      (bs.flatten.filter fun v => decide (det2 v bs[idx].sum = 0)).sum = bs[idx].sum
  | _, [], h, _, _ => by simp only [List.length_nil] at h; omega
  | 0, G :: rest, _, hmem, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨hG_rest, _⟩
      rw [List.flatten_cons, List.filter_append, List.sum_append]
      simp only [List.getElem_cons_zero]
      have hG_all : (G.filter fun v => decide (det2 v G.sum = 0)) = G := by
        refine List.filter_eq_self.mpr fun v hv => decide_eq_true ?_
        rw [det2_sum_right]
        refine list_sum_eq_zero_of_all_zero fun z hz => ?_
        rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
        exact (hmem G (List.mem_cons_self ..)).2.2 v hv w hw
      have hrest_nil : (rest.flatten.filter fun v => decide (det2 v G.sum = 0)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun v hv hdec => ?_
        rcases List.mem_flatten.mp hv with ⟨G', hG', hvG'⟩
        have hpos_neg : 0 < (G.map fun w => det2 w v).sum :=
          list_sum_pos_of_pos
            (by simp only [ne_eq, List.map_eq_nil_iff]; exact (hmem G (List.mem_cons_self ..)).1)
            fun z hz => by
              rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
              exact hG_rest G' hG' w hw v hvG'
        have hneg_eq : ∀ l : List (ℝ × ℝ),
            (l.map fun w => det2 v w).sum = -(l.map fun w => det2 w v).sum := by
          intro l
          induction l with
          | nil => simp only [List.map_nil, List.sum_nil, neg_zero]
          | cons a t iha => simp only [List.map_cons, List.sum_cons, det2_def] at iha ⊢; linarith
        have hneg : det2 v G.sum < 0 := by rw [det2_sum_right, hneg_eq G]; linarith
        exact hneg.ne (of_decide_eq_true hdec)
      rw [hG_all, hrest_nil, List.sum_nil, add_zero]
  | j + 1, G :: rest, hidx, hmem, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨hG_rest, hpw_rest⟩
      rw [List.flatten_cons, List.filter_append, List.sum_append]
      have hj : j < rest.length := by simp only [List.length_cons] at hidx; omega
      simp only [List.getElem_cons_succ]
      have hG_nil : (G.filter fun v => decide (det2 v (rest[j]'hj).sum = 0)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun v hv hdec => ?_
        have hGj : rest[j]'hj ∈ rest := List.getElem_mem hj
        have hpos : 0 < det2 v (rest[j]'hj).sum := by
          rw [det2_sum_right]
          refine list_sum_pos_of_pos
            (by simp only [ne_eq, List.map_eq_nil_iff]
                exact (hmem _ (List.mem_cons_of_mem G hGj)).1) ?_
          intro z hz
          rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
          exact hG_rest _ hGj v hv w hw
        exact hpos.ne' (of_decide_eq_true hdec)
      rw [hG_nil, List.sum_nil, zero_add]
      exact filter_flatten_groups_sum j rest hj
        (fun X hX => hmem X (List.mem_cons_of_mem G hX)) hpw_rest

/-- Every probability Lorenz polygon `L` admits a hull-equivalent polygon `W` with at most
`L.gens.length` strictly slope-ordered nonzero generators and a generator classification map `cls`
grouping the nonzero generators of `L` onto those of `W`. -/
theorem exists_strictSlope_equiv_lorenzPolygon (L : LorenzPolygon) :
    ∃ (W : LorenzPolygon) (cls : Fin L.gens.length → Option (Fin W.gens.length)),
      W.gens.length ≤ L.gens.length ∧
      W.hull = L.hull ∧
      (∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0)) ∧
      (∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j]) ∧
      (∀ j : Fin L.gens.length, cls j = none → L.gens[j] = (0, 0)) ∧
      (∀ k : Fin W.gens.length,
        ∑ j : Fin L.gens.length, (if cls j = some k then L.gens[j] else (0, 0)) = W.gens[k]) := by
  classical
  obtain ⟨s, hs_len, hs_prop, hs_mem, hs_sum, hs_pw, hs_supp, hs_filt⟩ :=
    exists_slopeSorted_nonzero_gens L
  cases hs_eq : s with
  | nil =>
    rw [hs_eq, List.sum_nil] at hs_sum
    exact absurd (congrArg Prod.fst hs_sum) zero_ne_one
  | cons v₀ vs =>
    let groups : List (List (ℝ × ℝ)) := mergeSlopeGroups (v₀ :: vs)
    have hflat : groups.flatten = v₀ :: vs := by
      simpa only [groups, mergeSlopeGroups, List.singleton_append] using
        mergeSlopeGroupsGo_flatten v₀ [v₀] vs
    have hv₀_p := hs_prop v₀ (hs_eq ▸ List.mem_cons_self ..)
    have hvs_p : ∀ w ∈ vs, 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0) :=
      fun w hw => hs_prop w (hs_eq ▸ List.mem_cons_of_mem v₀ hw)
    have hpw' := List.pairwise_cons.mp (hs_eq ▸ hs_pw)
    have hprops := mergeSlopeGroupsGo_props v₀ [v₀] vs hv₀_p (List.cons_ne_nil _ _)
      (fun w hw => by
        simp only [List.mem_singleton] at hw
        subst hw
        exact ⟨hv₀_p.1, hv₀_p.2.1, hv₀_p.2.2, det2_self _⟩)
      hvs_p hpw'.1 hpw'.2
    have hG_sum : ∀ G ∈ groups, 0 ≤ G.sum.1 ∧ 0 ≤ G.sum.2 ∧ G.sum ≠ (0, 0) := fun G hG =>
      list_sum_nonneg_nonzero (hprops.1 G hG).1 (hprops.1 G hG).2.1
    let W : LorenzPolygon :=
      { gens := groups.map List.sum
        nonneg := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨G, hG, rfl⟩
          exact ⟨(hG_sum G hG).1, (hG_sum G hG).2.1⟩
        sum_eq := by
          have hsum_fl : ∀ bs : List (List (ℝ × ℝ)), (bs.map List.sum).sum = bs.flatten.sum := by
            intro bs
            induction bs with
            | nil => rfl
            | cons b bs ih =>
              rw [List.map_cons, List.sum_cons, List.flatten_cons, List.sum_append, ih]
          rw [hsum_fl, hflat, ← hs_eq, hs_sum] }
    have hW_len : W.gens.length ≤ L.gens.length := by
      change (groups.map List.sum).length ≤ L.gens.length
      rw [List.length_map]
      have h1 : groups.length ≤ vs.length + 1 := mergeSlopeGroupsGo_length_le v₀ [v₀] vs
      rw [hs_eq, List.length_cons] at hs_len
      omega
    have hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0) := fun i => by
      rcases List.mem_map.mp (List.getElem_mem i.isLt) with ⟨G, hG, hEq⟩
      exact hEq ▸ (hG_sum G hG).2.2
    have hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j] := by
      intro i j hij
      have hpw_lt : groups.Pairwise fun G₁ G₂ => 0 < det2 G₁.sum G₂.sum := by
        refine hprops.2.imp_of_mem ?_
        intro G₁ G₂ hG₁ hG₂ hlt
        rw [det2_sum_left]
        refine list_sum_pos_of_pos
          (mt List.map_eq_nil_iff.mp (hprops.1 G₁ hG₁).1) ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        rw [det2_sum_right]
        refine list_sum_pos_of_pos
          (mt List.map_eq_nil_iff.mp (hprops.1 G₂ hG₂).1) ?_
        intro y hy
        rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
        exact hlt a ha b hb
      have hpw_map : W.gens.Pairwise fun a b => 0 < det2 a b := by
        change (groups.map List.sum).Pairwise _
        exact List.pairwise_map.mpr hpw_lt
      exact List.pairwise_iff_getElem.mp hpw_map i.val j.val i.isLt j.isLt hij
    have hW_hull : W.hull = L.hull := by
      rw [LorenzPolygon.hull_eq_iff_supportFn_eq]
      intro u
      rw [← hs_supp u, hs_eq, ← hflat]
      unfold LorenzPolygon.supportFn
      rw [← list_map_sum_eq_fin_sum W.gens (fun w => max 0 (dot2 u w))]
      change ((groups.map List.sum).map fun w => max 0 (dot2 u w)).sum = _
      rw [List.map_map]
      have hfl_supp : ∀ bs : List (List (ℝ × ℝ)),
          (∀ G ∈ bs, (G.map fun v => max 0 (dot2 u v)).sum = max 0 (dot2 u G.sum)) →
          (bs.map fun G => max 0 (dot2 u G.sum)).sum =
            (bs.flatten.map fun v => max 0 (dot2 u v)).sum := by
        intro bs hbs
        induction bs with
        | nil => rfl
        | cons B rest ih =>
          rw [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append,
            hbs B (List.mem_cons_self ..), ih fun G hG => hbs G (List.mem_cons_of_mem B hG)]
      exact hfl_supp groups fun G hG =>
        collinear_group_supportFn_eq u (hprops.1 G hG).1 (hprops.1 G hG).2.1 (hprops.1 G hG).2.2
    have hex_cls : ∀ v : ℝ × ℝ, v ∈ s → ∃ k : Fin W.gens.length, det2 v W.gens[k] = 0 := by
      intro v hv
      have hvs : v ∈ groups.flatten := by
        rw [hflat, ← hs_eq]
        exact hv
      rcases List.mem_flatten.mp hvs with ⟨G, hG, hvG⟩
      obtain ⟨idx, hidx, hGeq⟩ := List.mem_iff_getElem.mp hG
      have hidxW : idx < W.gens.length := (List.length_map _).symm ▸ hidx
      refine ⟨⟨idx, hidxW⟩, ?_⟩
      have hWget : W.gens[idx]'hidxW = G.sum := by
        change (groups.map List.sum)[idx]'((List.length_map _).symm ▸ hidx) = G.sum
        rw [List.getElem_map, hGeq]
      change det2 v (W.gens[idx]'hidxW) = 0
      rw [hWget, det2_sum_right]
      refine list_sum_eq_zero_of_all_zero fun z hz => ?_
      rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
      exact (hprops.1 G hG).2.2 v hvG w hw
    have huniq_cls : ∀ {v : ℝ × ℝ}, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0) →
        ∀ k₁ k₂ : Fin W.gens.length, det2 v W.gens[k₁] = 0 → det2 v W.gens[k₂] = 0 → k₁ = k₂ := by
      intro v hv k₁ k₂ h1 h2
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exfalso
        have hpos2 := det2_pos_of_det2_eq_zero_left hv
          ⟨W.gen_fst_nonneg k₁, W.gen_snd_nonneg k₁, hW_nz k₁⟩
          ⟨W.gen_fst_nonneg k₂, W.gen_snd_nonneg k₂⟩ h1 (hW_lt k₁ k₂ hlt)
        linarith
      · rfl
      · exfalso
        have hpos2 := det2_pos_of_det2_eq_zero_left hv
          ⟨W.gen_fst_nonneg k₂, W.gen_snd_nonneg k₂, hW_nz k₂⟩
          ⟨W.gen_fst_nonneg k₁, W.gen_snd_nonneg k₁⟩ h2 (hW_lt k₂ k₁ hgt)
        linarith
    let cls : Fin L.gens.length → Option (Fin W.gens.length) := fun j =>
      if h : L.gens[j] = (0, 0) then none
      else some (Classical.choose
        (hex_cls L.gens[j] (hs_mem L.gens[j] (List.getElem_mem j.isLt) h)))
    have hcls_iff : ∀ (j : Fin L.gens.length) (k : Fin W.gens.length),
        cls j = some k ↔ L.gens[j] ≠ (0, 0) ∧ det2 L.gens[j] W.gens[k] = 0 := by
      intro j k
      dsimp only [cls]
      split_ifs with h0
      · exact ⟨False.elim, fun ⟨hne, _⟩ => absurd h0 hne⟩
      · constructor
        · intro h
          have hk := Option.some.inj h
          subst hk
          exact ⟨h0, Classical.choose_spec
            (hex_cls L.gens[j] (hs_mem L.gens[j] (List.getElem_mem j.isLt) h0))⟩
        · rintro ⟨_, hdet⟩
          congr 1
          exact huniq_cls ⟨L.gen_fst_nonneg j, L.gen_snd_nonneg j, h0⟩ _ k
            (Classical.choose_spec
              (hex_cls L.gens[j] (hs_mem L.gens[j] (List.getElem_mem j.isLt) h0))) hdet
    refine ⟨W, cls, hW_len, hW_hull, hW_nz, hW_lt, fun j hnone => by
        dsimp only [cls] at hnone
        split_ifs at hnone with h0
        exact h0, fun k => ?_⟩
    have hsum_filt : (∑ j : Fin L.gens.length, if cls j = some k then L.gens[j] else (0, 0)) =
        (L.gens.filter fun v => decide (det2 v W.gens[k] = 0)).sum := by
      have hstep1 : (∑ j : Fin L.gens.length, if cls j = some k then L.gens[j] else (0, 0)) =
          (L.gens.map fun v => if det2 v W.gens[k] = 0 then v else (0, 0)).sum := by
        rw [list_map_sum_eq_fin_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h0 : L.gens[j] = (0, 0)
        · have hne : cls j ≠ some k := fun hc => ((hcls_iff j k).mp hc).1 h0
          rw [ite_eq_right fun hc => absurd hc hne, h0]
          split_ifs <;> rfl
        · by_cases h : cls j = some k
          · have h' := ((hcls_iff j k).mp h).2
            simp only [eq_true h, eq_true h', ↓reduceIte]
          · have h' : det2 L.gens[j] W.gens[k] ≠ 0 := fun hd => h ((hcls_iff j k).mpr ⟨h0, hd⟩)
            simp only [eq_false h, eq_false h', ↓reduceIte]
      rw [hstep1]
      have hfl : ∀ l : List (ℝ × ℝ),
          (l.map fun v => if det2 v W.gens[k] = 0 then v else (0, 0)).sum =
            (l.filter fun v => decide (det2 v W.gens[k] = 0)).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases hadet : det2 a W.gens[k] = 0
          · simp only [hadet, decide_true, ↓reduceIte, List.sum_cons, ih]
          · simp only [hadet, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
            exact zero_add _
      exact hfl L.gens
    have hs_flat : s = groups.flatten := hs_eq.trans hflat.symm
    have hfilt_flat : (s.filter fun v => decide (det2 v W.gens[k] = 0)).sum =
        (groups.flatten.filter fun v => decide (det2 v W.gens[k] = 0)).sum :=
      congrArg (fun l => (l.filter fun v => decide (det2 v W.gens[k] = 0)).sum) hs_flat
    rw [hsum_filt, ← hs_filt _, hfilt_flat]
    have hlen_g : W.gens.length = groups.length := List.length_map _
    have hk_lt : k.val < groups.length := hlen_g ▸ k.isLt
    have hWk : W.gens[k] = groups[k.val].sum := by
      change (groups.map List.sum)[k.val] = groups[k.val].sum
      exact List.getElem_map _
    rw [hWk]
    exact filter_flatten_groups_sum k.val groups hk_lt hprops.1 hprops.2

/-- An affine function `t ↦ a * t.1 + b * t.2 + c` on `ℝ²`. -/
structure AffineFun where
  /-- First coordinate coefficient. -/
  a : ℝ
  /-- Second coordinate coefficient. -/
  b : ℝ
  /-- Constant term. -/
  c : ℝ

/-- Evaluate an `AffineFun` at a point `t : ℝ × ℝ`. -/
@[expose] def AffineFun.eval (f : AffineFun) (t : ℝ × ℝ) : ℝ :=
  f.a * t.1 + f.b * t.2 + f.c

/-- Convert `f ≥ 0` to an `AffineHalfplane`. -/
@[expose] def AffineFun.toHalfplane (f : AffineFun) : AffineHalfplane :=
  ⟨f.a, f.b, f.c⟩

/-- Convert `f ≥ u` to an `AffineHalfplane`. -/
@[expose] def AffineFun.geHalfplane (f : AffineFun) (u : ℝ) : AffineHalfplane :=
  ⟨f.a, f.b, f.c - u⟩

/-- Constant affine functional `t ↦ c`. -/
@[expose] def AffineFun.const (c : ℝ) : AffineFun := ⟨0, 0, c⟩

/-- Three-term linear combination of affine functionals. -/
@[expose] def AffineFun.linComb3 (f₁ f₂ f₃ : AffineFun) (c₁ c₂ c₃ : ℝ) : AffineFun :=
  ⟨c₁ * f₁.a + c₂ * f₂.a + c₃ * f₃.a, c₁ * f₁.b + c₂ * f₂.b + c₃ * f₃.b,
   c₁ * f₁.c + c₂ * f₂.c + c₃ * f₃.c⟩

/-- Evaluation identity for `AffineFun.linComb3`. -/
theorem AffineFun.linComb3_eval (f₁ f₂ f₃ : AffineFun) (c₁ c₂ c₃ : ℝ) (t : ℝ × ℝ) :
    (AffineFun.linComb3 f₁ f₂ f₃ c₁ c₂ c₃).eval t =
      c₁ * f₁.eval t + c₂ * f₂.eval t + c₃ * f₃.eval t := by
  simp only [AffineFun.linComb3, AffineFun.eval]
  ring

/-- Binary vertex coefficient vector for boundary vertex `m : Fin (2 * K)` of a strict-slope
Lorenz polygon with `K` generators. -/
@[expose] def polyVCoeff (K : ℕ) (m : Fin (2 * K)) (i : Fin K) : ℝ :=
  if m.val < K then (if i.val < m.val then 1 else 0)
  else (if m.val - K ≤ i.val then 1 else 0)

/-- Each `polyVCoeff` entry lies in `[0, 1]`. -/
theorem polyVCoeff_mem_Icc (K : ℕ) (m : Fin (2 * K)) (i : Fin K) :
    0 ≤ polyVCoeff K m i ∧ polyVCoeff K m i ≤ 1 := by
  unfold polyVCoeff; split_ifs <;> constructor <;> norm_num

/-- Next cyclic boundary index modulo `2 * K`. -/
@[expose] def polyNext (K : ℕ) (hK : 0 < K) (m : Fin (2 * K)) : Fin (2 * K) :=
  ⟨(m.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩

/-- Previous cyclic boundary index modulo `2 * K`. -/
@[expose] def polyPrev (K : ℕ) (hK : 0 < K) (m : Fin (2 * K)) : Fin (2 * K) :=
  ⟨(m.val + 2 * K - 1) % (2 * K), Nat.mod_lt _ (by omega)⟩

/-- `polyNext` is left inverse to `polyPrev`. -/
theorem polyNext_polyPrev (K : ℕ) (hK : 0 < K) (m : Fin (2 * K)) :
    polyNext K hK (polyPrev K hK m) = m := by
  ext
  simp only [polyNext, polyPrev]
  by_cases hm0 : m.val = 0
  · have h1 : (0 + 2 * K - 1) % (2 * K) = 2 * K - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hm0, h1]
    have h2 : 2 * K - 1 + 1 = 2 * K := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (m.val + 2 * K - 1) % (2 * K) = m.val - 1 := by
      have : m.val + 2 * K - 1 = (m.val - 1) + 2 * K := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : m.val - 1 + 1 = m.val := by omega
    rw [h2, Nat.mod_eq_of_lt m.isLt]

/-- Boundary vertex `m` of a strict-slope Lorenz polygon `W`. -/
@[expose] def polyVert (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ × ℝ :=
  ∑ i : Fin W.gens.length, polyVCoeff W.gens.length m i • W.gens[i]

/-- Oriented cyclic boundary edge vector `m` of `W`. -/
@[expose] def polyEdge (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ × ℝ :=
  if h : m.val < W.gens.length then W.gens[m.val] else -(W.gens[m.val - W.gens.length]'(by omega))

/-- Outward normal vector `(e.2, -e.1)` to boundary edge `m` of `W`. -/
@[expose] def polyNormOut (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ × ℝ :=
  ((polyEdge W m).2, -(polyEdge W m).1)

/-- Inner product of outward normal `m` with generator `i` expressed as a planar determinant. -/
theorem polyNormOut_dot_gen (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (i : Fin W.gens.length) :
    dot2 (polyNormOut W m) W.gens[i] =
      if h : m.val < W.gens.length then det2 W.gens[i] W.gens[m.val]
      else det2 (W.gens[m.val - W.gens.length]'(by omega)) W.gens[i] := by
  unfold polyNormOut polyEdge
  split_ifs <;> simp only [dot2_def, det2_def, Prod.fst_neg, Prod.snd_neg] <;> ring

/-- Coordinatewise nonpositivity of `(c - polyVCoeff K m i) * ⟨polyNormOut W m, W.gens[i]⟩` for
any `c ∈ [0, 1]` on a strictly slope-ordered polygon `W`. -/
theorem polyNormOut_coeff_term_nonpos (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) (i : Fin W.gens.length) {ci : ℝ} (hci : 0 ≤ ci ∧ ci ≤ 1) :
    dot2 (polyNormOut W m) ((ci - polyVCoeff W.gens.length m i) • W.gens[i]) ≤ 0 := by
  rw [dot2_smul_right, polyNormOut_dot_gen W m i]
  unfold polyVCoeff
  by_cases hm : m.val < W.gens.length
  · simp only [hm, ↓reduceIte, ↓reduceDIte]
    let jm : Fin W.gens.length := ⟨m.val, hm⟩
    by_cases hi : i.val < m.val
    · simp only [hi, ↓reduceIte]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hci.2]) (hW_lt i jm hi).le
    · simp only [hi, ↓reduceIte, sub_zero]
      rcases eq_or_lt_of_le (not_lt.mp hi) with heq | hgt
      · have hvi : W.gens[i] = W.gens[m.val] := by rw [Fin.getElem_fin]; congr 1; exact heq.symm
        rw [hvi, det2_self, mul_zero]
      · have hpos := hW_lt jm i hgt
        have hneg : det2 W.gens[i] W.gens[m.val] < 0 := by
          simp only [det2_def, jm, Fin.getElem_fin] at hpos ⊢; linarith
        exact mul_nonpos_of_nonneg_of_nonpos hci.1 hneg.le
  · simp only [hm, ↓reduceIte, ↓reduceDIte]
    let jm : Fin W.gens.length := ⟨m.val - W.gens.length, by omega⟩
    by_cases hi : m.val - W.gens.length ≤ i.val
    · simp only [hi, ↓reduceIte]
      rcases eq_or_lt_of_le hi with heq | hgt
      · have hvi : (W.gens[m.val - W.gens.length]'(by omega)) = W.gens[i] := by congr 1
        rw [hvi, det2_self, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hci.2]) (hW_lt jm i hgt).le
    · simp only [hi, ↓reduceIte, sub_zero]
      have hpos := hW_lt i jm (not_le.mp hi)
      have hneg : det2 (W.gens[m.val - W.gens.length]'(by omega)) W.gens[i] < 0 := by
        simp only [det2_def, jm, Fin.getElem_fin] at hpos ⊢; linarith
      exact mul_nonpos_of_nonneg_of_nonpos hci.1 hneg.le

private theorem polyVert_next_sub_eq (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (m : Fin (2 * W.gens.length)) :
    polyVert W (polyNext W.gens.length (by omega) m) - polyVert W m = polyEdge W m := by
  let K := W.gens.length
  have hKpos : 0 < K := by omega
  unfold polyVert polyEdge
  rw [← Finset.sum_sub_distrib]
  by_cases hm : m.val < K
  · have hmW : m.val < W.gens.length := hm
    simp only [hmW, ↓reduceDIte]
    let k : Fin K := ⟨m.val, hm⟩
    have hterm : ∀ i : Fin K,
        polyVCoeff K (polyNext K hKpos m) i • W.gens[i] - polyVCoeff K m i • W.gens[i] =
          if i = k then W.gens[k] else 0 := by
      intro i
      have hnext : (polyNext K hKpos m).val = m.val + 1 := by
        simp only [polyNext]; exact Nat.mod_eq_of_lt (by omega)
      unfold polyVCoeff
      rw [hnext]
      by_cases hlast : m.val + 1 < K
      · by_cases hik : i = k
        · subst hik
          simp only [k, hm, hlast, lt_irrefl, Nat.lt_succ_self, ↓reduceIte, one_smul, zero_smul,
            sub_zero]
        · have hne : i.val ≠ m.val := fun h => hik (Fin.ext h)
          have hiff : i.val < m.val + 1 ↔ i.val < m.val := by omega
          simp only [hm, hlast, hiff, hik, ↓reduceIte, sub_self]
      · have hmeq : m.val + 1 = K := by omega
        by_cases hik : i = k
        · subst hik
          simp only [k, hm, hmeq, Nat.sub_self, Nat.zero_le, lt_irrefl, ↓reduceIte,
            one_smul, zero_smul, sub_zero]
        · have hlt : i.val < m.val := by
            have : i.val ≠ m.val := fun h => hik (Fin.ext h); omega
          simp only [hm, hmeq, Nat.sub_self, Nat.zero_le, hlt, hik, lt_irrefl, ↓reduceIte, sub_self]
    change ∑ i : Fin K, (polyVCoeff K (polyNext K hKpos m) i • W.gens[i] -
        polyVCoeff K m i • W.gens[i]) = W.gens[m.val]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ k]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  · have hmW : ¬(m.val < W.gens.length) := hm
    simp only [hmW, ↓reduceDIte]
    let k : Fin K := ⟨m.val - K, by omega⟩
    have hterm : ∀ i : Fin K,
        polyVCoeff K (polyNext K hKpos m) i • W.gens[i] - polyVCoeff K m i • W.gens[i] =
          if i = k then -W.gens[k] else 0 := by
      intro i
      unfold polyVCoeff
      by_cases hwrap : m.val + 1 = 2 * K
      · have hnext : (polyNext K hKpos m).val = 0 := by simp only [polyNext, hwrap, Nat.mod_self]
        rw [hnext]
        have hmk : m.val - K = K - 1 := by omega
        by_cases hik : i = k
        · subst hik
          simp only [k, hm, hKpos, hmk, Nat.not_lt_zero, le_rfl, ↓reduceIte, zero_smul, one_smul,
            zero_sub]
        · have hlt : ¬(K - 1 ≤ i.val) := by
            have : i.val ≠ m.val - K := fun h => hik (Fin.ext h); omega
          simp only [hm, hKpos, hmk, Nat.not_lt_zero, hlt, hik, ↓reduceIte, sub_self]
      · have hnext : (polyNext K hKpos m).val = m.val + 1 := by
          simp only [polyNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnext]
        have hge2 : ¬(m.val + 1 < K) := by omega
        by_cases hik : i = k
        · subst hik
          have h1 : ¬(m.val + 1 - K ≤ m.val - K) := by omega
          simp only [k, hm, hge2, h1, le_rfl, ↓reduceIte, zero_smul, one_smul, zero_sub]
        · have hne : i.val ≠ m.val - K := fun h => hik (Fin.ext h)
          have hiff : m.val + 1 - K ≤ i.val ↔ m.val - K ≤ i.val := by omega
          simp only [hm, hge2, hiff, hik, ↓reduceIte, sub_self]
    change ∑ i : Fin K, (polyVCoeff K (polyNext K hKpos m) i • W.gens[i] -
        polyVCoeff K m i • W.gens[i]) = -(W.gens[m.val - K]'(by omega))
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ k]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl

private theorem polyNormOut_center_pos (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) :
    0 < dot2 (polyNormOut W m) (polyVert W m - (1 / 2, 1 / 2)) := by
  have hKpos : 0 < W.gens.length := by omega
  have ho : ((1 / 2 : ℝ), (1 / 2 : ℝ)) = ∑ i : Fin W.gens.length, (1 / 2 : ℝ) • W.gens[i] := by
    rw [← Finset.smul_sum, W.sum_fin_gens]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
  have hdiff : polyVert W m - (1 / 2, 1 / 2) =
      ∑ i : Fin W.gens.length, (polyVCoeff W.gens.length m i - 1 / 2) • W.gens[i] := by
    rw [ho]; unfold polyVert; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [hdiff, dot2_sum_right]
  have hterm_nn : ∀ i : Fin W.gens.length,
      0 ≤ dot2 (polyNormOut W m) ((polyVCoeff W.gens.length m i - 1 / 2) • W.gens[i]) := fun i => by
    have hnp := polyNormOut_coeff_term_nonpos W hW_lt m i
      (ci := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [dot2_smul_right] at hnp ⊢
    linarith
  have hex_pos : ∃ i : Fin W.gens.length,
      0 < dot2 (polyNormOut W m) ((polyVCoeff W.gens.length m i - 1 / 2) • W.gens[i]) := by
    by_cases hm : m.val < W.gens.length
    · by_cases hm0 : m.val = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [dot2_smul_right, polyNormOut_dot_gen W m ⟨1, by omega⟩]
        have hpos := hW_lt ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        unfold polyVCoeff
        have h10 : ¬(1 < 0) := by omega
        simp only [hm0, hKpos, h10, ↓reduceIte, ↓reduceDIte, det2_def, Fin.getElem_fin] at hpos ⊢
        nlinarith
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [dot2_smul_right, polyNormOut_dot_gen W m ⟨0, by omega⟩]
        have hpos := hW_lt ⟨0, by omega⟩ ⟨m.val, hm⟩ (Fin.mk_lt_mk.mpr (by omega))
        unfold polyVCoeff
        have hmpos : 0 < m.val := by omega
        simp only [hm, hmpos, ↓reduceIte, ↓reduceDIte, det2_def, Fin.getElem_fin] at hpos ⊢
        nlinarith
    · by_cases hmk : m.val - W.gens.length = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [dot2_smul_right, polyNormOut_dot_gen W m ⟨1, by omega⟩]
        have hpos := hW_lt ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        unfold polyVCoeff
        simp only [hm, hmk, Nat.zero_le, ↓reduceIte, ↓reduceDIte, det2_def,
          Fin.getElem_fin] at hpos ⊢
        nlinarith
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [dot2_smul_right, polyNormOut_dot_gen W m ⟨0, by omega⟩]
        have hpos := hW_lt ⟨0, by omega⟩ ⟨m.val - W.gens.length, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        unfold polyVCoeff
        have hnotle : ¬(m.val - W.gens.length ≤ 0) := by omega
        simp only [hm, hnotle, ↓reduceIte, ↓reduceDIte, det2_def, Fin.getElem_fin] at hpos ⊢
        nlinarith
  obtain ⟨i₀, hi₀⟩ := hex_pos
  exact Finset.sum_pos' (fun i _ => hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

private theorem polyEdge_prev_det2_pos (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) :
    0 < det2 (polyEdge W (polyPrev W.gens.length (by omega) m)) (polyEdge W m) := by
  have hKpos : 0 < W.gens.length := by omega
  unfold polyEdge polyPrev
  by_cases hm0 : m.val = 0
  · have hp : (0 + 2 * W.gens.length - 1) % (2 * W.gens.length) = 2 * W.gens.length - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hnot : ¬(2 * W.gens.length - 1 < W.gens.length) := by omega
    simp only [hm0, hp, hKpos, hnot, ↓reduceDIte, det2_def, Prod.fst_neg, Prod.snd_neg]
    have hpos := hW_lt ⟨0, hKpos⟩ ⟨W.gens.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    simp only [det2_def, Fin.getElem_fin] at hpos
    have heq1 : (W.gens[2 * W.gens.length - 1 - W.gens.length]'(by omega)) =
        W.gens[W.gens.length - 1]'(by omega) := by congr 1; omega
    rw [heq1]; linarith
  · have hp : (m.val + 2 * W.gens.length - 1) % (2 * W.gens.length) = m.val - 1 := by
      have : m.val + 2 * W.gens.length - 1 = (m.val - 1) + 2 * W.gens.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hp]
    by_cases hmK : m.val < W.gens.length
    · have hpm : m.val - 1 < W.gens.length := by omega
      simp only [hmK, hpm, ↓reduceDIte]
      exact hW_lt ⟨m.val - 1, hpm⟩ ⟨m.val, hmK⟩ (Fin.mk_lt_mk.mpr (by omega))
    · by_cases hmeq : m.val = W.gens.length
      · have hpm : m.val - 1 < W.gens.length := by omega
        simp only [hmK, hpm, ↓reduceDIte, det2_def, Prod.fst_neg, Prod.snd_neg]
        have hpos := hW_lt ⟨0, hKpos⟩ ⟨W.gens.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        simp only [det2_def, Fin.getElem_fin] at hpos
        have heq1 : (W.gens[m.val - 1]'hpm) = W.gens[W.gens.length - 1]'(by omega) := by
          congr 1; omega
        have heq2 : (W.gens[m.val - W.gens.length]'(by omega)) = W.gens[0]'hKpos := by
          congr 1; omega
        rw [heq1, heq2]; linarith
      · have hpm : ¬(m.val - 1 < W.gens.length) := by omega
        simp only [hmK, hpm, ↓reduceDIte, det2_def, Prod.fst_neg, Prod.snd_neg]
        have hpos := hW_lt ⟨m.val - 1 - W.gens.length, by omega⟩ ⟨m.val - W.gens.length, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        simp only [det2_def, Fin.getElem_fin] at hpos; linarith

/-- Core geometric invariants of a strictly slope-ordered probability Lorenz polygon with at least
two generators: vertex membership, edge steps, outward-normal supporting half-planes, strict
interiority of `(1/2, 1/2)`, positive squared edge lengths, and strictly convex corner turns. -/
theorem poly_geom_basics (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j]) :
    let K := W.gens.length
    have hKpos : 0 < K := by omega
    (∀ m : Fin (2 * K), polyVert W m ∈ W.hull) ∧
    (∀ m : Fin (2 * K), polyVert W (polyNext K hKpos m) - polyVert W m = polyEdge W m) ∧
    (∀ m : Fin (2 * K), ∀ r ∈ W.hull, dot2 (polyNormOut W m) (r - polyVert W m) ≤ 0) ∧
    (∀ m : Fin (2 * K), 0 < dot2 (polyNormOut W m) (polyVert W m - (1 / 2, 1 / 2))) ∧
    (∀ m : Fin (2 * K), 0 < dot2 (polyEdge W m) (polyEdge W m)) ∧
    (∀ m : Fin (2 * K), 0 < det2 (polyEdge W (polyPrev K hKpos m)) (polyEdge W m)) := by
  intro K _
  refine ⟨fun m => W.sum_smul_mem_hull (polyVCoeff_mem_Icc K m),
    polyVert_next_sub_eq W hK, ?_, polyNormOut_center_pos W hK hW_lt, ?_,
    polyEdge_prev_det2_pos W hK hW_lt⟩
  · intro m r hr
    rcases hr with ⟨c, hc, rfl⟩
    have hsub : (∑ i : Fin K, c i • W.gens[i]) - polyVert W m =
        ∑ i : Fin K, (c i - polyVCoeff K m i) • W.gens[i] := by
      unfold polyVert; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
    rw [hsub, dot2_sum_right]
    exact Finset.sum_nonpos fun i _ => polyNormOut_coeff_term_nonpos W hW_lt m i (hc i)
  · intro m
    have hpos_nz : ∀ v : ℝ × ℝ, v ≠ (0, 0) → 0 < dot2 v v := fun v hnz => by
      simp only [dot2_def]
      by_contra hle
      have h0 : v.1 * v.1 + v.2 * v.2 = 0 := le_antisymm (not_lt.mp hle) (by nlinarith)
      exact hnz (Prod.ext (by nlinarith) (by nlinarith))
    unfold polyEdge
    split_ifs with hm
    · exact hpos_nz _ (by simpa only [Fin.getElem_fin] using hW_nz ⟨m.val, hm⟩)
    · refine hpos_nz _ fun hneg => ?_
      have hnz := hW_nz ⟨m.val - W.gens.length, by omega⟩
      simp only [Fin.getElem_fin] at hnz
      exact hnz (Prod.ext (neg_eq_zero.mp (congrArg Prod.fst hneg))
        (neg_eq_zero.mp (congrArg Prod.snd hneg)))

/-- Shifting an outward-normal dot product from `polyPrev` to vertex `m`: since `polyNormOut` is
orthogonal to the previous edge, `⟨n_{prev}, r - v_m⟩ = ⟨n_{prev}, r - v_{prev}⟩`. -/
theorem polyNormOut_prev_sub_vert_eq (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) (r : ℝ × ℝ) :
    dot2 (polyNormOut W (polyPrev W.gens.length (by omega) m)) (r - polyVert W m) =
      dot2 (polyNormOut W (polyPrev W.gens.length (by omega) m))
        (r - polyVert W (polyPrev W.gens.length (by omega) m)) := by
  have hKpos : 0 < W.gens.length := by omega
  have hprev_eq := polyNext_polyPrev W.gens.length hKpos m
  have hvp : polyVert W m - polyVert W (polyPrev W.gens.length hKpos m) =
      polyEdge W (polyPrev W.gens.length hKpos m) := by
    have := (poly_geom_basics W hK hW_nz hW_lt).2.1 (polyPrev W.gens.length hKpos m)
    rwa [hprev_eq] at this
  have hdiff : r - polyVert W (polyPrev W.gens.length hKpos m) =
      (r - polyVert W m) + polyEdge W (polyPrev W.gens.length hKpos m) := by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      ← congrArg Prod.fst hvp, ← congrArg Prod.snd hvp] <;> ring
  have horth : dot2 (polyNormOut W (polyPrev W.gens.length hKpos m))
      (polyEdge W (polyPrev W.gens.length hKpos m)) = 0 := by
    unfold polyNormOut; simp only [dot2_def]; ring
  rw [hdiff, dot2_add_right, horth, add_zero]

private theorem polyVCoeff_next_eq_of_ne {K : ℕ} (hK : 0 < K) (m : Fin (2 * K)) (i : Fin K)
    (hine : i.val ≠ (if m.val < K then m.val else m.val - K)) :
    polyVCoeff K (polyNext K hK m) i = polyVCoeff K m i := by
  unfold polyVCoeff
  by_cases hm : m.val < K
  · simp only [hm, ↓reduceIte] at hine ⊢
    have hnext : (polyNext K hK m).val = m.val + 1 := by
      simp only [polyNext]; exact Nat.mod_eq_of_lt (by omega)
    rw [hnext]
    by_cases h2 : m.val + 1 < K
    · have hiff : i.val < m.val + 1 ↔ i.val < m.val := by omega
      simp only [h2, hiff, ↓reduceIte]
    · have hlt : i.val < m.val := by omega
      have hmeq : m.val + 1 = K := by omega
      simp only [hmeq, Nat.sub_self, Nat.zero_le, hlt, lt_irrefl, ↓reduceIte]
  · simp only [hm, ↓reduceIte] at hine ⊢
    by_cases hwrap : m.val + 1 = 2 * K
    · have hnext : (polyNext K hK m).val = 0 := by simp only [polyNext, hwrap, Nat.mod_self]
      rw [hnext]
      have hnot : ¬(m.val - K ≤ i.val) := by omega
      simp only [hK, Nat.not_lt_zero, hnot, ↓reduceIte]
    · have hnext : (polyNext K hK m).val = m.val + 1 := by
        simp only [polyNext]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnext]
      have hge2 : ¬(m.val + 1 < K) := by omega
      have hiff : m.val + 1 - K ≤ i.val ↔ m.val - K ≤ i.val := by omega
      simp only [hge2, hiff, ↓reduceIte]

/-- Every point on boundary edge `m` of a strict-slope Lorenz polygon `W` has a unique `[0, 1]`
generator-coefficient vector, lying linearly between vertex `m` and vertex `polyNext m`. -/
theorem poly_boundary_unique (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) {c : Fin W.gens.length → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (hbd : dot2 (polyNormOut W m) ((∑ i, c i • W.gens[i]) - polyVert W m) = 0) :
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      ∀ i, c i = (1 - s) * polyVCoeff W.gens.length m i +
        s * polyVCoeff W.gens.length (polyNext W.gens.length (by omega) m) i) ∧
    (∀ c' : Fin W.gens.length → ℝ, (∀ i, 0 ≤ c' i ∧ c' i ≤ 1) →
      (∑ i, c' i • W.gens[i]) = (∑ i, c i • W.gens[i]) → c' = c) := by
  let K := W.gens.length
  have hKpos : 0 < K := by omega
  have hforce : ∀ (d : Fin K → ℝ), (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      dot2 (polyNormOut W m) ((∑ i, d i • W.gens[i]) - polyVert W m) = 0 →
      ∀ i : Fin K, i.val ≠ (if m.val < K then m.val else m.val - K) →
        d i = polyVCoeff K m i := by
    intro d hd h0 i hi_ne
    have hsub : (∑ j : Fin K, d j • W.gens[j]) - polyVert W m =
        ∑ j : Fin K, (d j - polyVCoeff K m j) • W.gens[j] := by
      unfold polyVert
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
    rw [hsub, dot2_sum_right] at h0
    have hterm_np : ∀ j : Fin K,
        dot2 (polyNormOut W m) ((d j - polyVCoeff K m j) • W.gens[j]) ≤ 0 := fun j =>
      polyNormOut_coeff_term_nonpos W hW_lt m j (hd j)
    have hi_zero : dot2 (polyNormOut W m) ((d i - polyVCoeff K m i) • W.gens[i]) = 0 := by
      have hsum_neg :
          ∑ j : Fin K, -(dot2 (polyNormOut W m) ((d j - polyVCoeff K m j) • W.gens[j])) = 0 := by
        rw [Finset.sum_neg_distrib, h0, neg_zero]
      have hge := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => neg_nonneg.mpr (hterm_np j)).mp
        hsum_neg i (Finset.mem_univ i)
      linarith
    rw [dot2_smul_right, polyNormOut_dot_gen W m i] at hi_zero
    have hdet_ne : (if h : m.val < K then det2 W.gens[i] W.gens[m.val]
        else det2 (W.gens[m.val - K]'(by omega)) W.gens[i]) ≠ 0 := by
      split_ifs with hm
      · simp only [hm, ↓reduceIte] at hi_ne
        let jm : Fin K := ⟨m.val, hm⟩
        rcases lt_or_gt_of_ne hi_ne with hlt | hgt
        · exact (hW_lt i jm hlt).ne'
        · have hpos := hW_lt jm i hgt
          simp only [det2_def, jm, Fin.getElem_fin] at hpos ⊢
          linarith
      · simp only [hm, ↓reduceIte] at hi_ne
        let jm : Fin K := ⟨m.val - K, by omega⟩
        rcases lt_or_gt_of_ne hi_ne with hlt | hgt
        · have hpos := hW_lt i jm hlt
          simp only [det2_def, jm, Fin.getElem_fin] at hpos ⊢
          linarith
        · exact (hW_lt jm i hgt).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi_zero).resolve_right hdet_ne)
  let kIdx : Fin K := ⟨if m.val < K then m.val else m.val - K, by split_ifs <;> omega⟩
  have hfc := hforce c hc hbd
  constructor
  · refine ⟨if m.val < K then c kIdx else 1 - c kIdx, ?_, ?_, fun i => ?_⟩
    · split_ifs
      · exact (hc kIdx).1
      · linarith [(hc kIdx).2]
    · split_ifs
      · exact (hc kIdx).2
      · linarith [(hc kIdx).1]
    · by_cases hi : i = kIdx
      · subst hi
        by_cases hm : m.val < K
        · have hnext : (polyNext K hKpos m).val = m.val + 1 := by
            simp only [polyNext]
            exact Nat.mod_eq_of_lt (by omega)
          have hvc0 : polyVCoeff K m kIdx = 0 := by
            unfold polyVCoeff
            simp only [hm, kIdx, ↓reduceIte, lt_irrefl]
          have hvc1 : polyVCoeff K (polyNext K hKpos m) kIdx = 1 := by
            unfold polyVCoeff
            rw [hnext]
            by_cases h2 : m.val + 1 < K
            · simp only [hm, h2, kIdx, Nat.lt_succ_self, ↓reduceIte]
            · have : m.val + 1 = K := by omega
              simp only [hm, this, Nat.sub_self, Nat.zero_le, kIdx, lt_irrefl, ↓reduceIte]
          change c kIdx = (1 - if m.val < K then c kIdx else 1 - c kIdx) * polyVCoeff K m kIdx +
            (if m.val < K then c kIdx else 1 - c kIdx) * polyVCoeff K (polyNext K hKpos m) kIdx
          simp only [hm, ↓reduceIte, hvc0, hvc1, mul_zero, mul_one, zero_add]
        · have hvc0 : polyVCoeff K m kIdx = 1 := by
            unfold polyVCoeff
            simp only [hm, kIdx, ↓reduceIte, le_rfl]
          have hvc1 : polyVCoeff K (polyNext K hKpos m) kIdx = 0 := by
            unfold polyVCoeff
            by_cases hwrap : m.val + 1 = 2 * K
            · have hnext : (polyNext K hKpos m).val = 0 := by
                simp only [polyNext, hwrap, Nat.mod_self]
              rw [hnext]
              simp only [hKpos, Nat.not_lt_zero, ↓reduceIte]
            · have hnext : (polyNext K hKpos m).val = m.val + 1 := by
                simp only [polyNext]
                exact Nat.mod_eq_of_lt (by omega)
              rw [hnext]
              have hge2 : ¬(m.val + 1 < K) := by omega
              have hnot : ¬(m.val + 1 - K ≤ m.val - K) := by omega
              simp only [hm, hge2, kIdx, hnot, ↓reduceIte]
          change c kIdx = (1 - if m.val < K then c kIdx else 1 - c kIdx) * polyVCoeff K m kIdx +
            (if m.val < K then c kIdx else 1 - c kIdx) * polyVCoeff K (polyNext K hKpos m) kIdx
          simp only [hm, ↓reduceIte, hvc0, hvc1, mul_one, mul_zero, add_zero]
          ring
      · have hine : i.val ≠ (if m.val < K then m.val else m.val - K) := fun h => hi (Fin.ext h)
        change c i = (1 - if m.val < K then c kIdx else 1 - c kIdx) * polyVCoeff K m i +
          (if m.val < K then c kIdx else 1 - c kIdx) * polyVCoeff K (polyNext K hKpos m) i
        rw [polyVCoeff_next_eq_of_ne hKpos m i hine, hfc i hine]
        ring
  · intro c' hc' hsum_eq
    have hfc' := hforce c' hc' (hsum_eq ▸ hbd)
    ext i
    by_cases hi : i = kIdx
    · subst hi
      have hdiff0 : (c' kIdx - c kIdx) • W.gens[kIdx] = (0, 0) := by
        have hsum_sub : ∑ j : Fin K, (c' j - c j) • W.gens[j] = (0, 0) := by
          simp_rw [sub_smul]
          rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
          rfl
        rw [← hsum_sub]
        refine (Finset.sum_eq_single (f := fun j : Fin K => (c' j - c j) • W.gens[j]) kIdx
          (fun j _ hjk => ?_) (fun h => absurd (Finset.mem_univ _) h)).symm
        have hjne : j.val ≠ (if m.val < K then m.val else m.val - K) := fun h => hjk (Fin.ext h)
        rw [hfc j hjne, hfc' j hjne, sub_self, zero_smul]
      have h1 : (c' kIdx - c kIdx) * W.gens[kIdx].1 = 0 := congrArg Prod.fst hdiff0
      have h2 : (c' kIdx - c kIdx) * W.gens[kIdx].2 = 0 := congrArg Prod.snd hdiff0
      by_contra hne
      have hsub_ne : c' kIdx - c kIdx ≠ 0 := sub_ne_zero.mpr hne
      exact hW_nz kIdx (Prod.ext ((mul_eq_zero.mp h1).resolve_left hsub_ne)
        ((mul_eq_zero.mp h2).resolve_left hsub_ne))
    · have hine : i.val ≠ (if m.val < K then m.val else m.val - K) := fun h => hi (Fin.ext h)
      rw [hfc i hine, hfc' i hine]

/-- Cramer decomposition of any planar vector `u` in the rotated basis of two edges `e₁, e₂`. -/
theorem poly_cone_decomp (e₁ e₂ u : ℝ × ℝ) :
    det2 e₁ e₂ • u = dot2 u e₁ • (e₂.2, -e₂.1) + (-dot2 u e₂) • (e₁.2, -e₁.1) := by
  ext <;> simp only [det2_def, dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

private theorem poly_dir_zero_case (W : LorenzPolygon)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    {u : ℝ × ℝ} (hu : u ≠ (0, 0)) (i : Fin W.gens.length) (hi0 : dot2 u W.gens[i] = 0) :
    ∃ (m : Fin (2 * W.gens.length)) (c : ℝ), 0 < c ∧ u = c • polyNormOut W m := by
  let K := W.gens.length
  have hprop : ∃ c : ℝ, c ≠ 0 ∧ u = c • (W.gens[i].2, -W.gens[i].1) := by
    by_cases h1 : W.gens[i].1 ≠ 0
    · refine ⟨-u.2 / W.gens[i].1, ?_, ?_⟩
      · intro h0
        have hu2 : u.2 = 0 := by
          have hneg := (div_eq_zero_iff.mp h0).resolve_right h1
          linarith
        simp only [dot2_def, hu2, zero_mul, add_zero] at hi0
        exact hu (Prod.ext ((mul_eq_zero.mp hi0).resolve_right h1) hu2)
      · ext
        · simp only [Prod.smul_fst, smul_eq_mul]
          simp only [dot2_def] at hi0
          field_simp [h1]
          linarith
        · simp only [Prod.smul_snd, smul_eq_mul]
          field_simp [h1]
    · push Not at h1
      have h2 : W.gens[i].2 ≠ 0 := fun h2 => hW_nz i (Prod.ext h1 h2)
      refine ⟨u.1 / W.gens[i].2, ?_, ?_⟩
      · intro h0
        have hu1 : u.1 = 0 := (div_eq_zero_iff.mp h0).resolve_right h2
        simp only [dot2_def, hu1, zero_mul, zero_add] at hi0
        exact hu (Prod.ext hu1 ((mul_eq_zero.mp hi0).resolve_right h2))
      · ext
        · simp only [Prod.smul_fst, smul_eq_mul]
          field_simp [h2]
        · simp only [Prod.smul_snd, smul_eq_mul, h1, neg_zero, mul_zero]
          simp only [dot2_def, h1, mul_zero, zero_add] at hi0
          exact (mul_eq_zero.mp hi0).resolve_right h2
  obtain ⟨c, hc_ne, huc⟩ := hprop
  rcases lt_or_gt_of_ne hc_ne with hneg | hpos
  · refine ⟨⟨K + i.val, by omega⟩, -c, by linarith, ?_⟩
    rw [huc]
    unfold polyNormOut polyEdge
    have hnot : ¬(K + i.val < W.gens.length) := by omega
    simp only [hnot, ↓reduceDIte]
    have hge : (W.gens[K + i.val - W.gens.length]'(by omega)) = W.gens[i] := by
      congr 1
      omega
    rw [hge]
    ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> ring
  · refine ⟨⟨i.val, by omega⟩, c, hpos, ?_⟩
    rw [huc]
    unfold polyNormOut polyEdge
    have hlt : i.val < W.gens.length := i.isLt
    simp only [hlt, ↓reduceDIte]
    rfl

private theorem poly_dir_mono_pos (W : LorenzPolygon)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {u : ℝ × ℝ} (hu : u.1 < 0 ∧ 0 < u.2) {i j : Fin W.gens.length} (hij : i < j)
    (hipos : 0 < dot2 u W.gens[i]) : 0 < dot2 u W.gens[j] := by
  have hlt := hW_lt i j hij
  have hid : W.gens[i].1 * dot2 u W.gens[j] - W.gens[j].1 * dot2 u W.gens[i] =
      u.2 * det2 W.gens[i] W.gens[j] := by simp only [dot2_def, det2_def]; ring
  by_cases hi10 : W.gens[i].1 = 0
  · have hj10 : W.gens[j].1 = 0 := by
      simp only [det2_def, hi10, zero_mul, zero_sub] at hlt
      nlinarith [W.gen_snd_nonneg i, W.gen_fst_nonneg j]
    have hj2p : 0 < W.gens[j].2 := by
      rcases (W.gen_snd_nonneg j).eq_or_lt with h0 | hp
      · exact absurd (Prod.ext hj10 h0.symm) (hW_nz j)
      · exact hp
    simp only [dot2_def, hj10, mul_zero, zero_add]
    exact mul_pos hu.2 hj2p
  · have hi1p : 0 < W.gens[i].1 := lt_of_le_of_ne (W.gen_fst_nonneg i) (Ne.symm hi10)
    nlinarith [W.gen_fst_nonneg j]

private theorem polyEdge_prev_val_lt (W : LorenzPolygon) {n : ℕ} (hn0 : 0 < n)
    (hnK : n ≤ W.gens.length) :
    polyEdge W (polyPrev W.gens.length (by omega) ⟨n, by omega⟩) = W.gens[n - 1]'(by omega) := by
  unfold polyEdge polyPrev
  have hp : (n + 2 * W.gens.length - 1) % (2 * W.gens.length) = n - 1 := by
    have : n + 2 * W.gens.length - 1 = (n - 1) + 2 * W.gens.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hlt : n - 1 < W.gens.length := by omega
  simp only [hp, hlt, ↓reduceDIte]

/-- Directional normal-cone partition of `ℝ² \ {0}` for a strict-slope Lorenz polygon: every
nonzero direction `u` either is a positive multiple of some outward edge normal `polyNormOut W m`
or lies strictly inside the open normal cone of some vertex `m`. -/
theorem poly_dir_region (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {u : ℝ × ℝ} (hu : u ≠ (0, 0)) :
    (∃ (m : Fin (2 * W.gens.length)) (c : ℝ), 0 < c ∧ u = c • polyNormOut W m) ∨
    (∃ m : Fin (2 * W.gens.length),
      0 < dot2 u (polyEdge W (polyPrev W.gens.length (by omega) m)) ∧
      dot2 u (polyEdge W m) < 0) := by
  set K := W.gens.length
  have hKpos : 0 < K := by omega
  by_cases hzero : ∃ i : Fin K, dot2 u W.gens[i] = 0
  · obtain ⟨i, hi0⟩ := hzero
    exact Or.inl (poly_dir_zero_case W hW_nz hu i hi0)
  · push Not at hzero
    right
    by_cases hall_neg : ∀ i : Fin K, dot2 u W.gens[i] < 0
    · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · unfold polyEdge polyPrev
        have hp : (0 + 2 * W.gens.length - 1) % (2 * W.gens.length) = 2 * W.gens.length - 1 := by
          rw [zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hnot : ¬(2 * W.gens.length - 1 < W.gens.length) := by omega
        simp only [hp, hnot, ↓reduceDIte, dot2_def, Prod.fst_neg, Prod.snd_neg]
        have h := hall_neg ⟨2 * W.gens.length - 1 - W.gens.length, by omega⟩
        simp only [dot2_def, Fin.getElem_fin] at h
        linarith
      · unfold polyEdge
        have h0lt : 0 < W.gens.length := hKpos
        simp only [h0lt, ↓reduceDIte]
        exact hall_neg ⟨0, hKpos⟩
    · by_cases hall_pos : ∀ i : Fin K, 0 < dot2 u W.gens[i]
      · refine ⟨⟨K, by omega⟩, ?_, ?_⟩
        · rw [polyEdge_prev_val_lt W hKpos le_rfl]
          exact hall_pos ⟨W.gens.length - 1, by omega⟩
        · unfold polyEdge
          have hnot : ¬(K < W.gens.length) := by omega
          simp only [hnot, ↓reduceDIte, dot2_def, Prod.fst_neg, Prod.snd_neg]
          have hge : (W.gens[K - W.gens.length]'(by omega)) = W.gens[0]'hKpos := by
            congr 1
            omega
          rw [hge]
          have h := hall_pos ⟨0, hKpos⟩
          simp only [dot2_def, Fin.getElem_fin] at h
          linarith
      · push Not at hall_neg hall_pos
        obtain ⟨iPos, hiPos⟩ := hall_neg
        obtain ⟨iNeg, hiNeg⟩ := hall_pos
        have hiPos' : 0 < dot2 u W.gens[iPos] := lt_of_le_of_ne hiPos (Ne.symm (hzero iPos))
        have hiNeg' : dot2 u W.gens[iNeg] < 0 := lt_of_le_of_ne hiNeg (hzero iNeg)
        have hmixed : (u.1 < 0 ∧ 0 < u.2) ∨ (0 < u.1 ∧ u.2 < 0) := by
          rcases lt_or_ge u.1 0 with hu1 | hu1 <;> rcases lt_or_ge u.2 0 with hu2 | hu2
          · exfalso
            simp only [dot2_def] at hiPos'
            nlinarith [W.gen_fst_nonneg iPos, W.gen_snd_nonneg iPos]
          · by_cases hu20 : u.2 = 0
            · exfalso
              simp only [dot2_def, hu20, zero_mul, add_zero] at hiPos'
              nlinarith [W.gen_fst_nonneg iPos]
            · exact Or.inl ⟨hu1, lt_of_le_of_ne hu2 (Ne.symm hu20)⟩
          · by_cases hu10 : u.1 = 0
            · exfalso
              simp only [dot2_def, hu10, zero_mul, zero_add] at hiPos'
              nlinarith [W.gen_snd_nonneg iPos]
            · exact Or.inr ⟨lt_of_le_of_ne hu1 (Ne.symm hu10), hu2⟩
          · exfalso
            simp only [dot2_def] at hiNeg'
            nlinarith [W.gen_fst_nonneg iNeg, W.gen_snd_nonneg iNeg]
        have hfind_transition : ∀ (v : ℝ × ℝ), (v.1 < 0 ∧ 0 < v.2) →
            (∀ i : Fin K, dot2 v W.gens[i] ≠ 0) →
            (∃ i : Fin K, 0 < dot2 v W.gens[i]) → (∃ i : Fin K, dot2 v W.gens[i] < 0) →
            ∃ (k : Fin K), 0 < k.val ∧ dot2 v W.gens[(⟨k.val - 1, by omega⟩ : Fin K)] < 0 ∧
              0 < dot2 v W.gens[k] := by
          intro v hv hv0 ⟨ip, hip⟩ ⟨in_, hin⟩
          have hne : (Finset.univ.filter fun i : Fin K => 0 < dot2 v W.gens[i]).Nonempty :=
            ⟨ip, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip⟩⟩
          let k := (Finset.univ.filter fun i : Fin K => 0 < dot2 v W.gens[i]).min' hne
          have hk_pos : 0 < dot2 v W.gens[k] := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have hk_gt0 : 0 < k.val := by
            by_contra h0
            have hk0 : k.val = 0 := by omega
            by_cases heq : in_ = k
            · rw [heq] at hin
              linarith
            · have hlt : k < in_ := by
                change k.val < in_.val
                have : in_.val ≠ 0 := fun h => heq (Fin.ext (by omega))
                omega
              linarith [poly_dir_mono_pos W hW_nz hW_lt hv hlt hk_pos]
          refine ⟨k, hk_gt0, ?_, hk_pos⟩
          let km1 : Fin K := ⟨k.val - 1, by omega⟩
          change dot2 v W.gens[km1] < 0
          by_contra hge
          have hpos' : 0 < dot2 v W.gens[km1] :=
            lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (hv0 km1))
          have hmem : km1 ∈ Finset.univ.filter (fun i : Fin K => 0 < dot2 v W.gens[i]) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos'⟩
          have hle := Finset.min'_le _ km1 hmem
          have : k.val ≤ k.val - 1 := hle
          omega
        rcases hmixed with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
        · obtain ⟨k, hk_gt0, hprev_neg, hk_pos⟩ :=
            hfind_transition u ⟨hu1, hu2⟩ hzero ⟨iPos, hiPos'⟩ ⟨iNeg, hiNeg'⟩
          refine ⟨⟨K + k.val, by omega⟩, ?_, ?_⟩
          · unfold polyEdge polyPrev
            have hp : (K + k.val + 2 * W.gens.length - 1) % (2 * W.gens.length) =
                W.gens.length + k.val - 1 := by
              have : K + k.val + 2 * W.gens.length - 1 =
                  (W.gens.length + k.val - 1) + 2 * W.gens.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hnot : ¬(W.gens.length + k.val - 1 < W.gens.length) := by omega
            simp only [hp, hnot, ↓reduceDIte, dot2_def, Prod.fst_neg, Prod.snd_neg]
            let km1 : Fin K := ⟨k.val - 1, by omega⟩
            have heq : (W.gens[W.gens.length + k.val - 1 - W.gens.length]'(by omega)) =
                W.gens[km1] := by
              congr 1
              simp only [km1]
              omega
            rw [heq]
            simp only [dot2_def] at hprev_neg
            linarith
          · unfold polyEdge
            have hnot : ¬(K + k.val < W.gens.length) := by omega
            simp only [hnot, ↓reduceDIte, dot2_def, Prod.fst_neg, Prod.snd_neg]
            have heq : (W.gens[K + k.val - W.gens.length]'(by omega)) = W.gens[k] := by
              congr 1
              omega
            rw [heq]
            simp only [dot2_def] at hk_pos
            linarith
        · obtain ⟨k, hk_gt0, hprev_neg, hk_pos⟩ :=
            hfind_transition (-u.1, -u.2) ⟨by linarith, by linarith⟩
              (fun i h => hzero i (by
                simp only [dot2_def] at h ⊢
                linarith))
              ⟨iNeg, by
                simp only [dot2_def] at hiNeg' ⊢
                linarith⟩
              ⟨iPos, by
                simp only [dot2_def] at hiPos' ⊢
                linarith⟩
          refine ⟨⟨k.val, by omega⟩, ?_, ?_⟩
          · rw [polyEdge_prev_val_lt W hk_gt0 k.isLt.le]
            simp only [dot2_def, Fin.getElem_fin] at hprev_neg ⊢
            linarith
          · unfold polyEdge
            have hlt : k.val < W.gens.length := k.isLt
            simp only [hlt, ↓reduceDIte]
            simp only [dot2_def, Fin.getElem_fin] at hk_pos ⊢
            linarith

/-- Outward-normal half-plane characterization of the hull of a strictly slope-ordered Lorenz
polygon with at least two generators. -/
theorem poly_hull_iff_normOut (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j]) (p : ℝ × ℝ) :
    p ∈ W.hull ↔ ∀ m : Fin (2 * W.gens.length), dot2 (polyNormOut W m) (p - polyVert W m) ≤ 0 := by
  have hbasics := poly_geom_basics W hK hW_nz hW_lt
  constructor
  · exact fun hp m => hbasics.2.2.1 m p hp
  · intro hall
    rw [W.mem_hull_iff_forall_dot2_le]
    intro u
    by_cases hu : u = (0, 0)
    · rw [hu]; simp only [dot2_def, zero_mul, add_zero]
      exact Finset.sum_nonneg fun i _ => le_max_left _ _
    · rcases poly_dir_region W hK hW_nz hW_lt hu with ⟨m, c, hc, rfl⟩ | ⟨m, h1, h2⟩
      · have hle := hall m
        have hv := W.dot2_le_supportFn (hbasics.1 m) (c • polyNormOut W m)
        simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at hle hv ⊢
        nlinarith
      · let K := W.gens.length
        have hKpos : 0 < K := by omega
        have hdet_pos := hbasics.2.2.2.2.2 m
        have hdec := poly_cone_decomp (polyEdge W (polyPrev K hKpos m)) (polyEdge W m) u
        have hle_m := hall m
        have hle_p : dot2 (polyNormOut W (polyPrev K hKpos m)) (p - polyVert W m) ≤ 0 := by
          rw [polyNormOut_prev_sub_vert_eq W hK hW_nz hW_lt m p]
          exact hall (polyPrev K hKpos m)
        have hdot_le_v : dot2 u (p - polyVert W m) ≤ 0 := by
          have hmul : det2 (polyEdge W (polyPrev K hKpos m)) (polyEdge W m) *
              dot2 u (p - polyVert W m) =
              dot2 u (polyEdge W (polyPrev K hKpos m)) * dot2 (polyNormOut W m) (p - polyVert W m) +
              (-dot2 u (polyEdge W m)) *
                dot2 (polyNormOut W (polyPrev K hKpos m)) (p - polyVert W m) := by
            have hfst := congrArg Prod.fst hdec
            have hsnd := congrArg Prod.snd hdec
            unfold polyNormOut
            simp only [dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] at hfst hsnd ⊢
            linear_combination (p - polyVert W m).1 * hfst + (p - polyVert W m).2 * hsnd
          have hnonpos : det2 (polyEdge W (polyPrev K hKpos m)) (polyEdge W m) *
              dot2 u (p - polyVert W m) ≤ 0 := by
            rw [hmul]
            have hp1 := mul_nonpos_of_nonneg_of_nonpos h1.le hle_m
            have hp2 : (-dot2 u (polyEdge W m)) *
                dot2 (polyNormOut W (polyPrev K hKpos m)) (p - polyVert W m) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) hle_p
            linarith
          exact nonpos_of_mul_nonpos_right hnonpos hdet_pos
        have hv := W.dot2_le_supportFn (hbasics.1 m) u
        simp only [dot2_def, Prod.fst_sub, Prod.snd_sub] at hdot_le_v hv ⊢
        linarith

end Cslib.Analysis.Convex.LorenzHull
