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
with strictly increasing generator slopes (`exists_strictSlope_lorenzPolygon`,
`exists_strictSlope_equiv_lorenzPolygon`), and develops the cyclic `2 * K`-vertex / `2 * K`-edge
geometry, outward-normal half-plane characterization, boundary-face coefficient uniqueness, and
directional normal-cone decomposition supporting piecewise-affine Euclidean projections
([SteinbergerZhang2026], Section 5, Lemma 4, pp. 4–5).

## Main definitions

* `Cslib.Analysis.Convex.LorenzHull.AffineFun`: planar affine functional `a * t.1 + b * t.2 + c`.
* `Cslib.Analysis.Convex.LorenzHull.polyVCoeff`, `polyNext`, `polyPrev`, `polyVert`, `polyEdge`,
  `polyNormOut`: cyclic boundary vertices, edge vectors, and outward normals of a strict-slope
  Lorenz polygon.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.exists_strictSlope_lorenzPolygon`,
  `exists_strictSlope_equiv_lorenzPolygon`: reduction of any probability Lorenz polygon to a
  hull-equivalent strictly slope-ordered polygon and generator classification map.
* `Cslib.Analysis.Convex.LorenzHull.polyVert_mem_hull`, `polyVert_next_sub_eq`,
  `polyNormOut_dot_sub_nonpos`, `polyNormOut_center_pos`, `polyEdge_dot_self_pos`,
  `polyEdge_prev_det2_pos`: cyclic boundary, outward-normal, and strict corner-turn invariants.
* `Cslib.Analysis.Convex.LorenzHull.poly_boundary_exists_seg`, `poly_boundary_coeff_unique`:
  boundary-edge segment representation and coefficient uniqueness.
* `Cslib.Analysis.Convex.LorenzHull.poly_dir_region`, `poly_hull_iff_normOut`: directional
  normal-cone partition and outward-normal half-plane characterization of the hull.

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Section 5, Lemma 4, pp. 4–5.
-/

public section

open scoped BigOperators

namespace Cslib.Analysis.Convex.LorenzHull

private theorem sum_coords_pos {v : ℝ × ℝ} (hv : 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) :
    0 < v.1 + v.2 := by
  by_contra hle
  have h1 : v.1 = 0 := by linarith [hv.1, hv.2.1]
  have h2 : v.2 = 0 := by linarith [hv.1, hv.2.1]
  exact hv.2.2 (Prod.ext h1 h2)

private theorem exists_pos_smul_of_det2_eq_zero {a b : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a ≠ (0, 0)) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0))
    (hdet : det2 a b = 0) : ∃ c : ℝ, 0 < c ∧ b = c • a := by
  have haS := sum_coords_pos ha
  have hbS := sum_coords_pos hb
  refine ⟨(b.1 + b.2) / (a.1 + a.2), div_pos hbS haS, Prod.ext ?_ ?_⟩ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    simp only [det2_def] at hdet <;>
    field_simp [haS.ne'] <;> linarith

private theorem det2_eq_zero_dot2_sign {a b u : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a ≠ (0, 0)) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0))
    (hdet : det2 a b = 0) :
    max 0 (dot2 u (a + b)) = max 0 (dot2 u a) + max 0 (dot2 u b) := by
  obtain ⟨c, hc, rfl⟩ := exists_pos_smul_of_det2_eq_zero ha hb hdet
  rw [dot2_add_right, dot2_smul_right]
  rcases le_total 0 (dot2 u a) with h | h
  · rw [max_eq_right (by nlinarith), max_eq_right h, max_eq_right (by nlinarith)]
  · rw [max_eq_left (by nlinarith), max_eq_left h, max_eq_left (by nlinarith), add_zero]

private theorem det2_pos_of_det2_eq_zero_left {a b c : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a ≠ (0, 0)) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0))
    (hab : det2 a b = 0) (hbc : 0 < det2 b c) : 0 < det2 a c := by
  obtain ⟨t, ht, rfl⟩ := exists_pos_smul_of_det2_eq_zero ha hb hab
  have h : det2 (t • a) c = t * det2 a c := by
    simp only [det2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [h] at hbc
  exact pos_of_mul_pos_right hbc ht.le

private theorem det2_pos_trans_le {a b c : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0))
    (hc : 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c ≠ (0, 0))
    (hab : 0 < det2 a b) (hbc : 0 ≤ det2 b c) : 0 < det2 a c := by
  have hbS := sum_coords_pos hb
  have hcS := sum_coords_pos hc
  have hid : (b.1 + b.2) * det2 a c = (c.1 + c.2) * det2 a b + (a.1 + a.2) * det2 b c := by
    simp only [det2_def]; ring
  have hpos : 0 < (b.1 + b.2) * det2 a c := by rw [hid]; nlinarith [ha.1, ha.2]
  exact pos_of_mul_pos_right hpos hbS.le

private theorem det2_eq_zero_of_collinear_right {a b rep : ℝ × ℝ}
    (hrep : 0 ≤ rep.1 ∧ 0 ≤ rep.2 ∧ rep ≠ (0, 0))
    (ha : det2 a rep = 0) (hb : det2 b rep = 0) : det2 a b = 0 := by
  have hrS := sum_coords_pos hrep
  have hid : (rep.1 + rep.2) * det2 a b = (b.1 + b.2) * det2 a rep - (a.1 + a.2) * det2 b rep := by
    simp only [det2_def]; ring
  rw [ha, hb, mul_zero, mul_zero, sub_self] at hid
  exact (mul_eq_zero.mp hid).resolve_left hrS.ne'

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
    unfold mergeSlopeGroupsGo; split_ifs
    · rw [ih, List.append_assoc, List.singleton_append]
    · simp only [List.flatten_cons, ih, List.singleton_append]

private theorem mergeSlopeGroupsGo_length_le (rep : ℝ × ℝ) (cur vs : List (ℝ × ℝ)) :
    (mergeSlopeGroupsGo rep cur vs).length ≤ vs.length + 1 := by
  classical
  induction vs generalizing rep cur with
  | nil => simp only [mergeSlopeGroupsGo, List.length_singleton, List.length_nil, le_rfl]
  | cons v vs ih =>
    unfold mergeSlopeGroupsGo; split_ifs
    · exact (ih rep (cur ++ [v])).trans (by simp only [List.length_cons]; omega)
    · have := ih v [v]; simp only [List.length_cons]; omega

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
      have ht := ih (List.cons_ne_nil _ _) fun w hw => hmem w (List.mem_cons_of_mem a hw)
      simp only [List.sum_cons, Prod.fst_add, Prod.snd_add]
      refine ⟨add_nonneg ha.1 ht.1, add_nonneg ha.2.1 ht.2.1, fun h0 => ?_⟩
      have h1 : a.1 + (b :: t').sum.1 = 0 := by
        simpa only [List.sum_cons, Prod.fst_add] using congrArg Prod.fst h0
      have h2 : a.2 + (b :: t').sum.2 = 0 := by
        simpa only [List.sum_cons, Prod.snd_add] using congrArg Prod.snd h0
      exact ha.2.2 (Prod.ext (by linarith [ha.1, ht.1]) (by linarith [ha.2.1, ht.2.1]))

private def det2RightHom (a : ℝ × ℝ) : (ℝ × ℝ) →+ ℝ where
  toFun := det2 a
  map_zero' := by simp only [det2_def, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self]
  map_add' x y := by simp only [det2_def, Prod.fst_add, Prod.snd_add]; ring

private def det2LeftHom (b : ℝ × ℝ) : (ℝ × ℝ) →+ ℝ where
  toFun a := det2 a b
  map_zero' := by simp only [det2_def, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_self]
  map_add' x y := by simp only [det2_def, Prod.fst_add, Prod.snd_add]; ring

private theorem det2_sum_right {a : ℝ × ℝ} (l : List (ℝ × ℝ)) :
    det2 a l.sum = (l.map fun b => det2 a b).sum := by
  simpa only [det2RightHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, List.map_id, Function.comp_def,
    id_eq] using (List.sum_map_hom l id (det2RightHom a)).symm

private theorem det2_sum_left (l : List (ℝ × ℝ)) (b : ℝ × ℝ) :
    det2 l.sum b = (l.map fun a => det2 a b).sum := by
  simpa only [det2LeftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, List.map_id, Function.comp_def,
    id_eq] using (List.sum_map_hom l id (det2LeftHom b)).symm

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

private theorem mergeSlopeGroupsGo_props (rep : ℝ × ℝ) (cur vs : List (ℝ × ℝ))
    (hrep : 0 ≤ rep.1 ∧ 0 ≤ rep.2 ∧ rep ≠ (0, 0))
    (hcur_ne : cur ≠ [])
    (hcur : ∀ w ∈ cur, 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0) ∧ det2 w rep = 0)
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0))
    (hrep_vs : ∀ v ∈ vs, slopeLe rep v) (hvs_pw : vs.Pairwise slopeLe) :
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
    exact ⟨fun G hG => (List.mem_singleton.mp hG) ▸
      ⟨hcur_ne, fun v hv => ⟨(hcur v hv).1, (hcur v hv).2.1, (hcur v hv).2.2.1⟩, hcur_col⟩,
      List.pairwise_singleton _ _⟩
  | cons v vs ih =>
    have hv := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ w ∈ vs, 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0) :=
      fun w hw => hvs w (List.mem_cons_of_mem v hw)
    rcases List.pairwise_cons.mp hvs_pw with ⟨hv_vs, hvs_pw'⟩
    unfold mergeSlopeGroupsGo; split_ifs with hdet
    · have hcur' : ∀ w ∈ cur ++ [v], 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0) ∧ det2 w rep = 0 := by
        intro w hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · exact hcur w hw1
        · rw [List.mem_singleton.mp hw2]
          exact ⟨hv.1, hv.2.1, hv.2.2, by simp only [det2_def] at hdet ⊢; linarith⟩
      exact ih rep (cur ++ [v]) hrep (List.append_ne_nil_of_left_ne_nil hcur_ne _) hcur' hvs'
        (fun w hw => hrep_vs w (List.mem_cons_of_mem v hw)) hvs_pw'
        fun a ha b hb => det2_eq_zero_of_collinear_right hrep (hcur' a ha).2.2.2 (hcur' b hb).2.2.2
    · have hlt_rv : 0 < det2 rep v := lt_of_le_of_ne
        (by have := hrep_vs v (List.mem_cons_self ..); simp only [slopeLe, det2_def] at this ⊢;
            linarith) (Ne.symm hdet)
      have hrec := ih v [v] hv (List.cons_ne_nil _ _)
        (fun w hw => by rw [List.mem_singleton.mp hw]; exact ⟨hv.1, hv.2.1, hv.2.2, det2_self _⟩)
        hvs' hv_vs hvs_pw' (fun a ha b hb => by
          rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]; exact det2_self _)
      refine ⟨fun G hG => (List.mem_cons.mp hG).elim
          (· ▸ ⟨hcur_ne, fun w hw => ⟨(hcur w hw).1, (hcur w hw).2.1, (hcur w hw).2.2.1⟩,
            hcur_col⟩) (hrec.1 G),
        List.pairwise_cons.mpr ⟨fun G hG a ha b hb => ?_, hrec.2⟩⟩
      have haP := hcur a ha
      have hlt_av := det2_pos_of_det2_eq_zero_left ⟨haP.1, haP.2.1, haP.2.2.1⟩ hrep haP.2.2.2 hlt_rv
      have hb_fl : b ∈ v :: vs := by
        simpa only [mergeSlopeGroupsGo_flatten, List.singleton_append] using
          List.mem_flatten.mpr ⟨G, hG, hb⟩
      rcases List.mem_cons.mp hb_fl with rfl | hb_vs
      · exact hlt_av
      · exact det2_pos_trans_le ⟨haP.1, haP.2.1⟩ hv (hvs' b hb_vs) hlt_av
          (by have := hv_vs b hb_vs; simp only [slopeLe, det2_def] at this ⊢; linarith)

private theorem collinear_group_supportFn_eq (u : ℝ × ℝ) :
    ∀ {G : List (ℝ × ℝ)}, G ≠ [] → (∀ v ∈ G, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) →
      (∀ v ∈ G, ∀ w ∈ G, det2 v w = 0) →
      (G.map fun v => max 0 (dot2 u v)).sum = max 0 (dot2 u G.sum)
  | [], hne, _, _ => absurd rfl hne
  | [a], _, _, _ => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  | a :: b :: t', _, hmem, hdet0 => by
    have ht_mem : ∀ w ∈ b :: t', 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0) :=
      fun w hw => hmem w (List.mem_cons_of_mem a hw)
    rw [List.map_cons, List.sum_cons, List.sum_cons,
      collinear_group_supportFn_eq u (List.cons_ne_nil _ _) ht_mem fun x hx y hy =>
        hdet0 x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)]
    refine (det2_eq_zero_dot2_sign (hmem a (List.mem_cons_self ..))
      (list_sum_nonneg_nonzero (List.cons_ne_nil _ _) ht_mem) ?_).symm
    rw [det2_sum_right]
    exact List.sum_eq_zero fun _ hz => by
      rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      exact hdet0 a (List.mem_cons_self ..) y (List.mem_cons_of_mem a hy)

private theorem det2_sum_pos {G₁ G₂ : List (ℝ × ℝ)} (h1 : G₁ ≠ []) (h2 : G₂ ≠ [])
    (hlt : ∀ v ∈ G₁, ∀ w ∈ G₂, 0 < det2 v w) : 0 < det2 G₁.sum G₂.sum := by
  rw [det2_sum_left]
  refine list_sum_pos_of_pos (mt List.map_eq_nil_iff.mp h1) fun _ hx => ?_
  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
  rw [det2_sum_right]
  exact list_sum_pos_of_pos (mt List.map_eq_nil_iff.mp h2) fun _ hy => by
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hlt a ha b hb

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
      have hG_all : (G.filter fun v => decide (det2 v G.sum = 0)) = G :=
        List.filter_eq_self.mpr fun v hv => decide_eq_true <| by
          rw [det2_sum_right]; exact List.sum_eq_zero fun z hz => by
            rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
            exact (hmem G (List.mem_cons_self ..)).2.2 v hv w hw
      have hrest_nil : (rest.flatten.filter fun v => decide (det2 v G.sum = 0)) = [] :=
        List.filter_eq_nil_iff.mpr fun v hv hdec => by
          rcases List.mem_flatten.mp hv with ⟨G', hG', hvG'⟩
          have hpos : 0 < det2 G.sum v := by
            rw [det2_sum_left]
            exact list_sum_pos_of_pos (mt List.map_eq_nil_iff.mp (hmem G (List.mem_cons_self ..)).1)
              fun z hz => by
                rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
                exact hG_rest G' hG' w hw v hvG'
          have h0 := of_decide_eq_true hdec
          simp only [det2_def] at hpos h0; linarith
      rw [hG_all, hrest_nil, List.sum_nil, add_zero]
  | j + 1, G :: rest, hidx, hmem, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨hG_rest, hpw_rest⟩
      rw [List.flatten_cons, List.filter_append, List.sum_append]
      have hj : j < rest.length := by simp only [List.length_cons] at hidx; omega
      simp only [List.getElem_cons_succ]
      have hG_nil : (G.filter fun v => decide (det2 v (rest[j]'hj).sum = 0)) = [] :=
        List.filter_eq_nil_iff.mpr fun v hv hdec => by
          have hGj := List.getElem_mem hj
          have hpos : 0 < det2 v (rest[j]'hj).sum := by
            rw [det2_sum_right]
            exact list_sum_pos_of_pos
              (mt List.map_eq_nil_iff.mp (hmem _ (List.mem_cons_of_mem G hGj)).1)
              fun z hz => by
                rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
                exact hG_rest _ hGj v hv w hw
          exact hpos.ne' (of_decide_eq_true hdec)
      rw [hG_nil, List.sum_nil, zero_add]
      exact filter_flatten_groups_sum j rest hj
        (fun X hX => hmem X (List.mem_cons_of_mem G hX)) hpw_rest

/-- Every probability Lorenz polygon `L` admits a hull-equivalent polygon `W` with at most
`L.gens.length` strictly slope-ordered nonzero generators such that every nonzero generator of `L`
is collinear with a generator of `W` and filtering `L.gens` by collinearity with `W.gens[k]` sums
to `W.gens[k]`. -/
theorem exists_strictSlope_lorenzPolygon (L : LorenzPolygon) :
    ∃ W : LorenzPolygon,
      W.gens.length ≤ L.gens.length ∧
      W.hull = L.hull ∧
      (∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0)) ∧
      (∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j]) ∧
      (∀ v ∈ L.gens, v ≠ (0, 0) → ∃ k : Fin W.gens.length, det2 v W.gens[k] = 0) ∧
      (∀ k : Fin W.gens.length, open scoped Classical in
        (L.gens.filter fun v => decide (det2 v W.gens[k] = 0)).sum = W.gens[k]) := by
  classical
  obtain ⟨s, hs_len, hs_prop, hs_mem, hs_sum, hs_pw, hs_supp, hs_filt⟩ :=
    exists_slopeSorted_nonzero_gens L
  cases hs_eq : s with
  | nil => exact absurd (congrArg Prod.fst (hs_eq ▸ hs_sum)) zero_ne_one
  | cons v₀ vs =>
    let groups := mergeSlopeGroups (v₀ :: vs)
    have hflat : groups.flatten = v₀ :: vs := by
      simpa only [groups, mergeSlopeGroups, List.singleton_append] using
        mergeSlopeGroupsGo_flatten v₀ [v₀] vs
    have hv₀ := hs_prop v₀ (hs_eq ▸ List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp (hs_eq ▸ hs_pw)
    have hprops := mergeSlopeGroupsGo_props v₀ [v₀] vs hv₀ (List.cons_ne_nil _ _)
      (fun w hw => by rw [List.mem_singleton.mp hw]; exact ⟨hv₀.1, hv₀.2.1, hv₀.2.2, det2_self _⟩)
      (fun w hw => hs_prop w (hs_eq ▸ List.mem_cons_of_mem v₀ hw)) hpw'.1 hpw'.2
    have hG_sum : ∀ G ∈ groups, 0 ≤ G.sum.1 ∧ 0 ≤ G.sum.2 ∧ G.sum ≠ (0, 0) := fun G hG =>
      list_sum_nonneg_nonzero (hprops.1 G hG).1 (hprops.1 G hG).2.1
    let W : LorenzPolygon :=
      { gens := groups.map List.sum
        nonneg := fun w hw => by
          rcases List.mem_map.mp hw with ⟨G, hG, rfl⟩
          exact ⟨(hG_sum G hG).1, (hG_sum G hG).2.1⟩
        sum_eq := by rw [← List.sum_flatten, hflat, ← hs_eq, hs_sum] }
    have hW_len : W.gens.length ≤ L.gens.length := by
      rw [hs_eq, List.length_cons] at hs_len
      simpa only [W, List.length_map, groups, mergeSlopeGroups] using
        (mergeSlopeGroupsGo_length_le v₀ [v₀] vs).trans hs_len
    have hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j] :=
      fun i j hij => List.pairwise_iff_getElem.mp (List.pairwise_map.mpr
        (hprops.2.imp_of_mem fun {G₁ G₂} hG₁ hG₂ hlt =>
          det2_sum_pos (hprops.1 G₁ hG₁).1 (hprops.1 G₂ hG₂).1 hlt) :
        W.gens.Pairwise fun x y => 0 < det2 x y) i.val j.val i.isLt j.isLt hij
    have hW_hull : W.hull = L.hull := (LorenzPolygon.hull_eq_iff_supportFn_eq W L).mpr fun u => by
      rw [LorenzPolygon.supportFn_eq_list_sum, ← hs_supp u, hs_eq, ← hflat,
        List.map_flatten, List.sum_flatten]
      simpa only [W, List.map_map, Function.comp_def, groups, mergeSlopeGroups] using
        congrArg List.sum (List.map_congr_left fun G hG => (collinear_group_supportFn_eq u
          (hprops.1 G hG).1 (hprops.1 G hG).2.1 (hprops.1 G hG).2.2).symm)
    refine ⟨W, hW_len, hW_hull, fun i => by
        rcases List.mem_map.mp (List.getElem_mem i.isLt) with ⟨G, hG, hEq⟩
        exact hEq ▸ (hG_sum G hG).2.2,
      hW_lt, fun v hv hne => ?_, fun k => ?_⟩
    · rcases List.mem_flatten.mp (hflat.symm ▸ hs_eq ▸ hs_mem v hv hne) with ⟨G, hG, hvG⟩
      obtain ⟨idx, hidx, hGeq⟩ := List.mem_iff_getElem.mp hG
      refine ⟨⟨idx, (List.length_map _).symm ▸ hidx⟩, ?_⟩
      change det2 v ((groups.map List.sum)[idx]'_) = 0
      rw [List.getElem_map, hGeq, det2_sum_right]
      exact List.sum_eq_zero fun _ hz => by
        rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
        exact (hprops.1 G hG).2.2 v hvG w hw
    · have hk_lt : k.val < groups.length := by simpa only [W, List.length_map] using k.isLt
      rw [← hs_filt _, show s = groups.flatten from hs_eq.trans hflat.symm,
        show W.gens[k] = groups[k.val].sum from List.getElem_map _]
      exact filter_flatten_groups_sum k.val groups hk_lt hprops.1 hprops.2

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
  obtain ⟨W, hW_len, hW_hull, hW_nz, hW_lt, hex_cls, hW_filt⟩ := exists_strictSlope_lorenzPolygon L
  have huniq : ∀ {v : ℝ × ℝ}, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0) →
      ∀ k₁ k₂ : Fin W.gens.length, det2 v W.gens[k₁] = 0 → det2 v W.gens[k₂] = 0 → k₁ = k₂ :=
    fun hv k₁ k₂ h1 h2 => by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · linarith [det2_pos_of_det2_eq_zero_left hv ⟨W.gen_fst_nonneg k₁, W.gen_snd_nonneg k₁,
          hW_nz k₁⟩ h1 (hW_lt k₁ k₂ hlt)]
      · rfl
      · linarith [det2_pos_of_det2_eq_zero_left hv ⟨W.gen_fst_nonneg k₂, W.gen_snd_nonneg k₂,
          hW_nz k₂⟩ h2 (hW_lt k₂ k₁ hgt)]
  let cls : Fin L.gens.length → Option (Fin W.gens.length) := fun j =>
    if h : L.gens[j] = (0, 0) then none
    else some (Classical.choose (hex_cls L.gens[j] (List.getElem_mem j.isLt) h))
  have hcls_iff : ∀ (j : Fin L.gens.length) (k : Fin W.gens.length),
      cls j = some k ↔ L.gens[j] ≠ (0, 0) ∧ det2 L.gens[j] W.gens[k] = 0 := fun j k => by
    dsimp only [cls]; split_ifs with h0
    · exact ⟨False.elim, fun ⟨hne, _⟩ => absurd h0 hne⟩
    · refine ⟨fun h => (Option.some.inj h) ▸
          ⟨h0, Classical.choose_spec (hex_cls L.gens[j] (List.getElem_mem j.isLt) h0)⟩,
        fun ⟨_, hdet⟩ => ?_⟩
      exact congrArg some (huniq ⟨L.gen_fst_nonneg j, L.gen_snd_nonneg j, h0⟩ _ k
        (Classical.choose_spec (hex_cls L.gens[j] (List.getElem_mem j.isLt) h0)) hdet)
  refine ⟨W, cls, hW_len, hW_hull, hW_nz, hW_lt, fun j hnone => by
      dsimp only [cls] at hnone
      split_ifs at hnone with h0
      exact h0, fun k => ?_⟩
  rw [← hW_filt k]
  have hmap : (∑ j : Fin L.gens.length, if cls j = some k then L.gens[j] else (0, 0)) =
      (L.gens.map fun v => if det2 v W.gens[k] = 0 then v else (0, 0)).sum := by
    conv_rhs => rw [← List.ofFn_getElem (xs := L.gens)]
    rw [List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [Function.comp_def]
    by_cases h0 : L.gens[j] = (0, 0)
    · have hne : cls j ≠ some k := fun hc => ((hcls_iff j k).mp hc).1 h0
      rw [ite_eq_right fun hc => absurd hc hne]
      have h0' : L.gens[j.val] = (0, 0) := h0
      simp only [h0', ite_self]
    · by_cases hc : cls j = some k
      · have hd : det2 L.gens[j.val] W.gens[k.val] = 0 := ((hcls_iff j k).mp hc).2
        simp only [Fin.getElem_fin, eq_true hc, eq_true hd, ↓reduceIte]
      · have hd : det2 L.gens[j.val] W.gens[k.val] ≠ 0 :=
          fun hd => hc ((hcls_iff j k).mpr ⟨h0, hd⟩)
        simp only [Fin.getElem_fin, eq_false hc, eq_false hd, ↓reduceIte]
  rw [hmap]
  have hzero_sum : ((L.gens.filter fun a => decide ¬det2 a W.gens[k] = 0).map
      fun _ => (0 : ℝ × ℝ)).sum = 0 :=
    List.sum_eq_zero fun _ hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
  simpa only [Prod.mk_zero_zero, List.map_id, id_eq, hzero_sum, add_zero] using
    List.sum_map_ite (fun v => det2 v W.gens[k] = 0) id (fun _ => (0 : ℝ × ℝ)) L.gens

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

/-- Membership characterization for `AffineFun.geHalfplane`. -/
@[simp, scoped grind =]
theorem AffineFun.mem_geHalfplane (f : AffineFun) (u : ℝ) (t : ℝ × ℝ) :
    (f.geHalfplane u).mem t ↔ u ≤ f.eval t := by
  simp only [AffineHalfplane.mem, geHalfplane, eval]
  constructor <;> intro h <;> linarith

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
  simp only [AffineFun.linComb3, AffineFun.eval]; ring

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

private theorem polyPrev_val_zero {K : ℕ} (hK : 0 < K) :
    (polyPrev K hK ⟨0, by omega⟩).val = 2 * K - 1 := by
  simp only [polyPrev, zero_add]; exact Nat.mod_eq_of_lt (by omega)

private theorem polyPrev_val_pos {K : ℕ} (hK : 0 < K) {m : Fin (2 * K)} (hm : 0 < m.val) :
    (polyPrev K hK m).val = m.val - 1 := by
  simp only [polyPrev]
  rw [show m.val + 2 * K - 1 = (m.val - 1) + 2 * K by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem polyNext_polyPrev (K : ℕ) (hK : 0 < K) (m : Fin (2 * K)) :
    polyNext K hK (polyPrev K hK m) = m := by
  ext
  simp only [polyNext]
  by_cases hm0 : m.val = 0
  · have hm : m = ⟨0, by omega⟩ := Fin.ext hm0
    rw [hm, polyPrev_val_zero hK, show 2 * K - 1 + 1 = 2 * K by omega, Nat.mod_self]
  · rw [polyPrev_val_pos hK (by omega), show m.val - 1 + 1 = m.val by omega,
      Nat.mod_eq_of_lt m.isLt]

/-- Boundary vertex `m` of a strict-slope Lorenz polygon `W`. -/
@[expose] def polyVert (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ × ℝ :=
  ∑ i : Fin W.gens.length, polyVCoeff W.gens.length m i • W.gens[i]

/-- Oriented cyclic boundary edge vector `m` of `W`. -/
@[expose] def polyEdge (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ × ℝ :=
  if h : m.val < W.gens.length then W.gens[m.val] else -(W.gens[m.val - W.gens.length]'(by omega))

/-- Outward normal vector `(e.2, -e.1)` to boundary edge `m` of `W`. -/
@[expose] def polyNormOut (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ × ℝ :=
  ((polyEdge W m).2, -(polyEdge W m).1)

/-- Opposite boundary edge `K + k` equals the negation of generator `k`. -/
theorem polyEdge_add_length (W : LorenzPolygon) (k : Fin W.gens.length) :
    polyEdge W ⟨W.gens.length + k.val, by omega⟩ = -W.gens[k] := by
  unfold polyEdge
  have hnot : ¬(W.gens.length + k.val < W.gens.length) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 2; omega

/-- Opposite outward normal `K + k` equals the negation of outward normal `k`. -/
theorem polyNormOut_add_length (W : LorenzPolygon) (k : Fin W.gens.length) :
    polyNormOut W ⟨W.gens.length + k.val, by omega⟩ = -polyNormOut W ⟨k.val, by omega⟩ := by
  unfold polyNormOut
  rw [polyEdge_add_length]
  unfold polyEdge
  simp only [k.isLt, ↓reduceDIte]
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, Fin.getElem_fin]

private theorem polyEdge_prev_zero (W : LorenzPolygon) (hK : 0 < W.gens.length) :
    polyEdge W (polyPrev W.gens.length hK ⟨0, by omega⟩) =
      -(W.gens[W.gens.length - 1]'(by omega)) := by
  have hval := polyPrev_val_zero hK
  unfold polyEdge
  split_ifs with h
  · omega
  · congr 2; omega

private theorem polyEdge_prev_lt (W : LorenzPolygon) {n : ℕ} (hn0 : 0 < n)
    (hnK : n ≤ W.gens.length) :
    polyEdge W (polyPrev W.gens.length (by omega) ⟨n, by omega⟩) = W.gens[n - 1]'(by omega) := by
  have hval := polyPrev_val_pos (K := W.gens.length) (by omega) (m := ⟨n, by omega⟩) hn0
  dsimp only at hval
  unfold polyEdge
  split_ifs with h
  · congr 1
  · omega

private theorem polyEdge_prev_gt (W : LorenzPolygon) {n : ℕ} (hnK : W.gens.length < n)
    (hn2 : n < 2 * W.gens.length) :
    polyEdge W (polyPrev W.gens.length (by omega) ⟨n, hn2⟩) =
      -(W.gens[n - 1 - W.gens.length]'(by omega)) := by
  have hval := polyPrev_val_pos (K := W.gens.length) (by omega) (m := ⟨n, hn2⟩)
    (by change 0 < n; omega)
  dsimp only at hval
  unfold polyEdge
  split_ifs with h
  · omega
  · congr 2; omega

private theorem gen_ne_zero_of_strictSlope (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (i : Fin W.gens.length) : W.gens[i] ≠ (0, 0) := by
  intro h0
  by_cases hi : i.val = 0
  · have h := hW_lt i ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    rw [h0] at h; simp only [det2_def, zero_mul, sub_self, lt_self_iff_false] at h
  · have h := hW_lt ⟨0, by omega⟩ i (Fin.mk_lt_mk.mpr (by omega))
    rw [h0] at h; simp only [det2_def, mul_zero, sub_self, lt_self_iff_false] at h

private theorem polyNormOut_dot_gen (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (i : Fin W.gens.length) :
    dot2 (polyNormOut W m) W.gens[i] =
      if h : m.val < W.gens.length then det2 W.gens[i] W.gens[m.val]
      else det2 (W.gens[m.val - W.gens.length]'(by omega)) W.gens[i] := by
  unfold polyNormOut polyEdge
  split_ifs <;> simp only [dot2_def, det2_def, Prod.fst_neg, Prod.snd_neg] <;> ring

private theorem polyNormOut_coeff_term_nonpos (W : LorenzPolygon)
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
      · rw [show W.gens[i] = W.gens[m.val] by rw [Fin.getElem_fin]; congr 1; exact heq.symm,
          det2_self, mul_zero]
      · have hpos := hW_lt jm i hgt
        exact mul_nonpos_of_nonneg_of_nonpos hci.1
          (by simp only [det2_def, jm, Fin.getElem_fin] at hpos ⊢; linarith)
  · simp only [hm, ↓reduceIte, ↓reduceDIte]
    let jm : Fin W.gens.length := ⟨m.val - W.gens.length, by omega⟩
    by_cases hi : m.val - W.gens.length ≤ i.val
    · simp only [hi, ↓reduceIte]
      rcases eq_or_lt_of_le hi with heq | hgt
      · rw [show (W.gens[m.val - W.gens.length]'(by omega)) = W.gens[i] by congr 1,
          det2_self, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hci.2]) (hW_lt jm i hgt).le
    · simp only [hi, ↓reduceIte, sub_zero]
      have hpos := hW_lt i jm (not_le.mp hi)
      exact mul_nonpos_of_nonneg_of_nonpos hci.1
        (by simp only [det2_def, jm, Fin.getElem_fin] at hpos ⊢; linarith)

private theorem polyVCoeff_next_eq_of_ne {K : ℕ} (hK : 0 < K) (m : Fin (2 * K)) (i : Fin K)
    (hine : i.val ≠ (if m.val < K then m.val else m.val - K)) :
    polyVCoeff K (polyNext K hK m) i = polyVCoeff K m i := by
  unfold polyVCoeff
  by_cases hm : m.val < K
  · simp only [hm, ↓reduceIte] at hine ⊢
    rw [show (polyNext K hK m).val = m.val + 1 from Nat.mod_eq_of_lt (by omega)]
    by_cases h2 : m.val + 1 < K
    · simp only [h2, show i.val < m.val + 1 ↔ i.val < m.val by omega, ↓reduceIte]
    · simp only [show m.val + 1 = K by omega, Nat.sub_self, Nat.zero_le,
        show i.val < m.val by omega, lt_irrefl, ↓reduceIte]
  · simp only [hm, ↓reduceIte] at hine ⊢
    by_cases hwrap : m.val + 1 = 2 * K
    · rw [show (polyNext K hK m).val = 0 by simp only [polyNext, hwrap, Nat.mod_self]]
      simp only [hK, Nat.not_lt_zero, show ¬(m.val - K ≤ i.val) by omega, ↓reduceIte]
    · rw [show (polyNext K hK m).val = m.val + 1 from Nat.mod_eq_of_lt (by omega)]
      simp only [show ¬(m.val + 1 < K) by omega,
        show m.val + 1 - K ≤ i.val ↔ m.val - K ≤ i.val by omega, ↓reduceIte]

private theorem polyVCoeff_next_at_edge {K : ℕ} (hK : 0 < K) (m : Fin (2 * K)) :
    let k : Fin K := ⟨if m.val < K then m.val else m.val - K, by split_ifs <;> omega⟩
    polyVCoeff K m k = (if m.val < K then 0 else 1) ∧
    polyVCoeff K (polyNext K hK m) k = (if m.val < K then 1 else 0) := by
  intro k
  unfold polyVCoeff
  by_cases hm : m.val < K
  · refine ⟨by simp only [hm, k, ↓reduceIte, lt_irrefl], ?_⟩
    rw [show (polyNext K hK m).val = m.val + 1 from Nat.mod_eq_of_lt (by omega)]
    by_cases h2 : m.val + 1 < K
    · simp only [hm, h2, k, Nat.lt_succ_self, ↓reduceIte]
    · simp only [hm, show m.val + 1 = K by omega, Nat.sub_self, Nat.zero_le, k, lt_irrefl,
        ↓reduceIte]
  · refine ⟨by simp only [hm, k, ↓reduceIte, le_rfl], ?_⟩
    by_cases hwrap : m.val + 1 = 2 * K
    · rw [show (polyNext K hK m).val = 0 by simp only [polyNext, hwrap, Nat.mod_self]]
      simp only [hm, hK, Nat.not_lt_zero, ↓reduceIte]
    · rw [show (polyNext K hK m).val = m.val + 1 from Nat.mod_eq_of_lt (by omega)]
      simp only [hm, show ¬(m.val + 1 < K) by omega, k, show ¬(m.val + 1 - K ≤ m.val - K) by omega,
        ↓reduceIte]

/-- Every cyclic boundary vertex `polyVert W m` belongs to `W.hull`. -/
theorem polyVert_mem_hull (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    polyVert W m ∈ W.hull :=
  W.sum_smul_mem_hull (polyVCoeff_mem_Icc W.gens.length m)

/-- Consecutive cyclic boundary vertices differ by `polyEdge W m`. -/
theorem polyVert_next_sub_eq (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (m : Fin (2 * W.gens.length)) :
    polyVert W (polyNext W.gens.length (by omega) m) - polyVert W m = polyEdge W m := by
  let K := W.gens.length
  have hKpos : 0 < K := by omega
  let k : Fin K := ⟨if m.val < K then m.val else m.val - K, by split_ifs <;> omega⟩
  have hne : ∀ i : Fin K, i ≠ k →
      polyVCoeff K (polyNext K hKpos m) i • W.gens[i] - polyVCoeff K m i • W.gens[i] = 0 :=
    fun i hi => by
      rw [polyVCoeff_next_eq_of_ne hKpos m i (fun h => hi (Fin.ext h)), sub_self]
  unfold polyVert
  rw [← Finset.sum_sub_distrib,
    Finset.sum_eq_single k (fun i _ hi => hne i hi) (fun h => absurd (Finset.mem_univ k) h)]
  obtain ⟨h0, h1⟩ := polyVCoeff_next_at_edge hKpos m
  rw [h0, h1]
  unfold polyEdge
  by_cases hm : m.val < W.gens.length
  · simp only [hm, K, k, ↓reduceIte, ↓reduceDIte, one_smul, zero_smul, sub_zero, Fin.getElem_fin]
  · simp only [hm, K, k, ↓reduceIte, ↓reduceDIte, zero_smul, one_smul, zero_sub, Fin.getElem_fin]

/-- Outward edge normals support `W.hull` at the corresponding boundary vertex. -/
theorem polyNormOut_dot_sub_nonpos (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) {r : ℝ × ℝ} (hr : r ∈ W.hull) :
    dot2 (polyNormOut W m) (r - polyVert W m) ≤ 0 := by
  rcases hr with ⟨c, hc, rfl⟩
  have hsub : (∑ i : Fin W.gens.length, c i • W.gens[i]) - polyVert W m =
      ∑ i : Fin W.gens.length, (c i - polyVCoeff W.gens.length m i) • W.gens[i] := by
    unfold polyVert; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [hsub, dot2_sum_right]
  exact Finset.sum_nonpos fun i _ => polyNormOut_coeff_term_nonpos W hW_lt m i (hc i)

/-- The center `(1/2, 1/2)` lies strictly in the interior of every outward-normal half-plane. -/
theorem polyNormOut_center_pos (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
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
  refine Finset.sum_pos' (fun i _ => ?_) ?_
  · have hnp := polyNormOut_coeff_term_nonpos W hW_lt m i (ci := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [dot2_smul_right] at hnp ⊢; linarith
  · let idx : Fin W.gens.length := ⟨if m.val < W.gens.length then m.val else m.val - W.gens.length,
      by split_ifs <;> omega⟩
    let i₀ : Fin W.gens.length := if idx.val = 0 then ⟨1, by omega⟩ else ⟨0, hKpos⟩
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [dot2_smul_right, polyNormOut_dot_gen W m i₀]
    unfold polyVCoeff
    by_cases hm : m.val < W.gens.length
    · by_cases hm0 : m.val = 0
      · have hi₀ : i₀ = ⟨1, by omega⟩ := by simp only [i₀, idx, hm0, hKpos, ↓reduceIte]
        have hpos := hW_lt ⟨0, hKpos⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        rw [hi₀]
        simp only [hm0, hKpos, ↓reduceIte, ↓reduceDIte, show ¬(1 < 0) by omega,
          det2_def, Fin.getElem_fin] at hpos ⊢
        nlinarith
      · have hi₀ : i₀ = ⟨0, hKpos⟩ := by simp only [i₀, idx, hm, hm0, ↓reduceIte]
        have hpos := hW_lt ⟨0, hKpos⟩ ⟨m.val, hm⟩ (Fin.mk_lt_mk.mpr (by omega))
        rw [hi₀]
        simp only [hm, ↓reduceIte, ↓reduceDIte, show 0 < m.val by omega,
          det2_def, Fin.getElem_fin] at hpos ⊢
        nlinarith
    · by_cases hmk : m.val - W.gens.length = 0
      · have hi₀ : i₀ = ⟨1, by omega⟩ := by simp only [i₀, idx, hm, hmk, ↓reduceIte]
        have hpos := hW_lt ⟨0, hKpos⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        rw [hi₀]
        simp only [hm, hmk, Nat.zero_le, ↓reduceIte, ↓reduceDIte,
          det2_def, Fin.getElem_fin] at hpos ⊢
        nlinarith
      · have hi₀ : i₀ = ⟨0, hKpos⟩ := by simp only [i₀, idx, hm, hmk, ↓reduceIte]
        have hpos := hW_lt ⟨0, hKpos⟩ ⟨m.val - W.gens.length, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        rw [hi₀]
        simp only [hm, ↓reduceIte, ↓reduceDIte,
          show ¬(m.val - W.gens.length ≤ 0) by omega, det2_def, Fin.getElem_fin] at hpos ⊢
        nlinarith

/-- Every boundary edge of a strict-slope polygon with at least two generators has strictly
positive squared Euclidean length. -/
theorem polyEdge_dot_self_pos (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) :
    0 < dot2 (polyEdge W m) (polyEdge W m) := by
  have hpos_nz : ∀ v : ℝ × ℝ, v ≠ (0, 0) → 0 < dot2 v v := fun v hnz => by
    simp only [dot2_def]
    by_contra hle
    have h0 : v.1 * v.1 + v.2 * v.2 = 0 := le_antisymm (not_lt.mp hle) (by nlinarith)
    exact hnz (Prod.ext (by nlinarith) (by nlinarith))
  unfold polyEdge; split_ifs with hm
  · exact hpos_nz _ (gen_ne_zero_of_strictSlope W hK hW_lt ⟨m.val, hm⟩)
  · exact hpos_nz _ fun hneg => gen_ne_zero_of_strictSlope W hK hW_lt
      ⟨m.val - W.gens.length, by omega⟩
      (Prod.ext (neg_eq_zero.mp (congrArg Prod.fst hneg))
        (neg_eq_zero.mp (congrArg Prod.snd hneg)))

/-- Adjacent boundary edges make a strictly positive counterclockwise turn. -/
theorem polyEdge_prev_det2_pos (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) :
    0 < det2 (polyEdge W (polyPrev W.gens.length (by omega) m)) (polyEdge W m) := by
  have hKpos : 0 < W.gens.length := by omega
  by_cases hm0 : m.val = 0
  · have hm : m = ⟨0, by omega⟩ := Fin.ext hm0
    rw [hm, polyEdge_prev_zero W hKpos]
    unfold polyEdge; simp only [hKpos, ↓reduceDIte, det2_def, Prod.fst_neg, Prod.snd_neg]
    have hpos := hW_lt ⟨0, hKpos⟩ ⟨W.gens.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    simp only [det2_def, Fin.getElem_fin] at hpos; linarith
  · by_cases hmK : m.val < W.gens.length
    · rw [show m = ⟨m.val, m.isLt⟩ from rfl, polyEdge_prev_lt W (by omega) hmK.le]
      unfold polyEdge; simp only [hmK, ↓reduceDIte]
      exact hW_lt ⟨m.val - 1, by omega⟩ ⟨m.val, hmK⟩ (Fin.mk_lt_mk.mpr (by omega))
    · by_cases hmeq : m.val = W.gens.length
      · rw [show m = ⟨W.gens.length, by omega⟩ from Fin.ext hmeq,
          polyEdge_prev_lt W hKpos le_rfl]
        unfold polyEdge
        simp only [lt_irrefl, ↓reduceDIte, Nat.sub_self, det2_def, Prod.fst_neg, Prod.snd_neg]
        have hpos := hW_lt ⟨0, hKpos⟩ ⟨W.gens.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        simp only [det2_def, Fin.getElem_fin] at hpos; linarith
      · rw [show m = ⟨m.val, m.isLt⟩ from rfl, polyEdge_prev_gt W (by omega) m.isLt]
        unfold polyEdge; simp only [hmK, ↓reduceDIte, det2_def, Prod.fst_neg, Prod.snd_neg]
        have hpos := hW_lt ⟨m.val - 1 - W.gens.length, by omega⟩ ⟨m.val - W.gens.length, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        simp only [det2_def, Fin.getElem_fin] at hpos; linarith

/-- Shifting an outward-normal dot product from `polyPrev` to vertex `m`: since `polyNormOut` is
orthogonal to the previous edge, `⟨n_{prev}, r - v_m⟩ = ⟨n_{prev}, r - v_{prev}⟩`. -/
theorem polyNormOut_prev_sub_vert_eq (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (m : Fin (2 * W.gens.length)) (r : ℝ × ℝ) :
    dot2 (polyNormOut W (polyPrev W.gens.length (by omega) m)) (r - polyVert W m) =
      dot2 (polyNormOut W (polyPrev W.gens.length (by omega) m))
        (r - polyVert W (polyPrev W.gens.length (by omega) m)) := by
  have hKpos : 0 < W.gens.length := by omega
  have hvp : polyVert W m - polyVert W (polyPrev W.gens.length hKpos m) =
      polyEdge W (polyPrev W.gens.length hKpos m) := by
    have := polyVert_next_sub_eq W hK (polyPrev W.gens.length hKpos m)
    rwa [polyNext_polyPrev W.gens.length hKpos m] at this
  have hdiff : r - polyVert W (polyPrev W.gens.length hKpos m) =
      (r - polyVert W m) + polyEdge W (polyPrev W.gens.length hKpos m) := by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      ← congrArg Prod.fst hvp, ← congrArg Prod.snd hvp] <;> ring
  have horth : dot2 (polyNormOut W (polyPrev W.gens.length hKpos m))
      (polyEdge W (polyPrev W.gens.length hKpos m)) = 0 := by
    unfold polyNormOut; simp only [dot2_def]; ring
  rw [hdiff, dot2_add_right, horth, add_zero]

private theorem poly_boundary_coeff_eq_of_ne (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) {d : Fin W.gens.length → ℝ}
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (h0 : dot2 (polyNormOut W m) ((∑ i, d i • W.gens[i]) - polyVert W m) = 0)
    (i : Fin W.gens.length)
    (hi_ne : i.val ≠ (if m.val < W.gens.length then m.val else m.val - W.gens.length)) :
    d i = polyVCoeff W.gens.length m i := by
  let K := W.gens.length
  have hsub : (∑ j : Fin K, d j • W.gens[j]) - polyVert W m =
      ∑ j : Fin K, (d j - polyVCoeff K m j) • W.gens[j] := by
    unfold polyVert; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
  rw [hsub, dot2_sum_right] at h0
  have hsum_neg : ∑ j : Fin K, -(dot2 (polyNormOut W m) ((d j - polyVCoeff K m j) • W.gens[j])) =
      0 := by rw [Finset.sum_neg_distrib, h0, neg_zero]
  have hi_zero : dot2 (polyNormOut W m) ((d i - polyVCoeff K m i) • W.gens[i]) = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      neg_nonneg.mpr (polyNormOut_coeff_term_nonpos W hW_lt m j (hd j))).mp hsum_neg i
      (Finset.mem_univ i)
    linarith
  rw [dot2_smul_right, polyNormOut_dot_gen W m i] at hi_zero
  have hdet_ne : (if h : m.val < W.gens.length then det2 W.gens[i] W.gens[m.val]
      else det2 (W.gens[m.val - W.gens.length]'(by omega)) W.gens[i]) ≠ 0 := by
    split_ifs with hm
    · simp only [hm, ↓reduceIte] at hi_ne
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · exact (hW_lt i ⟨m.val, hm⟩ hlt).ne'
      · have hpos := hW_lt ⟨m.val, hm⟩ i hgt
        simp only [det2_def, Fin.getElem_fin] at hpos ⊢
        linarith
    · simp only [hm, ↓reduceIte] at hi_ne
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · have hpos := hW_lt i ⟨m.val - W.gens.length, by omega⟩ hlt
        simp only [det2_def, Fin.getElem_fin] at hpos ⊢
        linarith
      · exact (hW_lt ⟨m.val - W.gens.length, by omega⟩ i hgt).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi_zero).resolve_right hdet_ne)

/-- Every point on boundary edge `m` of a strict-slope Lorenz polygon `W` has its generator
coefficients interpolating linearly between vertex `m` and vertex `polyNext m`. -/
theorem poly_boundary_exists_seg (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) {c : Fin W.gens.length → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (hbd : dot2 (polyNormOut W m) ((∑ i, c i • W.gens[i]) - polyVert W m) = 0) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      ∀ i, c i = (1 - s) * polyVCoeff W.gens.length m i +
        s * polyVCoeff W.gens.length (polyNext W.gens.length (by omega) m) i := by
  let K := W.gens.length
  have hKpos : 0 < K := by omega
  let kIdx : Fin K := ⟨if m.val < K then m.val else m.val - K, by split_ifs <;> omega⟩
  refine ⟨if m.val < K then c kIdx else 1 - c kIdx,
    by split_ifs <;> linarith [(hc kIdx).1, (hc kIdx).2],
    by split_ifs <;> linarith [(hc kIdx).1, (hc kIdx).2], fun i => ?_⟩
  by_cases hi : i = kIdx
  · subst hi
    obtain ⟨h0, h1⟩ := polyVCoeff_next_at_edge hKpos m
    rw [h0, h1]; split_ifs <;> ring
  · have hine : i.val ≠ (if m.val < K then m.val else m.val - K) := fun h => hi (Fin.ext h)
    rw [polyVCoeff_next_eq_of_ne hKpos m i hine,
      poly_boundary_coeff_eq_of_ne W hW_lt m hc hbd i hine]
    ring

/-- Every point on boundary edge `m` of a strict-slope Lorenz polygon `W` has a unique `[0, 1]`
generator-coefficient vector. -/
theorem poly_boundary_coeff_unique (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) {c c' : Fin W.gens.length → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hc' : ∀ i, 0 ≤ c' i ∧ c' i ≤ 1)
    (hbd : dot2 (polyNormOut W m) ((∑ i, c i • W.gens[i]) - polyVert W m) = 0)
    (hsum_eq : (∑ i, c' i • W.gens[i]) = (∑ i, c i • W.gens[i])) : c' = c := by
  let K := W.gens.length
  let kIdx : Fin K := ⟨if m.val < K then m.val else m.val - K, by split_ifs <;> omega⟩
  have hfc := poly_boundary_coeff_eq_of_ne W hW_lt m hc hbd
  have hfc' := poly_boundary_coeff_eq_of_ne W hW_lt m hc' (hsum_eq ▸ hbd)
  ext i
  by_cases hi : i = kIdx
  · subst hi
    have hdiff0 : (c' kIdx - c kIdx) • W.gens[kIdx] = 0 := by
      have hsum_sub : ∑ j : Fin K, (c' j - c j) • W.gens[j] = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
      rw [← hsum_sub]
      symm
      refine Finset.sum_eq_single kIdx (fun j _ hjk => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      have hjne : j.val ≠ (if m.val < K then m.val else m.val - K) := fun h => hjk (Fin.ext h)
      rw [hfc j hjne, hfc' j hjne, sub_self, zero_smul]
    by_contra hne
    have hsub_ne : c' kIdx - c kIdx ≠ 0 := sub_ne_zero.mpr hne
    exact gen_ne_zero_of_strictSlope W hK hW_lt kIdx (Prod.ext
      ((mul_eq_zero.mp (congrArg Prod.fst hdiff0)).resolve_left hsub_ne)
      ((mul_eq_zero.mp (congrArg Prod.snd hdiff0)).resolve_left hsub_ne))
  · exact (hfc' i fun h => hi (Fin.ext h)).trans (hfc i fun h => hi (Fin.ext h)).symm

/-- Cramer decomposition of any planar vector `u` in the rotated basis of two edges `e₁, e₂`. -/
theorem poly_cone_decomp (e₁ e₂ u : ℝ × ℝ) :
    det2 e₁ e₂ • u = dot2 u e₁ • (e₂.2, -e₂.1) + (-dot2 u e₂) • (e₁.2, -e₁.1) := by
  ext <;> simp only [det2_def, dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

private theorem poly_dir_zero_case (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {u : ℝ × ℝ} (hu : u ≠ (0, 0)) (i : Fin W.gens.length) (hi0 : dot2 u W.gens[i] = 0) :
    ∃ (m : Fin (2 * W.gens.length)) (c : ℝ), 0 < c ∧ u = c • polyNormOut W m := by
  have hnorm_pos : 0 < W.gens[i].1 ^ 2 + W.gens[i].2 ^ 2 := by
    by_contra hle
    exact gen_ne_zero_of_strictSlope W hK hW_lt i (Prod.ext (by nlinarith) (by nlinarith))
  let c : ℝ := det2 u W.gens[i] / (W.gens[i].1 ^ 2 + W.gens[i].2 ^ 2)
  have huc : u = c • polyNormOut W ⟨i.val, by omega⟩ := by
    simp only [dot2_def, Fin.getElem_fin] at hi0 hnorm_pos
    unfold polyNormOut polyEdge
    simp only [i.isLt, ↓reduceDIte]
    ext <;> simp only [c, det2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Fin.getElem_fin] <;>
      field_simp [hnorm_pos.ne']
    · linear_combination W.gens[i.val].1 * hi0
    · linear_combination W.gens[i.val].2 * hi0
  rcases lt_or_gt_of_ne (fun h0 => hu (by rw [huc, h0, zero_smul]; rfl) : c ≠ 0) with hneg | hpos
  · exact ⟨⟨W.gens.length + i.val, by omega⟩, -c, by linarith, by
      rw [polyNormOut_add_length W i, neg_smul, smul_neg, neg_neg, huc]⟩
  · exact ⟨⟨i.val, by omega⟩, c, hpos, huc⟩

private theorem poly_dir_mono_pos (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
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
    have hj2p : 0 < W.gens[j].2 := lt_of_le_of_ne (W.gen_snd_nonneg j)
      fun h0 => gen_ne_zero_of_strictSlope W hK hW_lt j (Prod.ext hj10 h0.symm)
    simp only [dot2_def, hj10, mul_zero, zero_add]; exact mul_pos hu.2 hj2p
  · have hi1p : 0 < W.gens[i].1 := lt_of_le_of_ne (W.gen_fst_nonneg i) (Ne.symm hi10)
    nlinarith [W.gen_fst_nonneg j]

/-- Directional normal-cone partition of `ℝ² \ {0}` for a strict-slope Lorenz polygon: every
nonzero direction `u` either is a positive multiple of some outward edge normal `polyNormOut W m`
or lies strictly inside the open normal cone of some vertex `m`. -/
theorem poly_dir_region (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {u : ℝ × ℝ} (hu : u ≠ (0, 0)) :
    (∃ (m : Fin (2 * W.gens.length)) (c : ℝ), 0 < c ∧ u = c • polyNormOut W m) ∨
    (∃ m : Fin (2 * W.gens.length),
      0 < dot2 u (polyEdge W (polyPrev W.gens.length (by omega) m)) ∧
      dot2 u (polyEdge W m) < 0) := by
  set K := W.gens.length
  have hKpos : 0 < K := by omega
  by_cases hzero : ∃ i : Fin K, dot2 u W.gens[i] = 0
  · obtain ⟨i, hi0⟩ := hzero; exact Or.inl (poly_dir_zero_case W hK hW_lt hu i hi0)
  push Not at hzero; right
  by_cases hall_neg : ∀ i : Fin K, dot2 u W.gens[i] < 0
  · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
    · rw [polyEdge_prev_zero W hKpos]
      have h := hall_neg ⟨K - 1, by omega⟩
      simp only [dot2_def, Prod.fst_neg, Prod.snd_neg, Fin.getElem_fin] at h ⊢
      linarith
    · unfold polyEdge
      simp only [show 0 < W.gens.length from hKpos, ↓reduceDIte]
      exact hall_neg ⟨0, hKpos⟩
  by_cases hall_pos : ∀ i : Fin K, 0 < dot2 u W.gens[i]
  · refine ⟨⟨K, by omega⟩, ?_, ?_⟩
    · rw [polyEdge_prev_lt W hKpos le_rfl]
      exact hall_pos ⟨K - 1, by omega⟩
    · have h := hall_pos ⟨0, hKpos⟩
      have he := polyEdge_add_length W ⟨0, hKpos⟩
      simp only [add_zero] at he
      rw [he]
      simp only [dot2_def, Prod.fst_neg, Prod.snd_neg, Fin.getElem_fin] at h ⊢
      linarith
  push Not at hall_neg hall_pos
  obtain ⟨iPos, hiPos⟩ := hall_neg
  obtain ⟨iNeg, hiNeg⟩ := hall_pos
  have hiPos' : 0 < dot2 u W.gens[iPos] := lt_of_le_of_ne hiPos (Ne.symm (hzero iPos))
  have hiNeg' : dot2 u W.gens[iNeg] < 0 := lt_of_le_of_ne hiNeg (hzero iNeg)
  have hfind : ∀ (v : ℝ × ℝ), (v.1 < 0 ∧ 0 < v.2) → (∀ i : Fin K, dot2 v W.gens[i] ≠ 0) →
      (∃ i : Fin K, 0 < dot2 v W.gens[i]) → (∃ i : Fin K, dot2 v W.gens[i] < 0) →
      ∃ k : Fin K, 0 < k.val ∧ dot2 v W.gens[(⟨k.val - 1, by omega⟩ : Fin K)] < 0 ∧
        0 < dot2 v W.gens[k] := fun v hv hv0 ⟨ip, hip⟩ ⟨in_, hin⟩ => by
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
      · have hin0 : in_.val ≠ 0 := fun h => heq (Fin.ext (h.trans hk0.symm))
        have hlt : k < in_ := Fin.lt_def.mpr (by omega)
        linarith [poly_dir_mono_pos W hK hW_lt hv hlt hk_pos]
    refine ⟨k, hk_gt0, ?_, hk_pos⟩
    let km1 : Fin K := ⟨k.val - 1, by omega⟩
    by_contra hge
    have hpos' : 0 < dot2 v W.gens[km1] := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (hv0 km1))
    have hle : k ≤ km1 := Finset.min'_le _ km1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos'⟩)
    have : k.val ≤ k.val - 1 := hle
    omega
  rcases opp_sign_of_dot2_pos_neg ⟨W.gen_fst_nonneg iPos, W.gen_snd_nonneg iPos⟩
      ⟨W.gen_fst_nonneg iNeg, W.gen_snd_nonneg iNeg⟩ hiPos' hiNeg' with hu_mix | hu_mix
  · obtain ⟨k, hk0, hprev_neg, hk_pos⟩ := hfind u hu_mix hzero ⟨iPos, hiPos'⟩ ⟨iNeg, hiNeg'⟩
    refine ⟨⟨K + k.val, by omega⟩, ?_, ?_⟩
    · rw [polyEdge_prev_gt W (by omega) (by omega)]
      have hidx : K + k.val - 1 - W.gens.length = k.val - 1 := by omega
      simp only [hidx, dot2_def, Prod.fst_neg, Prod.snd_neg, Fin.getElem_fin] at hprev_neg ⊢
      linarith
    · rw [polyEdge_add_length W k]
      simp only [dot2_def, Prod.fst_neg, Prod.snd_neg] at hk_pos ⊢
      linarith
  · obtain ⟨k, hk0, hprev_neg, hk_pos⟩ := hfind (-u.1, -u.2) ⟨by linarith, by linarith⟩
      (fun i h => hzero i (by simp only [dot2_def] at h ⊢; linarith))
      ⟨iNeg, by simp only [dot2_def] at hiNeg' ⊢; linarith⟩
      ⟨iPos, by simp only [dot2_def] at hiPos' ⊢; linarith⟩
    refine ⟨⟨k.val, by omega⟩, ?_, ?_⟩
    · rw [polyEdge_prev_lt W hk0 k.isLt.le]
      simp only [dot2_def, Fin.getElem_fin] at hprev_neg ⊢
      linarith
    · unfold polyEdge
      simp only [show k.val < W.gens.length from k.isLt, ↓reduceDIte, dot2_def,
        Fin.getElem_fin] at hk_pos ⊢
      linarith

/-- Outward-normal half-plane characterization of the hull of a strictly slope-ordered Lorenz
polygon with at least two generators. -/
theorem poly_hull_iff_normOut (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j]) (p : ℝ × ℝ) :
    p ∈ W.hull ↔ ∀ m : Fin (2 * W.gens.length), dot2 (polyNormOut W m) (p - polyVert W m) ≤ 0 := by
  constructor
  · exact fun hp m => polyNormOut_dot_sub_nonpos W hW_lt m hp
  · intro hall
    rw [W.mem_hull_iff_forall_dot2_le]
    intro u
    by_cases hu : u = (0, 0)
    · rw [hu]; simp only [dot2_def, zero_mul, add_zero]
      exact Finset.sum_nonneg fun _ _ => le_max_left _ _
    · rcases poly_dir_region W hK hW_lt hu with ⟨m, c, hc, rfl⟩ | ⟨m, h1, h2⟩
      · have hle := hall m
        have hv := W.dot2_le_supportFn (polyVert_mem_hull W m) (c • polyNormOut W m)
        simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at hle hv ⊢
        nlinarith
      · have hKpos : 0 < W.gens.length := by omega
        have hdet_pos := polyEdge_prev_det2_pos W hK hW_lt m
        have hdec := poly_cone_decomp (polyEdge W (polyPrev W.gens.length hKpos m)) (polyEdge W m) u
        have hle_p : dot2 (polyNormOut W (polyPrev W.gens.length hKpos m))
            (p - polyVert W m) ≤ 0 := by
          rw [polyNormOut_prev_sub_vert_eq W hK m p]
          exact hall (polyPrev W.gens.length hKpos m)
        have hdot_le_v : dot2 u (p - polyVert W m) ≤ 0 := by
          have hmul : det2 (polyEdge W (polyPrev W.gens.length hKpos m)) (polyEdge W m) *
              dot2 u (p - polyVert W m) =
              dot2 u (polyEdge W (polyPrev W.gens.length hKpos m)) *
                dot2 (polyNormOut W m) (p - polyVert W m) +
              (-dot2 u (polyEdge W m)) *
                dot2 (polyNormOut W (polyPrev W.gens.length hKpos m)) (p - polyVert W m) := by
            have hfst := congrArg Prod.fst hdec; have hsnd := congrArg Prod.snd hdec
            unfold polyNormOut
            simp only [dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] at hfst hsnd ⊢
            linear_combination (p - polyVert W m).1 * hfst + (p - polyVert W m).2 * hsnd
          refine nonpos_of_mul_nonpos_right ?_ hdet_pos
          rw [hmul]
          nlinarith [hall m]
        have hv := W.dot2_le_supportFn (polyVert_mem_hull W m) u
        simp only [dot2_def, Prod.fst_sub, Prod.snd_sub] at hdot_le_v hv ⊢; linarith

end Cslib.Analysis.Convex.LorenzHull
