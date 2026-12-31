/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Polygonal
public import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
public import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
public import CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitRestriction
import CslibFrontier.Foundations.Data.List.ConsecutivePairs

/-!
# Cutting scaled integer routes at both ends

Cut each end at a fixed integer distance from the old vertex after dilation. The integer
construction agrees with affine cuts of the converted polygonal route. The same formula
works when both cuts lie on a single segment or when the route is a closed loop.
-/

public section

namespace Cslib.Orthogonal

/-- Dilate a route and trim a fixed distance from each end. Internal points are just dilated.
Routes with fewer than two points are only dilated. -/
@[expose] def clipEnds (k radius : ℕ) (r : Route) : Route :=
  if r.length < 2 then dilateRoute k r else
    r.mapIdx fun i p =>
      if i = 0 then cutPoint k radius p (r[1]?.getD p)
      else if i + 1 = r.length then cutPoint k radius p (r[r.length - 2]?.getD p)
      else k • p

/-- Trimming changes only point coordinates, retaining the chain's number of points. -/
theorem length_clipEnds (k radius : ℕ) (r : Route) : (clipEnds k radius r).length = r.length := by
  unfold clipEnds
  split <;> simp [dilateRoute]

/-- Clipping commutes with translation when the shift is dilated with the route. -/
theorem clipEnds_translate (k radius : ℕ) (v : Point) (r : Route) :
    clipEnds k radius (translate v r) = translate (k • v) (clipEnds k radius r) := by
  apply List.ext_getElem
  · simp only [length_clipEnds, translate, List.length_map]
  intro i hi hj
  have shift (a b : Point) : cutPoint k radius (a + v) (b + v) = cutPoint k radius a b + k • v := by
    have hd : direction (a + v) (b + v) = direction a b := by simp [direction]
    simp only [cutPoint, hd, smul_add]
    exact add_right_comm _ _ _
  have optShift (a : Point) (j : ℕ) :
      ((r[j]?).map (· + v)).getD (a + v) = (r[j]?.getD a) + v := by
    cases r[j]? <;> rfl
  by_cases h : r.length < 2
  · simp only [clipEnds, translate, List.length_map, h, ↓reduceIte, dilateRoute,
      List.getElem_map, smul_add]
  · simp only [clipEnds, translate, List.length_map, h, ↓reduceIte, List.getElem_map,
      List.getElem_mapIdx, List.getElem?_map, optShift]
    split_ifs <;> simp only [shift, smul_add]

/-- The first and last points of a clipped route move along their outward rays. -/
theorem clipEnds_endpoints (k radius : ℕ) {r : Route} (hr : 2 ≤ r.length) :
    (clipEnds k radius r).head? = some (cutPoint k radius r[0] r[1]) ∧
      (clipEnds k radius r).getLast? =
        some (cutPoint k radius r[r.length - 1] r[r.length - 2]) := by
  have h0 : r.length - 1 ≠ 0 := by omega
  have h1 : r.length - 1 + 1 = r.length := by omega
  rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, length_clipEnds]
  simp only [clipEnds, not_lt.mpr hr, ↓reduceIte, List.getElem?_mapIdx,
    List.getElem?_eq_getElem (by omega : 0 < r.length),
    List.getElem?_eq_getElem (by omega : 1 < r.length),
    List.getElem?_eq_getElem (by omega : r.length - 1 < r.length),
    List.getElem?_eq_getElem (by omega : r.length - 2 < r.length),
    Option.map_some, Option.getD_some, h0, h1, true_and]

private theorem complexPoint_cutPoint {a b : Point} (hab : AxisAligned a b) {k radius : ℕ}
    (hk : 0 < k) : complexPoint (cutPoint k radius a b) =
      AffineMap.lineMap (complexPoint (k • a)) (complexPoint (k • b))
        ((radius : ℝ) / (k * length a b)) := by
  apply Complex.equivRealProdCLM.injective
  have hmap := AffineMap.apply_lineMap Complex.equivRealProdCLM.toLinearMap.toAffineMap
    (complexPoint (k • a)) (complexPoint (k • b)) ((radius : ℝ) / (k * length a b))
  change Complex.equivRealProdCLM
      (AffineMap.lineMap (complexPoint (k • a)) (complexPoint (k • b)) _) =
      AffineMap.lineMap (Complex.equivRealProdCLM (complexPoint (k • a)))
        (Complex.equivRealProdCLM (complexPoint (k • b))) _ at hmap
  rw [hmap, equivRealProd_complexPoint, equivRealProd_complexPoint, equivRealProd_complexPoint]
  rw [dilated_endpoint hab.1 k, realPoint_add]
  rw [cutPoint, realPoint_add, AffineMap.lineMap_apply_module', add_sub_cancel_left]
  simp only [realPoint_nsmul, smul_smul, Nat.cast_mul]
  have hlen : 0 < length a b := length_pos_of_axisAligned hab
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hlen' : (length a b : ℝ) ≠ 0 := by exact_mod_cast hlen.ne'
  rw [show (radius : ℝ) / (k * length a b) * (k * length a b) = radius by
    exact div_mul_cancel₀ _ (mul_ne_zero hk' hlen'), add_comm]

/-- The integer cuts agree with strictly ordered affine cuts in the dilated polygonal route.
With positive radius both original endpoints are removed. -/
theorem toPolygonalRoute_clipEnds {r : Route} (hr : 2 ≤ r.length) (ho : IsOrthogonal r)
    {k radius : ℕ} (hrad : 0 < radius) (hscale : 2 * radius < k) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧
      toPolygonalRoute (clipEnds k radius r) (by simpa [length_clipEnds] using hr) =
        (toPolygonalRoute (dilateRoute k r) (by simpa [dilateRoute] using hr)).cutEnds s t := by
  let a := r[0]
  let b := r[1]
  let c := r[r.length - 2]
  let d := r[r.length - 1]
  have hab : AxisAligned a b := ho (a, b) (List.getElem_mem_consecutivePairs r 0 (by omega))
  have hcIndex : r.length - 2 + 1 = r.length - 1 := by omega
  have hcd : AxisAligned c d := ho (c, d) (by
    have hget : r[r.length - 2 + 1] = d := getElem_congr rfl hcIndex (by omega)
    exact hget ▸ List.getElem_mem_consecutivePairs r (r.length - 2) (by omega))
  have hdc : AxisAligned d c := ⟨hcd.1.imp Eq.symm Eq.symm, hcd.2.symm⟩
  have limit {x y : Point} (hxy : AxisAligned x y) :
      0 < (radius : ℝ) / (k * length x y) ∧ (radius : ℝ) / (k * length x y) < 1 / 2 := by
    have hn : 0 < k * length x y := Nat.mul_pos (by omega) (length_pos_of_axisAligned hxy)
    have hn' : 0 < (k : ℝ) * length x y := by exact_mod_cast hn
    have hb : 2 * radius < k * length x y := hscale.trans_le (Nat.le_mul_of_pos_right _
      (length_pos_of_axisAligned hxy))
    refine ⟨div_pos (by exact_mod_cast hrad) hn', (div_lt_iff₀ hn').2 ?_⟩
    linarith [show 2 * (radius : ℝ) < (k : ℝ) * length x y by exact_mod_cast hb]
  let s := (radius : ℝ) / (k * length a b)
  let t := (radius : ℝ) / (k * length d c)
  have hs := limit hab
  have ht := limit hdc
  refine ⟨s, t, hs.1, ht.1, add_lt_add hs.2 ht.2 |>.trans_eq (by norm_num), ?_⟩
  simp only [toPolygonalRoute, Polygonal.Route.cutEnds, Polygonal.Route.segments]
  congr 1
  · simp only [length_clipEnds, dilateRoute, List.length_map]
  apply Function.hfunext (by simp [length_clipEnds, dilateRoute])
  intro i j hij
  have hval := (Fin.heq_ext_iff (by simp [length_clipEnds, dilateRoute])).mp hij
  have hj : j.val < r.length := by simpa [dilateRoute, Nat.sub_add_cancel hr] using j.isLt
  have he : ¬r.length < 2 := by omega
  apply heq_of_eq
  simp only [hval, clipEnds, he, ↓reduceIte, List.getElem_mapIdx, dilateRoute, List.length_map]
  have hlastIff : j.val = r.length - 2 + 1 ↔ j.val + 1 = r.length := by omega
  simp only [hlastIff]
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte, List.getElem?_eq_getElem (by omega : 1 < r.length),
      Option.getD_some, Polygonal.Route.eval]
    have hdil : 2 ≤ (dilateRoute k r).length := by simpa [dilateRoute] using hr
    change complexPoint (cutPoint k radius a b) =
      AffineMap.lineMap (complexPoint ((dilateRoute k r)[0]))
        (complexPoint ((dilateRoute k r)[1])) s
    simpa only [dilateRoute, List.getElem_map] using
        complexPoint_cutPoint hab (k := k) (radius := radius) (by omega)
  by_cases hlast : j.val + 1 = r.length
  · have hlast' : j.val = r.length - 1 := by omega
    have hn0 : r.length - 1 ≠ 0 := by omega
    have hn1 : r.length - 1 + 1 = r.length := by omega
    simp only [hlast', hn0, hn1, ↓reduceIte,
      List.getElem?_eq_getElem (by omega : r.length - 2 < r.length), Option.getD_some,
      Polygonal.Route.eval, List.getElem_map, Fin.val_castSucc, Fin.val_succ, Fin.val_last,
      List.length_map, AffineMap.lineMap_apply_one_sub]
    have hget : r[r.length - 2 + 1] = d := getElem_congr rfl hcIndex (by omega)
    rw [hget]
    exact complexPoint_cutPoint hdc (k := k) (radius := radius) (by omega)
  · simp only [h0, hlast, ↓reduceIte, List.getElem_map]

/-- Every point of a clipped route lies on the original dilated route. -/
theorem support_clipEnds_subset {r : Route} (hr : 2 ≤ r.length) (ho : IsOrthogonal r)
    {k radius : ℕ} (hrad : 0 < radius) (hscale : 2 * radius < k) :
    support (clipEnds k radius r) ⊆ support (dilateRoute k r) := by
  obtain ⟨s, t, hs, ht, hst, he⟩ := toPolygonalRoute_clipEnds hr ho hrad hscale
  intro p hp
  let q := Complex.equivRealProdCLM.symm p
  change Complex.equivRealProdCLM q ∈ support (dilateRoute k r)
  apply (mem_support_toPolygonalRoute _ (by simpa [dilateRoute] using hr) q).mp
  have hp' : Complex.equivRealProdCLM q ∈ support (clipEnds k radius r) := by simpa [q] using hp
  have hq := (mem_support_toPolygonalRoute _ (by simpa [length_clipEnds] using hr) q).mpr hp'
  rw [he] at hq
  exact Polygonal.Route.support_cutEnds_subset _ hs.le ht.le hst hq

/-- Positive clipping leaves a chain whose real position is determined by its point, even
if the original dilated route is a closed loop. -/
theorem position_eq_of_eval_clipEnds_eq {r : Route} (hr : 2 ≤ r.length) (ho : IsOrthogonal r)
    {k radius : ℕ} (hrad : 0 < radius) (hscale : 2 * radius < k)
    (hs : (toPolygonalRoute (dilateRoute k r) (by simpa [dilateRoute] using hr)).IsSimple) :
    let q := toPolygonalRoute (clipEnds k radius r) (by simpa [length_clipEnds] using hr)
    ∀ (i j : Fin q.segments) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      q.eval i s = q.eval j t → q.position i s = q.position j t := by
  dsimp only
  obtain ⟨s, t, hs', ht', hst, he⟩ := toPolygonalRoute_clipEnds hr ho hrad hscale
  rw [he]
  exact fun i j _ _ hu hv heq => hs.position_cutEnds_eq hs' ht'.le hst i j hu hv heq

/-- Clipping an orthogonal route preserves proper axis alignment on every segment. -/
theorem isOrthogonal_clipEnds {r : Route} (hr : 2 ≤ r.length) (ho : IsOrthogonal r)
    {k radius : ℕ} (hrad : 0 < radius) (hscale : 2 * radius < k)
    (hS : (toPolygonalRoute (dilateRoute k r) (by simpa [dilateRoute] using hr)).IsSimple) :
    IsOrthogonal (clipEnds k radius r) := by
  let c := clipEnds k radius r
  let a := dilateRoute k r
  have hc : c.length = r.length := length_clipEnds ..
  have ha : a.length = r.length := List.length_map _
  let P := toPolygonalRoute a (by omega)
  let Q := toPolygonalRoute c (by omega)
  obtain ⟨s, t, hs, ht, hst, he⟩ := toPolygonalRoute_clipEnds hr ho hrad hscale
  change Q = P.cutEnds s t at he
  have hsimple := hS.cutEnds hs.le ht.le hst
  have hQa : Q.IsSimple := he ▸ hsimple
  rintro ⟨x, y⟩ hxy
  obtain ⟨j, hj, hx, hy⟩ := List.mem_consecutivePairs_iff_exists_getElem.mp hxy
  change j + 1 < c.length at hj
  have hj' : j + 1 < a.length := by omega
  let i : Fin Q.segments := ⟨j, by
    change j < c.length - 2 + 1
    omega⟩
  let i' : Fin P.segments := ⟨j, by
    change j < a.length - 2 + 1
    omega⟩
  have eval (u : ℝ) : Q.eval i u = P.eval i' (P.cutTime s t i' u) := by
    have transport (A B : Polygonal.Route) (h : A = B) (m : Fin A.segments) (n : Fin B.segments)
        (hm : m.val = n.val) : A.eval m u = B.eval n u := by
      subst B
      rw [Fin.ext hm]
    exact (transport Q _ he i i' rfl).trans (P.eval_cutEnds s t i' u)
  have hstart : Q.eval i 0 = complexPoint x := (Q.eval_zero i).trans (congrArg complexPoint hx)
  have hfinish : Q.eval i 1 = complexPoint y := (Q.eval_one i).trans (congrArg complexPoint hy)
  have mem (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
      Complex.equivRealProdCLM (Q.eval i u) ∈ segment a[j] a[j + 1] := by
    rw [eval]
    exact segment_mem_toPolygonalRoute a _ i' (P.cutTime_mem hs.le ht.le hst i' hu)
  have hm := mem 0 ⟨le_rfl, zero_le_one⟩
  have hn := mem 1 ⟨zero_le_one, le_rfl⟩
  rw [hstart, equivRealProd_complexPoint] at hm
  rw [hfinish, equivRealProd_complexPoint] at hn
  have hA : IsOrthogonal a := (isOrthogonal_dilateRoute_iff (by omega) r).mpr ho
  have hseg := hA (a[j], a[j + 1]) (List.getElem_mem_consecutivePairs a j (by omega))
  refine ⟨?_, fun h => hQa.segment_ne i ?_⟩
  · have hx' := mem_segment_bounds hm
    have hy' := mem_segment_bounds hn
    rcases hseg.1 with h | h
    · left
      rw [h] at hx' hy'
      simp only [Set.uIcc_self, Set.mem_singleton_iff] at hx' hy'
      have hxy : (x.1 : ℝ) = y.1 := hx'.1.trans hy'.1.symm
      exact_mod_cast hxy
    · right
      rw [h] at hx' hy'
      simp only [Set.uIcc_self, Set.mem_singleton_iff] at hx' hy'
      have hxy : (x.2 : ℝ) = y.2 := hx'.2.trans hy'.2.symm
      exact_mod_cast hxy
  · exact (Q.eval_zero i).symm.trans (hstart.trans
      ((congrArg complexPoint h).trans (hfinish.symm.trans (Q.eval_one i))))

/-- Clipping a simple dilated route removes each original endpoint from its real support. -/
theorem endpoint_notMem_support_clipEnds {r : Route} (hr : 2 ≤ r.length) (ho : IsOrthogonal r)
    {k radius : ℕ} (hrad : 0 < radius) (hscale : 2 * radius < k)
    (hs : (toPolygonalRoute (dilateRoute k r) (by simpa [dilateRoute] using hr)).IsSimple)
    (b : Bool) :
    Complex.equivRealProdCLM
        ((toPolygonalRoute (dilateRoute k r) (by simpa [dilateRoute] using hr)).endpoint b) ∉
      support (clipEnds k radius r) := by
  obtain ⟨s, t, hs', ht', hst, he⟩ := toPolygonalRoute_clipEnds hr ho hrad hscale
  intro hmem
  have h := (mem_support_toPolygonalRoute _ (by simpa [length_clipEnds] using hr) _).mpr hmem
  rw [he] at h
  exact hs.endpoint_notMem_cutEnds hs' ht' hst b h

end Cslib.Orthogonal
