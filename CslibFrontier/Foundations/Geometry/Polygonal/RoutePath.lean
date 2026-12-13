/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Join
public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Homotopy.Path
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Topology.Path
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.LocallyFinite

/-!
# Equal time intervals on a polygonal chain

Each listed segment occupies one equal time interval. Adjacent pieces agree at their common
endpoint, giving a continuous path with an exact evaluation formula for every closed piece.
A simple route's path identifies only equal times or its two end times.
After attaching segments to both ends, the equal-time traversal is homotopic
within the route support to traversing the three pieces in sequence.

An interior parameter of any listed segment lies strictly between the two original
route ends. This separates actual segment interiors from permitted loop closure contacts.
`IsSimple.index_time_eq_of_eval_eq_of_mem_Ioo` identifies the piece and parameter
at a contact in a simple route. On a simple route with distinct ends, an evaluation at
an endpoint has that end's chain position.

A loop leaves the origin towards `(a,1)`, rises vertically, crosses horizontally at height
`2 + |a-b|`, returns to `(b,1)`, and closes at the origin. Distinct disjoint or strictly nested
port intervals give loops whose only common point is the origin. All statements quantify over
actual real parameters of the five segments. This is an original coordinate construction.

A displacement of length less than the square's half-width extends to an injective
piecewise-affine map of the plane. The map fixes the boundary and exterior. Its displacement
is proportional to the distance to the boundary in the maximum norm.

This is original geometry. The supplied affine walls permit exact transport of polygonal routes.

Use a shortest walk whose hops are segments in the given support. An intersection
between nonadjacent segments would replace several hops with at most two. Adjacent
segments that overlap away from their join can be replaced by one hop. The original
support may contain coincident segments or arbitrary self-intersections.
-/

public section

namespace Cslib.Polygonal.Route

open Set

variable (p : Route)

private theorem exists_position {x : ℝ} (hx : x ∈ Icc 0 (p.segments : ℝ)) :
    ∃ i : Fin p.segments, x - (i.val : ℝ) ∈ Icc 0 1 := by
  let i : Fin p.segments := ⟨min ⌊x⌋₊ p.bends, Nat.lt_succ_of_le (min_le_right ..)⟩
  refine ⟨i, ?_, ?_⟩
  · exact sub_nonneg.mpr ((Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le hx.1))
  · change x - (↑(min ⌊x⌋₊ p.bends) : ℝ) ≤ 1
    by_cases h : ⌊x⌋₊ ≤ p.bends
    · rw [min_eq_left h]
      linarith [Nat.lt_floor_add_one x]
    · rw [min_eq_right (le_of_not_ge h)]
      have h : x ≤ ((p.bends + 1 : ℕ) : ℝ) := hx.2
      cast_linarith

private noncomputable def pointAt (x : Icc 0 (p.segments : ℝ)) : ℂ :=
  let i := (p.exists_position x.property).choose
  p.eval i (x - (i.val : ℝ))

private theorem pointAt_eq (x : Icc 0 (p.segments : ℝ)) (i : Fin p.segments) {t : ℝ}
    (ht : t ∈ Icc 0 1) (h : x.val = p.position i t) : p.pointAt x = p.eval i t := by
  let j := (p.exists_position x.property).choose
  apply p.eval_eq_of_position_eq j i (p.exists_position x.property).choose_spec ht
  change (j.val : ℝ) + (x.val - j.val) = p.position i t
  rwa [add_sub_cancel]

private theorem continuous_pointAt : Continuous p.pointAt := by
  let pieces (i : Fin p.segments) : Set (Icc 0 (p.segments : ℝ)) :=
    Subtype.val ⁻¹' Icc (i.val : ℝ) ((i.val : ℝ) + 1)
  have hcover : ⋃ i, pieces i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := p.exists_position x.property
    exact mem_iUnion.mpr ⟨i, sub_nonneg.mp hi.1, by linarith [hi.2]⟩
  apply (locallyFinite_of_finite pieces).continuous hcover
    (fun _ => isClosed_Icc.preimage continuous_subtypeVal)
  intro i
  have hcont : Continuous fun x : Icc 0 (p.segments : ℝ) =>
      p.eval i (x.val - (i.val : ℝ)) :=
    AffineMap.lineMap_continuous.comp (continuous_subtypeVal.sub continuous_const)
  refine hcont.continuousOn.congr ?_
  intro x hx
  have hpiece : x.val ∈ Icc (i.val : ℝ) ((i.val : ℝ) + 1) := hx
  exact p.pointAt_eq x i ⟨sub_nonneg.mpr hpiece.1, by linarith [hpiece.2]⟩
    (by dsimp only [position]; ring)

private theorem segments_pos : 0 < (p.segments : ℝ) := by positivity

private def scaleTime (t : unitInterval) : Icc 0 (p.segments : ℝ) :=
  ⟨(p.segments : ℝ) * t.val, mul_nonneg p.segments_pos.le t.property.1,
    mul_le_of_le_one_right p.segments_pos.le t.property.2⟩

/-- Traverse each listed segment on an interval of length `1 / p.segments`. -/
noncomputable def toPath : Path p.start p.finish where
  toFun t := p.pointAt (p.scaleTime t)
  continuous_toFun := p.continuous_pointAt.comp
    ((continuous_const.mul continuous_subtypeVal).subtype_mk _)
  source' := by
    have h : (p.scaleTime 0).val = p.position 0 0 := by simp [scaleTime, position]
    exact (p.pointAt_eq _ _ ⟨le_rfl, zero_le_one⟩ h).trans (p.at_eq_start _
      ⟨le_rfl, zero_le_one⟩ (by simp [position]))
  target' := by
    have hpos : p.position (Fin.last p.bends) 1 = (p.segments : ℝ) := by
      simp [position, segments, Nat.cast_add]
    have h : (p.scaleTime 1).val = p.position (Fin.last p.bends) 1 := by
      simpa [scaleTime] using hpos.symm
    exact (p.pointAt_eq _ _ ⟨zero_le_one, le_rfl⟩ h).trans
      (p.at_eq_finish _ ⟨zero_le_one, le_rfl⟩ hpos)

/-- The unnormalized path time `segments * x` agrees with an actual listed segment parameter. -/
theorem exists_eval_toPath (x : unitInterval) :
    ∃ (i : Fin p.segments) (t : ℝ), t ∈ Icc 0 1 ∧
      (p.segments : ℝ) * x.val = p.position i t ∧ p.toPath x = p.eval i t := by
  obtain ⟨i, hi⟩ := p.exists_position (p.scaleTime x).property
  have h : (p.scaleTime x).val = p.position i ((p.scaleTime x).val - (i.val : ℝ)) := by
    dsimp only [position]
    ring
  exact ⟨i, _, hi, h, p.pointAt_eq _ i hi h⟩

/-- The normalized parameter for any listed segment evaluates on that exact segment. -/
theorem toPath_extend_eq_eval (i : Fin p.segments) {t : ℝ} (ht : t ∈ Icc 0 1) :
    p.toPath.extend (p.position i t / (p.segments : ℝ)) = p.eval i t := by
  have h : p.position i t / (p.segments : ℝ) ∈ Icc 0 1 :=
    ⟨div_nonneg (p.position_mem i ht).1 p.segments_pos.le,
      (div_le_one p.segments_pos).mpr (p.position_mem i ht).2⟩
  rw [Path.extend_apply _ h]
  apply p.pointAt_eq _ i ht
  change (p.segments : ℝ) * (p.position i t / (p.segments : ℝ)) = p.position i t
  rw [mul_div_cancel₀ _ p.segments_pos.ne']

/-- Traversal of the unit interval covers the entire route support. -/
theorem image_toPath_extend : p.toPath.extend '' Icc 0 1 = p.support := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, t, ht, _, h⟩ := p.exists_eval_toPath ⟨x, hx⟩
    rw [Path.extend_apply _ hx, h]
    exact p.at_mem_support i ht
  · intro hz
    obtain ⟨i, t, ht, hz⟩ := (p.mem_support_iff z).mp hz
    have hpos := p.position_mem i ht
    refine ⟨p.position i t / p.segments, ⟨div_nonneg hpos.1 p.segments_pos.le,
      (div_le_one p.segments_pos).mpr hpos.2⟩, ?_⟩
    exact (p.toPath_extend_eq_eval i ht).trans hz

/-- Traversing the two attached segments and the old route in three stages is homotopic
to traversing the resulting route at equal time per segment. The homotopy fixes the
endpoints and stays in the resulting route's support. -/
theorem exists_homotopy_toPath_attach (x y : ℂ) :
    let r := (p.prepend x).append y
    ∃ (hstart : x = r.start) (hfinish : y = r.finish)
      (H : (((Path.segment x p.start).trans p.toPath).trans (Path.segment p.finish y)).Homotopy
        (r.toPath.cast hstart hfinish)),
      range H ⊆ r.support := by
  intro r
  let n : ℝ := r.segments
  have hn : n = (p.segments : ℝ) + 2 := by
    change (((p.segments + 1 + 1 : ℕ) : ℝ)) = _
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hp := p.segments_pos
  have hn₀ : 0 < n := by linarith
  have h₁ : 1 ≤ n := by linarith
  let a : unitInterval := ⟨1 / n, (div_pos zero_lt_one hn₀).le, (div_le_one hn₀).mpr h₁⟩
  let b : unitInterval := ⟨((p.segments : ℝ) + 1) / n,
    div_nonneg (by linarith) hn₀.le, (div_le_one hn₀).mpr (by linarith)⟩
  let q := r.toPath
  have hstart : x = r.start := by
    change x = ((p.prepend x).append y).endpoint false
    rw [endpoint_append]
    rfl
  have hfinish : y = r.finish := by
    change y = ((p.prepend x).append y).endpoint true
    rw [endpoint_append]
    rfl
  have hsub (s u t : unitInterval) :
      q.subpath s u t = q.extend ((1 - t.val) * s.val + t.val * u.val) :=
    (q.extend_apply (Set.Icc.convexComb s u t).property).symm
  have hzero : (0 : unitInterval).val = 0 := rfl
  have hone : (1 : unitInterval).val = 1 := rfl
  have hleft (t : unitInterval) :
      q.subpath 0 a t = AffineMap.lineMap x p.start t.val := by
    rw [hsub]
    have htime : (1 - t.val) * (0 : unitInterval).val + t.val * a.val =
        r.position (0 : Fin (p.prepend x).segments).castSucc t / n := by
      simp only [hzero, a, position, Fin.val_castSucc, Fin.val_zero,
        Nat.cast_zero]
      ring
    rw [htime]
    exact (r.toPath_extend_eq_eval _ t.property).trans
      ((eval_append_castSucc _ y _ _).trans (eval_prepend_zero x p _))
  have hright (t : unitInterval) :
      q.subpath b 1 t = AffineMap.lineMap p.finish y t.val := by
    rw [hsub]
    have htime : (1 - t.val) * b.val + t.val * (1 : unitInterval).val =
        r.position (Fin.last (p.prepend x).segments) t / n := by
      have hpos : r.position (Fin.last (p.prepend x).segments) t =
          (p.segments : ℝ) + 1 + t.val := by
        change (((p.prepend x).segments : ℕ) : ℝ) + t.val = _
        rw [segments_prepend, Nat.cast_add, Nat.cast_one]
      rw [hpos]
      change (1 - t.val) * (((p.segments : ℝ) + 1) / n) + t.val * 1 = _
      rw [hn]
      field_simp
      ring
    rw [htime]
    change r.toPath.extend (r.position _ t / (r.segments : ℝ)) = _
    exact (r.toPath_extend_eq_eval (Fin.last (p.prepend x).segments) t.property).trans
      ((eval_append_last _ y _).trans
              (congrArg (fun z => AffineMap.lineMap z y t.val) (endpoint_prepend x p true)))
  have hmiddle (t : unitInterval) : q.subpath a b t = p.toPath t := by
    obtain ⟨i, u, hu, hpos, heval⟩ := p.exists_eval_toPath t
    rw [hsub]
    have htime : (1 - t.val) * a.val + t.val * b.val = r.position i.succ.castSucc u / n := by
      have heq : r.position i.succ.castSucc u = 1 + p.position i u :=
        (position_append_castSucc (p.prepend x) y i.succ u).trans (position_prepend_succ x p i u)
      rw [heq, ← hpos]
      change (1 - t.val) * (1 / n) + t.val * (((p.segments : ℝ) + 1) / n) =
        (1 + (p.segments : ℝ) * t.val) / n
      ring
    rw [htime]
    change r.toPath.extend (r.position i.succ.castSucc u / (r.segments : ℝ)) = _
    exact (r.toPath_extend_eq_eval i.succ.castSucc hu).trans
      ((eval_append_castSucc _ y _ _).trans ((eval_prepend_succ x p i u).trans heval.symm))
  have ha : q a = p.start := by
    have h := hleft 1
    rwa [Path.target, hone, AffineMap.lineMap_apply_one] at h
  have hb : q b = p.finish := by
    have h := hright 0
    rwa [Path.source, hzero, AffineMap.lineMap_apply_zero] at h
  have hx : x = q 0 := hstart.trans q.source.symm
  have hy : y = q 1 := hfinish.trans q.target.symm
  have hL : (q.subpath 0 a).cast hx ha.symm = Path.segment x p.start := Path.ext (funext hleft)
  have hM : (q.subpath a b).cast ha.symm hb.symm = p.toPath := Path.ext (funext hmiddle)
  have hR : (q.subpath b 1).cast hb.symm hy = Path.segment p.finish y := Path.ext (funext hright)
  obtain ⟨J, hJ⟩ := q.exists_homotopy_three_subpaths 0 a b 1
  have hsource : (((q.subpath 0 a).trans (q.subpath a b)).trans (q.subpath b 1)).cast hx hy =
      ((Path.segment x p.start).trans p.toPath).trans (Path.segment p.finish y) := by
    rw [Path.cast_trans _ _ _ hb.symm, Path.cast_trans _ _ _ ha.symm, hL, hM, hR]
  have htarget : (q.subpath 0 1).cast hx hy = q.cast hstart hfinish := by
    rw [Path.subpath_zero_one]
    rfl
  refine ⟨hstart, hfinish, (J.pathCast hx hy).cast hsource htarget, ?_⟩
  rw [← r.image_toPath_extend, r.toPath.image_extend_of_subset Subset.rfl]
  exact hJ

/-- A simple route's traversal identifies only equal times or the two end times. -/
theorem IsSimple.eq_or_ends_of_toPath_extend_eq {p : Route} (hp : p.IsSimple)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (he : p.toPath.extend s = p.toPath.extend t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨i, x, hx, hxi, hxs⟩ := p.exists_eval_toPath ⟨s, hs⟩
  obtain ⟨j, y, hy, hyj, hyt⟩ := p.exists_eval_toPath ⟨t, ht⟩
  rw [Path.extend_apply _ hs, Path.extend_apply _ ht, hxs, hyt] at he
  change (p.segments : ℝ) * s = p.position i x at hxi
  change (p.segments : ℝ) * t = p.position j y at hyj
  have hzero {w : ℝ} (k : Fin p.segments) (z : ℝ)
      (h : (p.segments : ℝ) * w = p.position k z) (hz : p.AtEnd k z false) : w = 0 := by
    change p.position k z = 0 at hz
    exact (mul_eq_zero.mp (h.trans hz)).resolve_left p.segments_pos.ne'
  have hone {w : ℝ} (k : Fin p.segments) (z : ℝ)
      (h : (p.segments : ℝ) * w = p.position k z) (hz : p.AtEnd k z true) : w = 1 := by
    change p.position k z = (p.segments : ℝ) at hz
    apply mul_left_cancel₀ p.segments_pos.ne'
    exact h.trans (hz.trans (mul_one _).symm)
  rcases hp i j x y hx hy he with h | ⟨h, k⟩ | ⟨h, k⟩
  · exact .inl (mul_left_cancel₀ p.segments_pos.ne' (hxi.trans (h.trans hyj.symm)))
  · exact .inr (.inl ⟨hzero _ _ hxi h, hone _ _ hyj k⟩)
  · exact .inr (.inr ⟨hone _ _ hxi h, hzero _ _ hyj k⟩)

end Cslib.Polygonal.Route

/-! ### Interior parameters of polygonal routes -/

namespace Cslib.Polygonal.Route

/-- A simple route with distinct endpoints reaches a tagged endpoint only at that
end's chain position. -/
theorem IsSimple.atEnd_of_eval_eq_endpoint {p : Route} (hp : p.IsSimple)
    (hne : p.start ≠ p.finish) (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (b : Bool) (h : p.eval i t = p.endpoint b) : p.AtEnd i t b := by
  have he := p.eval_near_end b 0
  simp only [zero_smul, add_zero] at he
  have hpos := hp.position_eq_of_eval_eq hne i (p.endSegment b) ht
    (Route.endTime_mem b ⟨le_rfl, zero_le_one⟩) (h.trans he.symm)
  simpa only [Route.AtEnd, p.position_near_end, sub_zero] using hpos

/-- An interior segment parameter is never either original route end. -/
theorem not_atEnd_of_mem_Ioo (p : Route) (i : Fin p.segments)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (tag : Bool) : ¬p.AtEnd i t tag := by
  cases tag <;> simp only [AtEnd, position, Bool.false_eq_true, ↓reduceIte]
  · cast_linarith [ht.1]
  · cast_linarith [i.isLt, ht.2]

/-- An endpoint parameter of a segment gives its listed point and route position. -/
theorem exists_point_at_end_parameter {p : Route} (k : Fin p.segments) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hopen : u ∉ Set.Ioo 0 1) :
    ∃ a : Fin (p.segments + 1), p.eval k u = p.point a ∧ p.position k u = (a.val : ℝ) := by
  rcases Set.mem_insert_iff.mp
      ((Set.ext_iff.mp (Set.Icc_sdiff_Ioo_same (zero_le_one' ℝ)) u).mp ⟨hu, hopen⟩) with rfl | he
  · exact ⟨k.castSucc, AffineMap.lineMap_apply_zero _ _, add_zero _⟩
  · obtain rfl := Set.mem_singleton_iff.mp he
    exact ⟨k.succ, AffineMap.lineMap_apply_one _ _, by simp [position]⟩

/-- Equal route positions identify the segment and its parameter when the second visit
is in the open unit interval. -/
theorem index_time_eq_of_position_eq_of_mem_Ioo {p : Route} {k l : Fin p.segments} {u v : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Ioo 0 1) (h : p.position k u = p.position l v) :
    k = l ∧ u = v := by
  dsimp only [position] at h
  have h₁ : k.val < l.val + 1 := mod_cast (by linarith [hu.1, hv.2] : (k.val : ℝ) < l.val + 1)
  have h₂ : l.val < k.val + 1 := mod_cast (by linarith [hu.2, hv.1] : (l.val : ℝ) < k.val + 1)
  obtain rfl : k = l := Fin.ext (by omega)
  exact ⟨rfl, add_left_cancel h⟩

/-- A contact in an open segment of a simple route identifies its index and parameter,
even when the other parameter is initially only known to be in the closed unit interval. -/
theorem IsSimple.index_time_eq_of_eval_eq_of_mem_Ioo {p : Route} (hp : p.IsSimple)
    (i j : Fin p.segments) {s t : ℝ} (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ Set.Icc 0 1)
    (heq : p.eval i s = p.eval j t) : i = j ∧ s = t := by
  have hpos : p.position i s = p.position j t := by
    rcases hp i j s t ⟨hs.1.le, hs.2.le⟩ ht heq with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact (p.not_atEnd_of_mem_Ioo i hs false h).elim
    · exact (p.not_atEnd_of_mem_Ioo i hs true h).elim
  obtain ⟨hij, hst⟩ := index_time_eq_of_position_eq_of_mem_Ioo ht hs hpos.symm
  exact ⟨hij.symm, hst.symm⟩

end Cslib.Polygonal.Route

/-! ### Polygonal loops above ordered ports -/

namespace Cslib.Polygonal

/-- A five-segment closed route with ordered real ports and a horizontal upper segment.
The two ports are kept in the given order, including when `b < a`. -/
@[expose] def portLoop (a b : ℝ) : Route where
  bends := 4
  point := ![0, ⟨a, 1⟩, ⟨a, 2 + |a - b|⟩, ⟨b, 2 + |a - b|⟩, ⟨b, 1⟩, 0]

/-- Both ends are the origin. -/
@[simp] theorem endpoint_portLoop (a b : ℝ) (c : Bool) : (portLoop a b).endpoint c = 0 := by
  cases c <;> rfl

/-- The two actual outgoing germs point to the two separately indexed ports. -/
@[simp] theorem germ_portLoop (a b : ℝ) (c : Bool) :
    (portLoop a b).germ c = if c then ⟨b, 1⟩ else ⟨a, 1⟩ := by
  cases c <;> simp [Route.germ, Route.start, Route.finish, portLoop, Route.segments,
    Fin.succ, Fin.last]

/-- Coordinates at every real parameter on each of the five actual segments. -/
theorem eval_portLoop (a b : ℝ) (i : Fin 5) (t : ℝ) :
    (portLoop a b).eval i t =
      (![⟨t * a, t⟩, ⟨a, 1 + t * (1 + |a - b|)⟩,
        ⟨(1 - t) * a + t * b, 2 + |a - b|⟩,
        ⟨b, 2 + |a - b| - t * (1 + |a - b|)⟩,
        ⟨(1 - t) * b, 1 - t⟩] : Fin 5 → ℂ) i := by
  fin_cases i <;>
    apply Complex.ext <;>
    simp [Route.eval, portLoop, AffineMap.lineMap_apply_module] <;> ring

private theorem portLoop_contact_forward {a b : ℝ} (hab : a ≠ b)
    (i j : Fin 5) (s t : ℝ) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (heq : (portLoop a b).eval i s = (portLoop a b).eval j t) (hij : i.val ≤ j.val) :
    (i.val : ℝ) + s = j.val + t ∨
      ((i.val : ℝ) + s = 0 ∧ (j.val : ℝ) + t = 5) := by
  rw [eval_portLoop a b i s, eval_portLoop a b j t] at heq
  have hx := congrArg Complex.re heq
  have hy := congrArg Complex.im heq
  have hfactor (u : ℝ) (h : u * (a - b) = 0) : u = 0 :=
    (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hab)
  have hheight (u : ℝ) (h : u * (1 + |a - b|) = 0) : u = 0 :=
    (mul_eq_zero.mp h).resolve_right (ne_of_gt (by positivity))
  have hsa := mul_nonneg hs.1 (abs_nonneg (a - b))
  have hta := mul_nonneg ht.1 (abs_nonneg (a - b))
  have hs'a := mul_nonneg (sub_nonneg.mpr hs.2) (abs_nonneg (a - b))
  have ht'a := mul_nonneg (sub_nonneg.mpr ht.2) (abs_nonneg (a - b))
  fin_cases i <;> fin_cases j <;> dsimp at hx hy hij ⊢ <;>
    norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add] <;>
    try omega
  · left; linarith
  · left; linarith [hs.2, ht.1, hta]
  · exfalso; linarith [hs.2, abs_nonneg (a - b)]
  · have hs1 : s = 1 := by linarith [hs.2, ht.2, ht'a]
    exact absurd (by simpa only [hs1, one_mul] using hx) hab
  · rw [← hy] at hx
    have hs0 := hfactor s (by linear_combination hx)
    exact Or.inr ⟨by linarith, by linarith⟩
  · have hst := hheight (s - t) (by linear_combination hy)
    left; linarith
  · have ht0 := hfactor t (by linear_combination hx)
    have hs1 := hheight (s - 1) (by linear_combination hy)
    left; linarith
  · exact False.elim (hab hx)
  · have ht0 : t = 0 := by linarith [hs.1, ht.1, hsa]
    exact absurd (by simpa only [ht0, sub_zero, one_mul] using hx) hab
  · have hst := hfactor (s - t) (by linear_combination -hx)
    left; linarith
  · have hs1 := hfactor (s - 1) (by linear_combination -hx)
    have ht0 := hheight t (by linear_combination hy)
    left; linarith
  · exfalso; linarith [ht.1, abs_nonneg (a - b)]
  · have hst := hheight (s - t) (by linear_combination -hy)
    left; linarith
  · left; linarith [hs.2, ht.1, hs'a]
  · left; linarith

/-- The five-segment loop is simple whenever its two ports are distinct. -/
theorem isSimple_portLoop {a b : ℝ} (hab : a ≠ b) : (portLoop a b).IsSimple := by
  intro i j s t hs ht heq
  by_cases hij : i.val ≤ j.val
  · exact (portLoop_contact_forward hab i j s t hs ht heq hij).imp id Or.inl
  · exact (portLoop_contact_forward hab j i t s ht hs heq.symm (by omega)).imp Eq.symm
      fun h => Or.inr ⟨h.2, h.1⟩

/-- Every point is either on a radial segment below the ports, or on the three-sided
upper arc. The latter lies in its bounding rectangle and on its two sides or its top. -/
theorem eval_portLoop_cases (a b : ℝ) (i : Fin 5) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let z := (portLoop a b).eval i t
    (z.im ∈ Set.Icc 0 1 ∧ (z.re = z.im * a ∨ z.re = z.im * b)) ∨
      (1 ≤ z.im ∧ min a b ≤ z.re ∧ z.re ≤ max a b ∧ z.im ≤ 2 + |a - b| ∧
        (z.re = a ∨ z.re = b ∨ z.im = 2 + |a - b|)) := by
  dsimp only
  rw [eval_portLoop]
  have hta := mul_nonneg ht.1 (abs_nonneg (a - b))
  have ht'a := mul_nonneg (sub_nonneg.mpr ht.2) (abs_nonneg (a - b))
  fin_cases i <;> dsimp
  · exact Or.inl ⟨ht, Or.inl rfl⟩
  · exact Or.inr ⟨by linarith [ht.1, hta], min_le_left _ _, le_max_left _ _,
      by linarith [ht.2, ht'a], Or.inl rfl⟩
  · right
    refine ⟨by linarith [abs_nonneg (a - b)], ?_, ?_, le_rfl, Or.inr (Or.inr rfl)⟩
    · linarith [mul_nonneg ht.1 (sub_nonneg.mpr (min_le_right a b)),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (min_le_left a b))]
    · linarith [mul_nonneg ht.1 (sub_nonneg.mpr (le_max_right a b)),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (le_max_left a b))]
  · exact Or.inr ⟨by linarith [ht.2, ht'a], min_le_right _ _, le_max_right _ _,
      by linarith [ht.1, hta], Or.inr (Or.inl rfl)⟩
  · exact Or.inl ⟨⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩, Or.inr rfl⟩

private theorem radial_contact {a b : ℝ} (hab : a ≠ b) {z : ℂ}
    (ha : z.re = z.im * a) (hb : z.re = z.im * b) : z = 0 := by
  have him : z.im = 0 :=
    (mul_eq_zero.mp (by linear_combination hb - ha : z.im * (a - b) = 0)).resolve_right
      (sub_ne_zero.mpr hab)
  exact Complex.ext (by simpa [him] using ha) him

private theorem radial_upper_ne {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) {z : ℂ}
    (hz : z.im ≤ 1) (hr : z.re = z.im * a)
    (hu : 1 ≤ z.im ∧ min b c ≤ z.re ∧ z.re ≤ max b c ∧ z.im ≤ 2 + |b - c| ∧
      (z.re = b ∨ z.re = c ∨ z.im = 2 + |b - c|)) : False := by
  have him : z.im = 1 := le_antisymm hz hu.1
  have hre : z.re = a := by simpa only [him, one_mul] using hr
  rcases hu.2.2.2.2 with hb | hc | hy
  · exact hab (hre.symm.trans hb)
  · exact hac (hre.symm.trans hc)
  · linarith [abs_nonneg (b - c)]

private theorem upper_nested_ne {a b c d : ℝ} {z : ℂ}
    (hl : min a b < min c d) (hu : max c d < max a b)
    (hz : 1 ≤ z.im ∧ min a b ≤ z.re ∧ z.re ≤ max a b ∧ z.im ≤ 2 + |a - b| ∧
      (z.re = a ∨ z.re = b ∨ z.im = 2 + |a - b|))
    (hw : 1 ≤ z.im ∧ min c d ≤ z.re ∧ z.re ≤ max c d ∧ z.im ≤ 2 + |c - d| ∧
      (z.re = c ∨ z.re = d ∨ z.im = 2 + |c - d|)) : False := by
  have hwidth : |c - d| < |a - b| := by
    rw [abs_sub_comm c d, ← max_sub_min_eq_abs c d,
      abs_sub_comm a b, ← max_sub_min_eq_abs a b]
    linarith
  rcases le_total a b with hab | hab
  · simp only [min_eq_left hab, max_eq_right hab] at hl hu
    rcases hz.2.2.2.2 with ha | hb | hy <;> linarith [hw.2.1, hw.2.2.1, hw.2.2.2.1]
  · simp only [min_eq_right hab, max_eq_left hab] at hl hu
    rcases hz.2.2.2.2 with ha | hb | hy <;> linarith [hw.2.1, hw.2.2.1, hw.2.2.2.1]

/-- Disjoint or strictly nested port intervals give loops meeting only at the origin.
The four port coordinates must be distinct, but neither their spacing nor the loop
orientations are prescribed. -/
theorem portLoop_contact_eq_zero {a b c d : ℝ}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (horder : max a b < min c d ∨ max c d < min a b ∨
      (min a b < min c d ∧ max c d < max a b) ∨
      (min c d < min a b ∧ max a b < max c d))
    (i j : Fin 5) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (heq : (portLoop a b).eval i s = (portLoop c d).eval j t) :
    (portLoop a b).eval i s = 0 := by
  have h := eval_portLoop_cases a b i hs
  have k := eval_portLoop_cases c d j ht
  rw [← heq] at k
  rcases h with ⟨hy, hr | hr⟩ | h
  · rcases k with ⟨_, hk | hk⟩ | k
    · exact radial_contact hac hr hk
    · exact radial_contact had hr hk
    · exact False.elim (radial_upper_ne hac had hy.2 hr k)
  · rcases k with ⟨_, hk | hk⟩ | k
    · exact radial_contact hbc hr hk
    · exact radial_contact hbd hr hk
    · exact False.elim (radial_upper_ne hbc hbd hy.2 hr k)
  · rcases k with ⟨hy, hk | hk⟩ | k
    · exact False.elim (radial_upper_ne hac.symm hbc.symm hy.2 hk h)
    · exact False.elim (radial_upper_ne had.symm hbd.symm hy.2 hk h)
    · exfalso
      rcases horder with hlt | hlt | ⟨hl, hu⟩ | ⟨hl, hu⟩
      · linarith [h.2.2.1, k.2.1]
      · linarith [k.2.2.1, h.2.1]
      · exact upper_nested_ne hl hu h k
      · exact upper_nested_ne hl hu k h

/-- Nonnegative ports bounded by `B` keep every segment in the same horizontal strip. -/
theorem re_eval_portLoop_mem {a b B : ℝ} (ha : a ∈ Set.Icc 0 B) (hb : b ∈ Set.Icc 0 B)
    (i : Fin 5) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ((portLoop a b).eval i t).re ∈ Set.Icc 0 B := by
  rcases eval_portLoop_cases a b i ht with ⟨hy, hx | hx⟩ | h
  · rw [hx]
    exact ⟨mul_nonneg hy.1 ha.1, (mul_le_of_le_one_left ha.1 hy.2).trans ha.2⟩
  · rw [hx]
    exact ⟨mul_nonneg hy.1 hb.1, (mul_le_of_le_one_left hb.1 hy.2).trans hb.2⟩
  · exact ⟨(le_min ha.1 hb.1).trans h.2.1,
      h.2.2.1.trans (max_le ha.2 hb.2)⟩

/-- Only the first and last global parameters of a simple port loop visit the origin. -/
theorem atEnd_of_eval_portLoop_eq_zero {a b : ℝ} (hab : a ≠ b) (i : Fin 5) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (heq : (portLoop a b).eval i t = 0) :
    ∃ c, (portLoop a b).AtEnd i t c := by
  have h0 : (portLoop a b).eval i t = (portLoop a b).eval 0 0 :=
    heq.trans (AffineMap.lineMap_apply_zero (0 : ℂ) ⟨a, 1⟩).symm
  rcases isSimple_portLoop hab i 0 t 0 ht (by simp) h0 with h | ⟨h, _⟩ | ⟨h, _⟩
  · exact ⟨false, by simpa [Route.AtEnd, Route.position] using h⟩
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

end Cslib.Polygonal

/-! ### Local plane moves in a square -/

namespace Cslib.Polygonal

private noncomputable def squareTent (a : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  max (r - max |z.re - a.re| |z.im - a.im|) 0

private theorem squareTent_sub_le (a : ℂ) (r : ℝ) (z w : ℂ) :
    |squareTent a r z - squareTent a r w| ≤ ‖z - w‖ := by
  let p := max |z.re - a.re| |z.im - a.im|
  let q := max |w.re - a.re| |w.im - a.im|
  have hsub : (r - p) - (r - q) = q - p := by ring
  calc
    _ ≤ |(r - p) - (r - q)| := abs_max_sub_max_le_abs _ _ 0
    _ = |p - q| := by rw [hsub, abs_sub_comm q p]
    _ ≤ max |(z.re - a.re) - (w.re - a.re)| |(z.im - a.im) - (w.im - a.im)| :=
      (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max
        (abs_abs_sub_abs_le_abs_sub _ _) (abs_abs_sub_abs_le_abs_sub _ _))
    _ ≤ ‖z - w‖ := by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      simpa only [Complex.sub_re, Complex.sub_im] using
        max_le (Complex.abs_re_le_norm (z - w)) (Complex.abs_im_le_norm (z - w))

private theorem affine_order_on_segment (f g : ℂ →ᵃ[ℝ] ℝ) (x y : ℂ)
    (h : 0 ∉ Set.Ioo (min ((f - g) x) ((f - g) y)) (max ((f - g) x) ((f - g) y))) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, f (AffineMap.lineMap x y t) ≤ g (AffineMap.lineMap x y t)) ∨
      (∀ t ∈ Set.Icc (0 : ℝ) 1, g (AffineMap.lineMap x y t) ≤ f (AffineMap.lineMap x y t)) := by
  have hs : (g x ≤ f x ∧ g y ≤ f y) ∨ (f x ≤ g x ∧ f y ≤ g y) := by
    simpa only [Set.mem_Ioo, not_and_or, not_lt, le_min_iff, max_le_iff,
      FunLike.coe_sub, Pi.sub_apply, sub_nonneg, sub_nonpos] using h
  have hle (p q : ℂ →ᵃ[ℝ] ℝ) (hx : p x ≤ q x) (hy : p y ≤ q y) (t : ℝ)
      (ht : t ∈ Set.Icc 0 1) : p (AffineMap.lineMap x y t) ≤ q (AffineMap.lineMap x y t) := by
    rw [AffineMap.apply_lineMap p, AffineMap.apply_lineMap q,
      AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hy ht.1)
  exact hs.elim (fun h => Or.inr (hle g f h.1 h.2)) (fun h => Or.inl (hle f g h.1 h.2))

private noncomputable def offset (f : ℂ →ᵃ[ℝ] ℝ) (a : ℂ) : ℂ →ᵃ[ℝ] ℝ :=
  f - AffineMap.const ℝ ℂ (f a)

private noncomputable def face (r : ℝ) (f : ℂ →ᵃ[ℝ] ℝ) : ℂ →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ ℂ r - f

/-- Move a point to any point within distance `r`, with an injective map that fixes
the boundary and exterior of the axis-aligned square of half-width `r`. The map preserves
straight interpolation on segments that do not straddle any of the returned affine walls. -/
theorem exists_square_move (a b : ℂ) {r : ℝ} (hr : 0 < r) (hb : ‖b - a‖ < r) :
    ∃ (F : ℂ → ℂ) (walls : List (ℂ →ᵃ[ℝ] ℝ)), Function.Injective F ∧ F a = b ∧
      (∀ z, r ≤ max |z.re - a.re| |z.im - a.im| → F z = z) ∧
      ∀ x y : ℂ, (∀ f ∈ walls, 0 ∉ Set.Ioo (min (f x) (f y)) (max (f x) (f y))) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          F (AffineMap.lineMap x y t) = AffineMap.lineMap (F x) (F y) t := by
  let v : ℂ := r⁻¹ • (b - a)
  have hv : ‖v‖ < 1 := by
    change ‖r⁻¹ • (b - a)‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    exact (div_lt_one hr).mpr hb
  let F (z : ℂ) := z + squareTent a r z • v
  let u := offset Complex.reCLM.toLinearMap.toAffineMap a
  let w := offset Complex.imCLM.toLinearMap.toAffineMap a
  let pieces : List (ℂ →ᵃ[ℝ] ℝ) := [face r u, face r (-u), face r w, face r (-w), 0]
  refine ⟨F, pieces.flatMap (fun f => pieces.map (fun g => f - g)), ?_, ?_, ?_, ?_⟩
  · intro z y h
    by_contra hne
    have he : z - y = (squareTent a r y - squareTent a r z) • v := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm (squareTent a r y • v)]
      exact h
    have hl := ((congrArg norm he).trans (norm_smul _ _)).trans_le (mul_le_mul_of_nonneg_right
      ((squareTent_sub_le a r y z).trans_eq (norm_sub_rev y z)) (norm_nonneg v))
    exact (not_lt_of_ge hl) (mul_lt_of_lt_one_right (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hv)
  · change a + squareTent a r a • (r⁻¹ • (b - a)) = b
    simp only [squareTent, sub_self, abs_zero, max_self, sub_zero, max_eq_left hr.le,
      smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  · intro z hz
    change z + squareTent a r z • v = z
    simp only [squareTent, max_eq_right (sub_nonpos.mpr hz), zero_smul, add_zero]
  · intro x y hcuts
    have hpair {f g : ℂ →ᵃ[ℝ] ℝ} (hf : f ∈ pieces) (hg : g ∈ pieces) :
        0 ∉ Set.Ioo (min ((f - g) x) ((f - g) y)) (max ((f - g) x) ((f - g) y)) :=
      hcuts _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨g, hg, rfl⟩⟩)
    have hmin {f g : ℂ →ᵃ[ℝ] ℝ} (hf : f ∈ pieces) (hg : g ∈ pieces) :
        ∃ m ∈ pieces, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          min (f (AffineMap.lineMap x y t)) (g (AffineMap.lineMap x y t)) =
            m (AffineMap.lineMap x y t) := by
      rcases affine_order_on_segment f g x y (hpair hf hg) with h | h
      · exact ⟨f, hf, fun t ht => min_eq_left (h t ht)⟩
      · exact ⟨g, hg, fun t ht => min_eq_right (h t ht)⟩
    obtain ⟨p, hp, he₁⟩ := hmin (f := face r u) (g := face r (-u))
      (by simp [pieces]) (by simp [pieces])
    obtain ⟨q, hq, he₂⟩ := hmin (f := face r w) (g := face r (-w))
      (by simp [pieces]) (by simp [pieces])
    obtain ⟨m, hm, he₃⟩ := hmin hp hq
    have he (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
        squareTent a r (AffineMap.lineMap x y t) = max (m (AffineMap.lineMap x y t)) 0 := by
      let z := AffineMap.lineMap x y t
      have hfaces : squareTent a r z =
          max (min (min (face r u z) (face r (-u) z)) (min (face r w z) (face r (-w) z))) 0 := by
        change _ = max (min (min (r - (z.re - a.re)) (r - -(z.re - a.re)))
          (min (r - (z.im - a.im)) (r - -(z.im - a.im)))) 0
        simp only [squareTent, min_sub_sub_left, ← abs_eq_max_neg]
      rw [hfaces, he₁ t ht, he₂ t ht, he₃ t ht]
    have hzero : (0 : ℂ →ᵃ[ℝ] ℝ) ∈ pieces := by simp [pieces]
    have hchoice : ∃ T : ℂ →ᵃ[ℝ] ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        squareTent a r (AffineMap.lineMap x y t) = T (AffineMap.lineMap x y t) := by
      rcases affine_order_on_segment m 0 x y (hpair hm hzero) with h | h
      · exact ⟨0, fun t ht => (he t ht).trans (max_eq_right (h t ht))⟩
      · exact ⟨m, fun t ht => (he t ht).trans (max_eq_left (h t ht))⟩
    obtain ⟨T, hT⟩ := hchoice
    let H := AffineMap.id ℝ ℂ + ((LinearMap.id.smulRight v : ℝ →ₗ[ℝ] ℂ).toAffineMap.comp T)
    have happ (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
        F (AffineMap.lineMap x y t) = H (AffineMap.lineMap x y t) := by
      change _ + squareTent a r (AffineMap.lineMap x y t) • v =
        _ + T (AffineMap.lineMap x y t) • v
      rw [hT t ht, AffineMap.id_apply]
    have hx : F x = H x := by
      simpa only [AffineMap.lineMap_apply_zero] using happ 0 ⟨le_rfl, zero_le_one⟩
    have hy : F y = H y := by
      simpa only [AffineMap.lineMap_apply_one] using happ 1 ⟨zero_le_one, le_rfl⟩
    intro t ht
    calc
      _ = H (AffineMap.lineMap x y t) := happ t ht
      _ = AffineMap.lineMap (H x) (H y) t := AffineMap.apply_lineMap H x y t
      _ = _ := by rw [← hx, ← hy]

end Cslib.Polygonal

/-! ### Simple replacements inside polygonal support -/

namespace Cslib.Polygonal.Route

open Set

private def visibility (S : Set ℂ) : SimpleGraph ℂ where
  Adj x y := x ≠ y ∧ segment ℝ x y ⊆ S
  symm := ⟨fun x y h => ⟨h.1.symm, segment_symm ℝ x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem shortest_span_le {V : Type} {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (hmin : ∀ q : G.Walk x y, p.length ≤ q.length) {i j : ℕ} (hj : j ≤ p.length)
    (q : G.Walk (p.getVert i) (p.getVert j)) : j ≤ i + q.length := by
  have h := hmin ((p.take i).append (q.append (p.drop j)))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
    SimpleGraph.Walk.drop_length] at h
  have hi : i ⊓ p.length ≤ i := inf_le_left
  omega

private theorem visible_walk {S : Set ℂ} {x y : ℂ} (h : segment ℝ x y ⊆ S) :
    ∃ p : (visibility S).Walk x y, p.length ≤ 1 := by
  rcases eq_or_ne x y with rfl | hne
  · exact ⟨.nil, Nat.zero_le _⟩
  · exact ⟨.cons ⟨hne, h⟩ .nil, le_rfl⟩

private theorem nonadjacent_shortest_visibility_segments_disjoint {S : Set ℂ} {x y : ℂ}
    (p : (visibility S).Walk x y) (hmin : ∀ q : (visibility S).Walk x y, p.length ≤ q.length)
    {i j : ℕ} (hij : i + 1 < j) (hj : j < p.length) :
    Disjoint (segment ℝ (p.getVert i) (p.getVert (i + 1)))
      (segment ℝ (p.getVert j) (p.getVert (j + 1))) := by
  have hi : i < p.length := by omega
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hleft := (show _ ∧ _ from p.adj_getVert_succ hi).2
  have hright := (show _ ∧ _ from p.adj_getVert_succ hj).2
  obtain ⟨l, hl⟩ := visible_walk
    (((convex_segment (p.getVert i) (p.getVert (i + 1))).segment_subset
      (left_mem_segment _ _ _) hz).trans hleft)
  obtain ⟨r, hr⟩ := visible_walk
    (((convex_segment (p.getVert j) (p.getVert (j + 1))).segment_subset
      hz' (right_mem_segment _ _ _)).trans hright)
  have h := shortest_span_le p hmin (Nat.succ_le_of_lt hj) (l.append r)
  rw [SimpleGraph.Walk.length_append] at h
  omega

private theorem route_reachable_in_its_support (p : Route) :
    (visibility p.support).Reachable p.start p.finish := by
  have walkTo (i : Fin (p.bends + 2)) :
      (visibility p.support).Reachable p.start (p.point i) := by
    induction i using Fin.induction with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ i ih =>
        have hseg : segment ℝ (p.point i.castSucc) (p.point i.succ) ⊆ p.support :=
          fun _ he => Set.mem_iUnion.mpr ⟨i, he⟩
        obtain ⟨q, _⟩ := visible_walk hseg
        exact ih.trans ⟨q⟩
  exact walkTo (Fin.last p.segments)


private theorem vertex_mem_segment_of_scaled_eq {a b c : ℂ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t)
    (he : s • (a - b) = t • (c - b)) : c ∈ segment ℝ b a := by
  have hmul : t * (s / t) = s := by field_simp
  have hscaled : t • ((s / t) • (a - b)) = t • (c - b) := by
    rwa [smul_smul, hmul]
  have hdiff := (smul_right_inj ht.ne').mp hscaled
  have hpoint : AffineMap.lineMap b a (s / t) = c := by
    rw [AffineMap.lineMap_apply_module', hdiff, sub_add_cancel]
  exact hpoint ▸ lineMap_mem_segment ℝ b a ⟨div_nonneg hs ht.le, (div_le_one ht).mpr hst⟩

private theorem segment_subset_union_of_nontrivial_attachment {a b c z : ℂ}
    (ha : z ∈ segment ℝ b a) (hc : z ∈ segment ℝ b c) (hne : z ≠ b) :
    segment ℝ a c ⊆ segment ℝ b a ∪ segment ℝ b c := by
  rw [segment_eq_image_lineMap] at ha hc
  obtain ⟨s, hs, he⟩ := ha
  obtain ⟨t, ht, hf⟩ := hc
  have hs' : 0 < s := hs.1.lt_of_ne fun h =>
    hne (by simpa only [← h, AffineMap.lineMap_apply_zero] using he.symm)
  have ht' : 0 < t := ht.1.lt_of_ne fun h =>
    hne (by simpa only [← h, AffineMap.lineMap_apply_zero] using hf.symm)
  have hh : s • (a - b) = t • (c - b) := by
    have h := he.trans hf.symm
    simpa only [AffineMap.lineMap_apply_module', add_left_inj] using h
  rcases le_total s t with hst | hts
  · exact ((convex_segment b a).segment_subset (right_mem_segment ℝ b a)
      (vertex_mem_segment_of_scaled_eq hs.1 hst ht' hh)).trans subset_union_left
  · exact ((convex_segment b c).segment_subset
      (vertex_mem_segment_of_scaled_eq ht.1 hts hs' hh.symm)
      (right_mem_segment ℝ b c)).trans subset_union_right

/-- A route with distinct endpoints has a simple replacement with the same endpoints
and support contained in the original support. -/
theorem exists_simple_replacement_subset_support (p : Route) (hend : p.start ≠ p.finish) :
    ∃ q : Route, q.IsSimple ∧ q.start = p.start ∧ q.finish = p.finish ∧ q.support ⊆ p.support := by
  obtain ⟨w, hw⟩ := (route_reachable_in_its_support p).exists_walk_length_eq_dist
  have hmin (a : (visibility p.support).Walk p.start p.finish) : w.length ≤ a.length :=
    hw ▸ SimpleGraph.dist_le a
  have hlen : 0 < w.length := by
    by_contra h
    have hz : w.length = 0 := Nat.eq_zero_of_not_pos h
    exact hend (w.getVert_zero.symm.trans (hz ▸ w.getVert_length))
  let q : Route := ⟨w.length - 1, fun i => w.getVert i.val⟩
  have hcount : q.segments = w.length := by
    exact Nat.sub_add_cancel hlen
  have shape (i : Fin q.segments) (s : ℝ) :
      q.eval i s = AffineMap.lineMap (w.getVert i.val) (w.getVert (i.val + 1)) s := rfl
  have edge (i : Fin q.segments) :
      (visibility p.support).Adj (w.getVert i.val) (w.getVert (i.val + 1)) :=
    w.adj_getVert_succ (hcount ▸ i.isLt)
  have eval_mem (i : Fin q.segments) (s : ℝ) (hs : s ∈ Icc 0 1) :
      q.eval i s ∈ segment ℝ (w.getVert i.val) (w.getVert (i.val + 1)) := by
    rw [shape]
    exact lineMap_mem_segment ℝ _ _ hs
  have samePos (i j : Fin q.segments) (s t : ℝ) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
      (he : q.eval i s = q.eval j t) : q.position i s = q.position j t := by
    wlog hlo : i.val ≤ j.val generalizing i j s t with H
    · exact (H j i t s ht hs he.symm (le_of_lt (lt_of_not_ge hlo))).symm
    by_cases hsame : i.val = j.val
    · obtain rfl : i = j := Fin.ext hsame
      obtain rfl : s = t := AffineMap.lineMap_injective ℝ (edge i).ne
        ((shape i s).symm.trans (he.trans (shape i t)))
      rfl
    by_cases hnext : i.val + 1 = j.val
    · have hzi := eval_mem i s hs
      have hzj := he.symm ▸ eval_mem j t ht
      have hc : q.eval i s = w.getVert j.val := by
        by_contra hne
        have hzi' : q.eval i s ∈ segment ℝ (w.getVert j.val) (w.getVert i.val) := by
          rw [segment_symm ℝ, ← hnext]
          exact hzi
        have hshort := segment_subset_union_of_nontrivial_attachment hzi' hzj hne
        have hmem : segment ℝ (w.getVert i.val) (w.getVert (j.val + 1)) ⊆ p.support :=
          hshort.trans (union_subset (by
            rw [segment_symm ℝ, ← hnext]
            exact (show _ ∧ _ from edge i).2) (show _ ∧ _ from edge j).2)
        obtain ⟨small, hsmall⟩ := visible_walk hmem
        have hj : j.val + 1 ≤ w.length := Nat.succ_le_of_lt (hcount ▸ j.isLt)
        have hh := shortest_span_le w hmin hj small
        omega
      have hs' : s = 1 := AffineMap.lineMap_injective ℝ (edge i).ne (by
        rw [AffineMap.lineMap_apply_one]
        exact (shape i s).symm.trans (hc.trans (congrArg w.getVert hnext).symm))
      have ht' : t = 0 := AffineMap.lineMap_injective ℝ (edge j).ne (by
        rw [AffineMap.lineMap_apply_zero]
        exact (shape j t).symm.trans (he.symm.trans hc))
      rw [Route.position, Route.position, hs', ht', ← hnext]
      norm_num
    have hwide : i.val + 1 < j.val := by omega
    exact (Set.disjoint_left.mp
      (nonadjacent_shortest_visibility_segments_disjoint w hmin hwide (hcount ▸ j.isLt))
      (eval_mem i s hs) (he.symm ▸ eval_mem j t ht)).elim
  refine ⟨q, fun i j s t hs ht he => Or.inl (samePos i j s t hs ht he),
    w.getVert_zero, ?_, ?_⟩
  · change w.getVert q.segments = p.finish
    rw [hcount, w.getVert_length]
  · intro z hz
    obtain ⟨i, s, hs, rfl⟩ := (q.mem_support_iff z).mp hz
    exact (show _ ∧ _ from edge i).2 (eval_mem i s hs)

end Cslib.Polygonal.Route
