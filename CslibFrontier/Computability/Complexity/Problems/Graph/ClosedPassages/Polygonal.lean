/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.IntersectionParity
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RegularContacts
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntersectionParity
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Basic
public import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SplitOrder
import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionCutEnds
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.Linarith

/-!
# Intersection parity of polygonal closed passages

Cut the incident edge ends in disjoint vertex balls and join each paired set of ports by a
chord of its vertex circle. Endpoint incidences cancel because every supported dart
occurs once. Crossings of the chords count local rotation alternation.

Regular contacts require distinct listed points on each route, including its two ends.
The drawing therefore uses open routes and has no loop edges. Parallel edges with bends,
multiple visits to a vertex by a passage system, and transverse open-segment crossings
are allowed.

## Main results

* `ClosedPassages.intersectionParity_eq_sum_route_intersectionParity` identifies the parity of
  alternating passage pairs with the indexed crossing parity between their edge supports.
* `ClosedPassages.decide_alternates_eq_sum_crossings_of_unique_shared_passages` restricts
  the crossing sum to the four incident edge pairs in an independently even drawing.
* `ClosedPassages.not_alternates_of_unique_shared_passages` rules out alternation when only one
  pair of passages shares a vertex and all crossing counts across the supports are even.
-/

public section

namespace Cslib.Complexity.Graph.ClosedPassages

open Cslib.Polygonal

section

variable {G : Graph} {x : Fin G.edges.length → Bool} (P : ClosedPassages G x)

private noncomputable def trimmedRoute (D : PolygonalDrawing G) (ρ : ℝ)
    (e : Fin G.edges.length) : Route :=
  (D.route e).cutEnds (ρ / ‖D.germ (e, false)‖) (ρ / ‖D.germ (e, true)‖)

private theorem trimmedRoute_endpoint (D : PolygonalDrawing G) (ρ : ℝ)
    (e : Fin G.edges.length) (b : Bool) :
    (trimmedRoute D ρ e).endpoint b = D.cutPort ρ (e, b) := by
  rw [trimmedRoute, Route.endpoint_cutEnds, D.cutPort_eq_eval]
  cases b <;> rfl

private noncomputable def passageRoute (D : PolygonalDrawing G) (ρ : ℝ) :
    Fin G.edges.length ⊕ Fin P.count → Route :=
  Sum.elim (trimmedRoute D ρ) (fun i =>
    Route.line (D.cutPort ρ (P.dart i false)) (D.cutPort ρ (P.dart i true)))

private def passageWeight : Fin G.edges.length ⊕ Fin P.count → Bool :=
  Sum.elim x 1

open Classical in
private theorem sum_passageRoute_endpoints_eq_false (D : PolygonalDrawing G) (ρ : ℝ) (z : ℂ) :
    let R := P.passageRoute D ρ
    let w := P.passageWeight
    (∑ i, ((if (R i).start = z then w i else 0) +
      (if (R i).finish = z then w i else 0))) = false := by
  classical
  let f (d : Dart G) : Bool := if D.cutPort ρ d = z then true else 0
  dsimp only
  rw [Fintype.sum_sum_type]
  change (∑ e, ((if (trimmedRoute D ρ e).start = z then x e else 0) +
      (if (trimmedRoute D ρ e).finish = z then x e else 0))) +
    (∑ i : Fin P.count, (f (P.dart i false) + f (P.dart i true))) = false
  have hs (e : Fin G.edges.length) : (trimmedRoute D ρ e).start =
      D.cutPort ρ (e, false) := trimmedRoute_endpoint D ρ e false
  have ht (e : Fin G.edges.length) : (trimmedRoute D ρ e).finish =
      D.cutPort ρ (e, true) := trimmedRoute_endpoint D ρ e true
  simp only [hs, ht]
  have he : (∑ e, ((if D.cutPort ρ (e, false) = z then x e else 0) +
      (if D.cutPort ρ (e, true) = z then x e else 0))) =
      ∑ d : Dart G, if x d.1 = true then f d else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    rw [Fintype.sum_bool]
    cases hx : x e <;> simp [f, add_comm, Bool.zero_eq_false]
  rw [he, P.sum_ports f]
  exact BooleanRing.add_self _

end

/-- Two Boolean-weighted sums agree when their terms agree at every selected index. -/
private theorem sum_bool_mul_congr {ι : Type*} [Fintype ι] {w g h : ι → Bool}
    (hgh : ∀ i, w i = true → g i = h i) : ∑ i, w i * g i = ∑ i, w i * h i :=
  Finset.sum_congr rfl fun i _ => by cases hw : w i; exacts [rfl, hgh i hw]

/-- A Boolean-weighted term vanishes when its term vanishes at a selected weight. -/
private theorem bool_mul_eq_zero {w g : Bool} (h : w = true → g = false) : w * g = 0 :=
  Bool.and_eq_false_imp.mpr h

/-- A Boolean-weighted sum vanishes when every selected term vanishes. -/
private theorem sum_bool_mul_eq_zero {ι : Type*} [Fintype ι] {w g : ι → Bool}
    (h : ∀ i, w i = true → g i = false) : ∑ i, w i * g i = 0 :=
  Finset.sum_eq_zero fun i _ => bool_mul_eq_zero (h i)

private theorem chord_inter_iff_alternates {G : Graph} {x y : Fin G.edges.length → Bool}
    (P : ClosedPassages G x) (Q : ClosedPassages G y)
    {D : PolygonalDrawing G} {r : RotationSystem G} (hR : D.Realizes r)
    {ρ : ℝ} (hρ : 0 < ρ) (hdeclared : ∀ d : Dart G, d.vertex ∈ G.vertices)
    (hdisks : ∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
      Disjoint (Metric.closedBall (D.vertex v) ρ) (Metric.closedBall (D.vertex w) ρ))
    (hedges : ∀ e, x e = true → y e = true → False)
    (i : Fin P.count) (j : Fin Q.count) :
    (openSegment ℝ (D.cutPort ρ (P.dart i false)) (D.cutPort ρ (P.dart i true)) ∩
      openSegment ℝ (D.cutPort ρ (Q.dart j false)) (D.cutPort ρ (Q.dart j true))).Nonempty ↔
      r.Alternates (P.dart i false) (P.dart i true) (Q.dart j false) (Q.dart j true) := by
  have hne (b c : Bool) : P.dart i b ≠ Q.dart j c := by
    intro he
    exact hedges _ (P.supported i b) (by rw [he]; exact Q.supported j c)
  have hP : (P.dart i false).vertex = (P.dart i true).vertex := P.vertex_eq i
  have hQ : (Q.dart j false).vertex = (Q.dart j true).vertex := Q.vertex_eq j
  by_cases hv : (P.dart i false).vertex = (Q.dart j false).vertex
  · exact hR.cutPort_chords_inter_iff_alternates hρ _ _ _ _
      (P.dart_ne i) (Q.dart_ne j) (hne false false) (hne false true)
      (hne true false) (hne true true) hP hQ hv
  · have hport (d : Dart G) : D.cutPort ρ d ∈ Metric.closedBall (D.vertex d.vertex) ρ := by
      rw [Metric.mem_closedBall, D.dist_cutPort hρ.le d (hR.nonzero d)]
    have hsub (d e : Dart G) (hde : d.vertex = e.vertex) :
        openSegment ℝ (D.cutPort ρ d) (D.cutPort ρ e) ⊆
          Metric.closedBall (D.vertex d.vertex) ρ := by
      apply (openSegment_subset_segment ℝ _ _).trans
      exact (convex_closedBall _ _).segment_subset (hport d) (hde.symm ▸ hport e)
    have hdisj := hdisks _ (hdeclared (P.dart i false)) _ (hdeclared (Q.dart j false)) hv
    constructor
    · rintro ⟨z, hzp, hzq⟩
      exact (Set.disjoint_left.mp hdisj (hsub _ _ hP hzp) (hsub _ _ hQ hzq)).elim
    · rintro ⟨_, _, _, _, _, _, _, _, h, _⟩
      exact (hv h).elim


open Classical in
/-- The total indexed intersection parity of edge-disjoint closed passages is their
local alternation parity in the drawing's rotation. Each edge is drawn by a simple route
with regular contacts, and the declared vertices occupy distinct points. -/
theorem intersectionParity_eq_sum_route_intersectionParity {G : Graph}
    {x y : Fin G.edges.length → Bool} (P : ClosedPassages G x) (Q : ClosedPassages G y)
    {D : PolygonalDrawing G} {r : RotationSystem G}
    (hR : D.Realizes r) (hreg : D.HasRegularContacts)
    (hsimple : ∀ e, (D.route e).IsSimple)
    (hvertices : Set.InjOn D.vertex {v | v ∈ G.vertices})
    (hdeclared : ∀ d : Dart G, d.vertex ∈ G.vertices)
    (hedges : ∀ e, x e = true → y e = true → False) :
    r.intersectionParity P Q =
      ∑ f, y f * ∑ e, x e * (D.route e).intersectionParity (D.route f) := by
  classical
  obtain ⟨ε, hε, hball⟩ :=
    D.exists_uniform_restriction hreg.vertex_contacts hvertices hdeclared hR.nonzero
  obtain ⟨ρ, hρ⟩ := exists_between hε
  obtain ⟨hdisks, htime, hlocal, hcut⟩ := hball ρ hρ
  let E := Fin G.edges.length
  let t (d : Dart G) := ρ / ‖D.germ d‖
  let M := trimmedRoute D ρ
  let chord (a b : Dart G) := Route.line (D.cutPort ρ a) (D.cutPort ρ b)
  have hsum (e : E) : t (e, false) + t (e, true) < 1 := by
    linarith [(htime (e, false)).2, (htime (e, true)).2]
  have trimSub (e : E) : (M e).support ⊆ (D.route e).support :=
    (D.route e).support_cutEnds_subset (htime (e, false)).1.le (htime (e, true)).1.le (hsum e)
  have hcut' (e : E) (v : ℕ) (hv : v ∈ G.vertices) {z : ℂ}
      (hz : z ∈ (M e).support) (hball : z ∈ Metric.closedBall (D.vertex v) ρ) :
      ∃ b, Dart.vertex (e, b) = v ∧ z = D.cutPort ρ (e, b) := by
    obtain ⟨i, u, hu, he⟩ := ((M e).mem_support_iff z).mp hz
    obtain ⟨b, _, hvb, hp⟩ := hcut e v hv i u hu (he.symm ▸ hball)
    exact ⟨b, hvb, he.symm.trans hp⟩
  have hinj := D.cutPort_injective_of_disjoint_balls hρ.1 hdeclared hR.nonzero
    hR.directions_injective hdisks
  have portBall (d : Dart G) : D.cutPort ρ d ∈ Metric.closedBall (D.vertex d.vertex) ρ := by
    rw [Metric.mem_closedBall, D.dist_cutPort hρ.1.le d (hR.nonzero d)]
  have portSphere (d : Dart G) : D.cutPort ρ d ∈ Metric.sphere (D.vertex d.vertex) ρ := by
    rw [Metric.mem_sphere, D.dist_cutPort hρ.1.le d (hR.nonzero d)]
  have endAvoid (e f : E) (hne : e ≠ f) (b : Bool) : (M e).endpoint b ∉ (M f).support := by
    rw [trimmedRoute_endpoint]
    intro hz
    obtain ⟨c, _, h⟩ := hcut' f _ (hdeclared (e, b)) hz (portBall (e, b))
    exact hne (congrArg Prod.fst (hinj h))
  have middleAvoid (e f : E) (hne : e ≠ f) (k : Fin ((M e).segments + 1)) :
      (M e).point k ∉ (M f).support := by
    by_cases hlo : k.val = 0
    · obtain rfl : k = 0 := Fin.ext hlo
      exact endAvoid e f hne false
    by_cases hhi : k.val = (D.route e).segments
    · obtain rfl : k = Fin.last (D.route e).segments := Fin.ext hhi
      exact endAvoid e f hne true
    intro hz
    have hpt : (M e).point k = (D.route e).point k := by
      simp only [M, trimmedRoute, Route.cutEnds, hlo, hhi, ↓reduceIte]
    obtain ⟨b, -, hb, -⟩ := hreg.point_eq_common_vertex_of_mem_support e f hne k
      (hpt ▸ trimSub f hz)
    cases b
    · exact hlo <| congrArg Fin.val <|
        hreg.points_injective e (hb.trans (D.endpoint_eq e false).symm)
    · exact hhi <| congrArg Fin.val <|
        hreg.points_injective e (hb.trans (D.endpoint_eq e true).symm)
  have chordBall (a b : Dart G) (hv : a.vertex = b.vertex) :
      (chord a b).support ⊆ Metric.closedBall (D.vertex a.vertex) ρ := by
    rw [Route.support_line]
    exact (convex_closedBall _ _).segment_subset (portBall a) (hv.symm ▸ portBall b)
  have chordEnd (a b : Dart G) (hv : a.vertex = b.vertex) (hne : a ≠ b) {z : ℂ}
      (hz : z ∈ (chord a b).support) (hs : z ∈ Metric.sphere (D.vertex a.vertex) ρ) :
      z = D.cutPort ρ a ∨ z = D.cutPort ρ b := by
    rw [Route.support_line, ← insert_endpoints_openSegment] at hz
    refine hz.imp_right (Or.resolve_right · fun ho => ?_)
    exact Set.disjoint_left.mp Metric.sphere_disjoint_ball hs
      (openSegment_subset_ball_of_ne (portBall a) (hv.symm ▸ portBall b) (hinj.ne hne) ho)
  have mixedDisjoint (e : E) (a b : Dart G) (hv : a.vertex = b.vertex) (hne : a ≠ b)
      (ha : a.1 ≠ e) (hb : b.1 ≠ e) : Disjoint (M e).support (chord a b).support := by
    rw [Set.disjoint_left]
    intro z hm hc
    obtain ⟨c, hcv, hcz⟩ := hcut' e a.vertex (hdeclared a) hm (chordBall a b hv hc)
    rcases chordEnd a b hv hne hc (hcz.symm ▸ hcv ▸ portSphere (e, c)) with he | he
    · exact ha (congrArg Prod.fst (hinj (he.symm.trans hcz)))
    · exact hb (congrArg Prod.fst (hinj (he.symm.trans hcz)))
  have portAvoidChord (a b c : Dart G) (hbc : b.vertex = c.vertex) (hne : b ≠ c)
      (hab : a ≠ b) (hac : a ≠ c) : D.cutPort ρ a ∉ (chord b c).support := by
    intro hz
    by_cases hv : a.vertex = b.vertex
    · rcases chordEnd b c hbc hne hz (hv ▸ portSphere a) with he | he
      · exact hab (hinj he)
      · exact hac (hinj he)
    exact Set.disjoint_left.mp (hdisks _ (hdeclared a) _ (hdeclared b) hv) (portBall a)
      (chordBall b c hbc hz)
  have ne (e f : E) (he : x e = true) (hf : y f = true) : e ≠ f := fun h =>
    hedges f (h ▸ he) hf
  have piecesNe {w : E → Bool} (R : ClosedPassages G w) (i : E ⊕ Fin R.count)
      (k : Fin (R.passageRoute D ρ i).segments) :
      (R.passageRoute D ρ i).point k.castSucc ≠ (R.passageRoute D ρ i).point k.succ := by
    cases i with
    | inl e =>
        exact ((hsimple e).cutEnds (htime (e, false)).1.le (htime (e, true)).1.le
          (hsum e)).segment_ne k
    | inr j => exact (Route.isSimple_line (hinj.ne (R.dart_ne j))).segment_ne k
  have avoid {w w' : E → Bool} (R : ClosedPassages G w) (S : ClosedPassages G w')
      (hsep : ∀ e f, w e = true → w' f = true → e ≠ f)
      (i : E ⊕ Fin R.count) (j : E ⊕ Fin S.count)
      (hi : R.passageWeight i = true) (hj : S.passageWeight j = true)
      (k : Fin ((R.passageRoute D ρ i).segments + 1)) :
      (R.passageRoute D ρ i).point k ∉ (S.passageRoute D ρ j).support := by
    rcases i with e | i <;> rcases j with f | j
    · exact middleAvoid e f (hsep e f hi hj) k
    · exact fun hz => Set.disjoint_left.mp
        (mixedDisjoint e (S.dart j false) (S.dart j true) (S.vertex_eq j) (S.dart_ne j)
          (hsep _ _ hi (S.supported j false)).symm (hsep _ _ hi (S.supported j true)).symm)
        ((M e).point_mem_support k) hz
    · exact fun hz => Set.disjoint_left.mp
        (mixedDisjoint f (R.dart i false) (R.dart i true) (R.vertex_eq i) (R.dart_ne i)
          (hsep _ _ (R.supported i false) hj) (hsep _ _ (R.supported i true) hj))
        hz (Route.point_mem_support _ k)
    · have hport (b : Bool) :
          D.cutPort ρ (R.dart i b) ∉ (S.passageRoute D ρ (.inr j)).support :=
        portAvoidChord (R.dart i b) (S.dart j false) (S.dart j true)
          (S.vertex_eq j) (S.dart_ne j)
          (fun h => hsep _ _ (R.supported i b) (S.supported j false) (congrArg Prod.fst h))
          (fun h => hsep _ _ (R.supported i b) (S.supported j true) (congrArg Prod.fst h))
      exact Fin.lastCases (hport true)
        (fun l => Subsingleton.elim (α := Fin 1) 0 l ▸ hport false) k
  have outsideParity (e f : E) (hne : e ≠ f) :
      (M e).intersectionParity (M f) = (D.route e).intersectionParity (D.route f) := by
    have cut (e f : E) (hne : e ≠ f) {q : Route} (hq : q.support ⊆ (D.route f).support) :
        (M e).intersectionParity q = (D.route e).intersectionParity q := by
      have outer (b : Bool) (z : ℂ)
          (hz : z ∈ segment ℝ ((D.route e).endpoint b) ((M e).endpoint b))
          (hw : z ∈ q.support) : z = (D.route e).endpoint b := by
        rw [D.endpoint_eq, trimmedRoute_endpoint] at hz
        rw [D.endpoint_eq]
        obtain ⟨_, _, he⟩ := D.eq_vertex_of_mem_cutPort_segment_and_route hρ.1 (e, b)
          (hR.nonzero (e, b)) hR.directions_injective f hne (hlocal _ (hdeclared (e, b)) f) hz
          (hq hw)
        exact he
      refine Route.intersectionParity_cutEnds_left (htime (e, false)).1.le
        (htime (e, true)).1.le (hsum e) (outer false) fun z hz => outer true z ?_
      exact segment_symm ℝ (M e).finish (D.route e).finish ▸ hz
    calc
      _ = (D.route e).intersectionParity (M f) := cut e f hne (trimSub f)
      _ = (M f).intersectionParity (D.route e) := Route.intersectionParity_symm _ _
      _ = (D.route f).intersectionParity (D.route e) := cut f e hne.symm (fun _ hz => hz)
      _ = _ := Route.intersectionParity_symm _ _
  have cancel := Route.sum_intersectionParity_eq_false_of_even
    (P.passageRoute D ρ) (Q.passageRoute D ρ) P.passageWeight Q.passageWeight
    (piecesNe P) (piecesNe Q) (avoid P Q ne) (fun i j hi hj => avoid Q P
      (fun f e hf he => (ne e f he hf).symm) j i hj hi)
    (P.sum_passageRoute_endpoints_eq_false D ρ) (Q.sum_passageRoute_endpoints_eq_false D ρ)
  refine ((BooleanRing.add_eq_zero' _ _).mp (Eq.trans ?_ cancel)).symm
  simp only [Fintype.sum_sum_type, passageWeight, passageRoute, Sum.elim_inl, Sum.elim_inr,
    Pi.one_apply, one_mul]
  congr 1
  · refine (sum_bool_mul_congr fun f hf => ?_).symm
    refine (congrArg₂ (· + ·) (sum_bool_mul_congr fun e he => outsideParity e f (ne e f he hf))
      (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero _)
    exact Route.intersectionParity_eq_false_of_disjoint (mixedDisjoint f _ _ (P.vertex_eq i)
      (P.dart_ne i) (ne _ _ (P.supported i false) hf) (ne _ _ (P.supported i true) hf)).symm
  · refine Finset.sum_congr rfl fun j _ => Eq.symm ?_
    refine (congrArg₂ (· + ·) (sum_bool_mul_eq_zero fun e he => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)).trans (zero_add _)
    · exact Route.intersectionParity_eq_false_of_disjoint (mixedDisjoint e _ _ (Q.vertex_eq j)
        (Q.dart_ne j) (ne _ _ he (Q.supported j false)).symm (ne _ _ he (Q.supported j true)).symm)
    · rw [Route.intersectionParity_line_line]
      exact decide_eq_decide.mpr
        (chord_inter_iff_alternates P Q hR hρ.1 hdeclared hdisks hedges i j)

open Classical in
/-- In an independently even drawing, if only one pair of passages can share a vertex,
its alternation bit counts the crossings between the two edges of each passage. -/
theorem decide_alternates_eq_sum_crossings_of_unique_shared_passages {G : Graph}
    {x y : Fin G.edges.length → Bool} (P : ClosedPassages G x) (Q : ClosedPassages G y)
    {D : PolygonalDrawing G} {r : RotationSystem G}
    (hR : D.Realizes r) (hreg : D.HasRegularContacts)
    (hsimple : ∀ e, (D.route e).IsSimple)
    (hvertices : Set.InjOn D.vertex {v | v ∈ G.vertices})
    (hdeclared : ∀ d : Dart G, d.vertex ∈ G.vertices)
    (hedges : ∀ e, x e = true → y e = true → False) (heven : D.EvenCrossings (fun _ => False))
    (i₀ : Fin P.count) (j₀ : Fin Q.count)
    (hunique : ∀ i j, (P.dart i false).vertex = (Q.dart j false).vertex → i = i₀ ∧ j = j₀) :
    decide (r.Alternates (P.dart i₀ false) (P.dart i₀ true) (Q.dart j₀ false) (Q.dart j₀ true)) =
      ∑ f ∈ {(Q.dart j₀ false).1, (Q.dart j₀ true).1},
        ∑ e ∈ {(P.dart i₀ false).1, (P.dart i₀ true).1},
          (D.route e).intersectionParity (D.route f) := by
  let leftEdges : Finset (Fin G.edges.length) := {(P.dart i₀ false).1, (P.dart i₀ true).1}
  let rightEdges : Finset (Fin G.edges.length) := {(Q.dart j₀ false).1, (Q.dart j₀ true).1}
  have findPort {z : Fin G.edges.length → Bool} (R : ClosedPassages G z)
      (d : Dart G) (hd : z d.1 = true) :
      ∃ k b, R.dart k b = d ∧ (R.dart k false).vertex = d.vertex := by
    obtain ⟨⟨k, b⟩, hk⟩ := R.ports.surjective ⟨d, hd⟩
    have hport : R.dart k b = d := congrArg Subtype.val hk
    refine ⟨k, b, hport, ?_⟩
    rw [← hport]
    cases b
    · rfl
    · exact R.vertex_eq k
  have noCrossing {e f : Fin G.edges.length} (hx : x e = true) (hy : y f = true)
      (houtside : e ∉ leftEdges ∨ f ∉ rightEdges) :
      (D.route e).intersectionParity (D.route f) = false := by
    apply heven e f (fun h => hedges e hx (h ▸ hy)) (.inl ?_)
    intro s t h
    obtain ⟨i, u, hP, hvi⟩ := findPort P (e, s) hx
    obtain ⟨j, w, hQ, hvj⟩ := findPort Q (f, t) hy
    obtain ⟨rfl, rfl⟩ := hunique i j (hvi.trans (h.trans hvj.symm))
    have hx' : e ∈ leftEdges := by
      have he : _ = e := congrArg Prod.fst hP
      rw [← he]
      cases u <;> simp [leftEdges]
    have hy' : f ∈ rightEdges := by
      have hf : _ = f := congrArg Prod.fst hQ
      rw [← hf]
      cases w <;> simp [rightEdges]
    exact houtside.elim (fun hne => hne hx') (fun hne => hne hy')
  have supported {z : Fin G.edges.length → Bool} (R : ClosedPassages G z)
      (k : Fin R.count) {e : Fin G.edges.length}
      (he : e ∈ ({(R.dart k false).1, (R.dart k true).1} : Finset _)) : z e = true := by
    rcases Finset.mem_insert.mp he with rfl | h
    · exact R.supported k false
    · rw [Finset.mem_singleton] at h
      simpa only [h] using R.supported k true
  have inner (f : Fin G.edges.length) (hf : y f = true) :
      (∑ e, x e * (D.route e).intersectionParity (D.route f)) =
        ∑ e ∈ leftEdges, (D.route e).intersectionParity (D.route f) := by
    calc
      _ = ∑ e ∈ leftEdges, x e * (D.route e).intersectionParity (D.route f) :=
        .symm <| Finset.sum_subset (Finset.subset_univ leftEdges) fun e _ he =>
          bool_mul_eq_zero fun h => noCrossing h hf (.inl he)
      _ = _ := Finset.sum_congr rfl fun e he => by
        rw [show x e = (1 : Bool) from supported P i₀ he, one_mul]
  rw [← r.intersectionParity_eq_decide_alternates_of_unique_shared_passages P Q i₀ j₀ hunique,
    P.intersectionParity_eq_sum_route_intersectionParity Q hR hreg hsimple
      hvertices hdeclared hedges]
  calc
    _ = ∑ f ∈ rightEdges, y f * ∑ e, x e * (D.route e).intersectionParity (D.route f) :=
      .symm <| Finset.sum_subset (Finset.subset_univ rightEdges) fun f _ hf =>
        bool_mul_eq_zero fun h => sum_bool_mul_eq_zero fun e hx => noCrossing hx h (.inr hf)
    _ = _ := Finset.sum_congr rfl fun f hf => by
      have hy := supported Q j₀ hf
      rw [inner f hy, show y f = (1 : Bool) from hy, one_mul]

/-- If two edge-disjoint closed passage systems meet at just one pair of passages,
that pair cannot alternate when every crossing count between the two edge supports is even. -/
theorem not_alternates_of_unique_shared_passages {G : Graph}
    {x y : Fin G.edges.length → Bool} (P : ClosedPassages G x) (Q : ClosedPassages G y)
    {D : PolygonalDrawing G} {r : RotationSystem G}
    (hR : D.Realizes r) (hreg : D.HasRegularContacts)
    (hsimple : ∀ e, (D.route e).IsSimple)
    (hvertices : Set.InjOn D.vertex {v | v ∈ G.vertices})
    (hdeclared : ∀ d : Dart G, d.vertex ∈ G.vertices)
    (hedges : ∀ e, x e = true → y e = true → False)
    (heven : ∀ e f, x e = true → y f = true →
      (D.route e).intersectionParity (D.route f) = false)
    (i₀ : Fin P.count) (j₀ : Fin Q.count)
    (hunique : ∀ i j, (P.dart i false).vertex = (Q.dart j false).vertex → i = i₀ ∧ j = j₀) :
    ¬ r.Alternates (P.dart i₀ false) (P.dart i₀ true) (Q.dart j₀ false) (Q.dart j₀ true) := by
  classical
  have hzero : r.intersectionParity P Q = false := by
    rw [P.intersectionParity_eq_sum_route_intersectionParity Q hR hreg hsimple
      hvertices hdeclared hedges]
    exact sum_bool_mul_eq_zero fun f hf => sum_bool_mul_eq_zero fun e he => heven e f he hf
  intro halt
  rw [r.intersectionParity_eq_decide_alternates_of_unique_shared_passages P Q i₀ j₀ hunique,
    decide_eq_true halt] at hzero
  cases hzero

end Cslib.Complexity.Graph.ClosedPassages
