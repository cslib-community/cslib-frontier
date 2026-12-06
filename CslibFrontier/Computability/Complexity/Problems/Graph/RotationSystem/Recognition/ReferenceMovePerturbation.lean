/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.IntersectionParity
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RegularContacts
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferenceRouteMoves
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Basic
public import CslibFrontier.Foundations.Geometry.Polygonal.Perturbation
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SimplifyRoutes
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Germs
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.FrozenReference
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferenceCrossings
import CslibFrontier.Foundations.Geometry.Polygonal.RouteInterior
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Reassembling reference routes after bend perturbation

Only bends of the middle routes move. The protected segments retain the outgoing
rays and the frozen reference edges stay literal. One simultaneous placement
preserves the prescribed ray parity and separates the moved bends.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open Polygonal

-- Wrap a middle route between two literal end segments.
private abbrev wrapLineEnds (a d : ℂ) (p : Route) : Route :=
  ((Route.line a p.start).concat p).concat (Route.line p.finish d)

private theorem finish_line_concat (a : ℂ) (p : Route) :
    ((Route.line a p.start).concat p).finish = p.finish :=
  Route.endpoint_concat (Route.line a p.start) p rfl true

private theorem germ_wrapLineEnds (a d : ℂ) (p : Route) (s : Bool) :
    (wrapLineEnds a d p).germ s =
      if s then (Route.line p.finish d).germ true else (Route.line a p.start).germ false := by
  rw [wrapLineEnds, Route.germ_concat _ _ (finish_line_concat a p), Route.germ_concat _ _ rfl]
  cases s <;> rfl

private theorem rayParity_wrapLineEnds (a d : ℂ) (p : Route) (u z : ℂ) :
    (wrapLineEnds a d p).rayParity u z =
      (Route.line a p.start).rayParity u z + p.rayParity u z +
        (Route.line p.finish d).rayParity u z := by
  rw [wrapLineEnds, Route.rayParity_concat _ _ (finish_line_concat a p),
    Route.rayParity_concat _ _ rfl]

private theorem eval_wrapLineEnds (a d : ℂ) (p : Route) (i : Fin (wrapLineEnds a d p).segments) :
    (i.val = 0 ∧ ∀ t : ℝ, (wrapLineEnds a d p).eval i t = AffineMap.lineMap a p.start t) ∨
      (∃ j : Fin p.segments, i.val = 1 + j.val ∧
        ∀ t : ℝ, (wrapLineEnds a d p).eval i t = p.eval j t) ∨
      (i.val = 1 + p.segments ∧
        ∀ t : ℝ, (wrapLineEnds a d p).eval i t = AffineMap.lineMap p.finish d t) := by
  rcases Route.concat_eval_cases ((Route.line a p.start).concat p) (Route.line p.finish d)
      (finish_line_concat a p) i with ⟨j, hij, he⟩ | ⟨j, hij, he⟩
  · rcases Route.concat_eval_cases (Route.line a p.start) p rfl j with
      ⟨k, hjk, hval⟩ | ⟨k, hjk, hval⟩
    · exact .inl ⟨hij.trans (hjk.trans (congrArg Fin.val (Fin.eq_zero k))),
        fun t => (he t).trans ((hval t).trans (Route.eval_line _ _ k t))⟩
    · exact .inr (.inl ⟨k, hij.trans hjk, fun t => (he t).trans (hval t)⟩)
  · refine .inr (.inr ⟨?_, fun t => (he t).trans (Route.eval_line _ _ j t)⟩)
    rw [hij, Route.segments_concat, Fin.eq_zero j, Fin.val_zero, Nat.add_zero]
    rfl

private theorem points_injective_line {a b : ℂ} (hab : a ≠ b) :
    Function.Injective (Route.line a b).point := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hab hij).elim | exact (hab hij.symm).elim

private theorem injective_points_wrapLineEnds (a d : ℂ) (p : Route)
    (hp : Function.Injective p.point) (hne : a ≠ d) (ha : a ∉ p.support) (hd : d ∉ p.support) :
    Function.Injective (wrapLineEnds a d p).point := by
  have hleft : Function.Injective ((Route.line a p.start).concat p).point := by
    refine Route.points_injective_concat _ _ rfl
      (points_injective_line fun h => ha (h ▸ p.point_mem_support 0)) hp fun k b => ?_
    fin_cases k
    · exact fun h => ha ((show a = p.point b.succ from h) ▸ p.point_mem_support b.succ)
    · exact fun h => Fin.succ_ne_zero b (hp (show p.point 0 = p.point b.succ from h).symm)
  refine Route.points_injective_concat _ _ (Route.endpoint_concat _ _ rfl true) hleft
    (points_injective_line fun h => hd (h.symm ▸ p.point_mem_support (Fin.last _))) fun k b => ?_
  rw [Fin.eq_zero b]
  change ((Route.line a p.start).concat p).point k ≠ d
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · rw [show ((Route.line a p.start).concat p).point 0 = a from Route.endpoint_concat _ _ rfl false]
    exact hne
  · intro h
    have he : ((Route.line a p.start).concat p).eval i 1 = d :=
      (AffineMap.lineMap_apply_one _ _).trans h
    rcases Route.concat_eval_cases (Route.line a p.start) p rfl i with ⟨_, _, hv⟩ | ⟨j, _, hv⟩
    · exact hd ((by simpa only [Route.eval_line, AffineMap.lineMap_apply_one] using
        (hv 1).symm.trans he : p.start = d) ▸ p.point_mem_support 0)
    · exact hd (((hv 1).symm.trans he) ▸ p.at_mem_support j ⟨zero_le_one, le_rfl⟩)

private theorem mem_affineSpan_of_mem_segment {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    z ∈ affineSpan ℝ ({a, b} : Set ℂ) := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, _, rfl⟩ := hz
  exact AffineMap.lineMap_mem_affineSpan_pair t a b

private theorem ne_of_mem_openSegment {a b z : ℂ} (hab : a ≠ b) (hz : z ∈ openSegment ℝ a b) :
    z ≠ a ∧ z ≠ b :=
  ⟨fun h => hab (left_mem_openSegment_iff.mp (h ▸ hz)),
    fun h => hab (right_mem_openSegment_iff.mp (h ▸ hz))⟩

private theorem im_lineMap_ne_of_ne {a b : ℂ} (hab : a.im ≠ b.im) {s t : ℝ} (hst : s ≠ t) :
    (AffineMap.lineMap a b s).im ≠ (AffineMap.lineMap a b t).im := by
  intro h
  simp only [AffineMap.lineMap_apply_module', Complex.add_im, Complex.smul_im, Complex.sub_im,
    smul_eq_mul] at h
  have hz : (s - t) * (b.im - a.im) = 0 := by linarith only [h]
  exact hab (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hst))).symm

-- Index each middle segment, stub, and frozen edge separately.
private abbrev FixedPiece {E : Type*} (frozen : E → Prop) :=
  ({e // ¬ frozen e} × Bool) ⊕ {e // frozen e}

private abbrev SegmentPiece {E : Type*} (frozen : E → Prop)
    (middle : {e // ¬ frozen e} → Route) :=
  ((e : {e // ¬ frozen e}) × Fin (middle e).segments) ⊕ FixedPiece frozen

private def pieceEdge {E : Type*} {frozen : E → Prop}
    {middle : {e // ¬ frozen e} → Route} : SegmentPiece frozen middle → E
  | .inl j => j.1.val
  | .inr (.inl (e, _)) => e.val
  | .inr (.inr e) => e.val

private def pieceIndex {E : Type*} {frozen : E → Prop}
    {middle : {e // ¬ frozen e} → Route} : SegmentPiece frozen middle → ℕ
  | .inl j => 1 + j.2.val
  | .inr (.inl (e, b)) => if b then 1 + (middle e).segments else 0
  | .inr (.inr _) => 0

private noncomputable def fixedPieceEndpoints {E : Type*} {frozen : E → Prop}
    (vertex : E → Bool → ℂ) (port : {e // ¬ frozen e} → Bool → ℂ) : FixedPiece frozen → ℂ × ℂ
  | .inl (e, false) => (vertex e.val false, port e false)
  | .inl (e, true) => (port e true, vertex e.val true)
  | .inr e => (vertex e.val false, vertex e.val true)

private noncomputable def pieceEndpoints {E : Type*} {frozen : E → Prop}
    {middle : {e // ¬ frozen e} → Route} (vertex : E → Bool → ℂ) :
    SegmentPiece frozen middle → ℂ × ℂ
  | .inl j => ((middle j.1).point j.2.castSucc, (middle j.1).point j.2.succ)
  | .inr k => fixedPieceEndpoints vertex (fun e s => (middle e).endpoint s) k

private theorem exists_segment_piece_embedding {G : Graph} (D : PolygonalDrawing G)
    (frozen : Fin G.edges.length → Prop) (middle : {e // ¬ frozen e} → Route)
    (vertex : Fin G.edges.length → Bool → ℂ)
    (hfree : ∀ e : {e // ¬ frozen e}, D.route e.val = wrapLineEnds (vertex e.val false)
      (vertex e.val true) (middle e))
    (hfrozen : ∀ e, frozen e → D.route e = Route.line (vertex e false) (vertex e true)) :
    ∃ trace : D.SegmentIndex ↪ SegmentPiece frozen middle,
      (∀ i, pieceEdge (trace i) = i.1) ∧
      ∀ i, (D.segmentStart i, D.segmentFinish i) = pieceEndpoints vertex (trace i) := by
  classical
  have endpoints_eq (r : Route) (i : Fin r.segments) (a b : ℂ)
      (h : ∀ t, r.eval i t = AffineMap.lineMap a b t) :
      (r.point i.castSucc, r.point i.succ) = (a, b) :=
    Prod.ext (by simpa only [Route.eval, AffineMap.lineMap_apply_zero] using h 0)
      (by simpa only [Route.eval, AffineMap.lineMap_apply_one] using h 1)
  have hexists (e : Fin G.edges.length) : ∀ i : Fin (D.route e).segments,
      ∃ k : SegmentPiece frozen middle, pieceEdge k = e ∧ pieceIndex k = i.val ∧
        ((D.route e).point i.castSucc, (D.route e).point i.succ) = pieceEndpoints vertex k := by
    by_cases he : frozen e
    · rw [hfrozen e he]
      exact fun i => ⟨.inr (.inr ⟨e, he⟩), rfl, congrArg Fin.val (Fin.eq_zero i).symm,
        endpoints_eq _ i _ _ (Route.eval_line _ _ i)⟩
    · let f : {e // ¬ frozen e} := ⟨e, he⟩
      rw [show D.route e = _ from hfree f]
      intro i
      rcases eval_wrapLineEnds (vertex e false) (vertex e true) (middle f) i with
        ⟨hi, hval⟩ | ⟨j, hi, hval⟩ | ⟨hi, hval⟩
      · exact ⟨.inr (.inl (f, false)), rfl, hi.symm, endpoints_eq _ i _ _ hval⟩
      · exact ⟨.inl ⟨f, j⟩, rfl, hi.symm, endpoints_eq _ i _ _ hval⟩
      · exact ⟨.inr (.inl (f, true)), rfl, hi.symm, endpoints_eq _ i _ _ hval⟩
  choose source hsource using fun i : D.SegmentIndex => hexists i.1 i.2
  refine ⟨⟨source, ?_⟩, fun i => (hsource i).1, fun i => (hsource i).2.2⟩
  rintro ⟨e, i⟩ ⟨f, j⟩ h
  have hedge : e = f :=
    (hsource ⟨e, i⟩).1.symm.trans ((congrArg pieceEdge h).trans (hsource ⟨f, j⟩).1)
  subst hedge
  exact congrArg (Sigma.mk e) (Fin.ext
    ((hsource ⟨e, i⟩).2.1.symm.trans ((congrArg pieceIndex h).trans (hsource ⟨e, j⟩).2.1)))

private abbrev isFrozen (I : FixedRotationInput)
    (e : Fin (subdivisionGraph I).edges.length) : Prop :=
  ((frame I).segments.getD e.val ((0, 0), false)).frozen = true

private noncomputable abbrev refPort (I : FixedRotationInput) (δ : ℝ)
    (d : Dart (subdivisionGraph I)) : ℂ :=
  AffineMap.lineMap ((referenceDrawing I).vertex d.vertex)
    (((referenceDrawing I).route d.1).eval 0 (1 / 2)) δ

private noncomputable abbrev refFixedEndpts (I : FixedRotationInput) (δ : ℝ) :
    FixedPiece (isFrozen I) → ℂ × ℂ :=
  fixedPieceEndpoints (fun e s => (referenceDrawing I).vertex (Dart.vertex (e, s)))
    (fun e s => refPort I δ (e.val, s))

private abbrev refVerts (I : FixedRotationInput) : Set ℂ :=
  (referenceDrawing I).vertex '' {v | v ∈ (subdivisionGraph I).vertices}

private abbrev middleBend {E : Type*} {frozen : E → Prop} (q : {e // ¬ frozen e} → Route)
    (d : (e : {e // ¬ frozen e}) × Fin (q e).bends) : ℂ :=
  (q d.1).point d.2.castSucc.succ

private abbrev fixedPointsSet (I : FixedRotationInput)
    (q : {e : Fin (subdivisionGraph I).edges.length // ¬ isFrozen I e} → Route) : Set ℂ :=
  refVerts I ∪ Set.range (fun e => (q e).start) ∪ Set.range (fun e => (q e).finish)

private theorem dart_vertex_mem {I : FixedRotationInput} (hI : Valid I)
    (d : Dart (subdivisionGraph I)) : d.vertex ∈ (subdivisionGraph I).vertices :=
  RotationSystem.vertex_mem (subdivisionGraph_endpoints_declared hI) d

private theorem dart_vertex_mem_refVerts {I : FixedRotationInput} (hI : Valid I)
    (d : Dart (subdivisionGraph I)) : (referenceDrawing I).vertex d.vertex ∈ refVerts I :=
  ⟨d.vertex, dart_vertex_mem hI d, rfl⟩

private theorem ref_endpoints_ne {I : FixedRotationInput} (hI : Valid I)
    (e : Fin (subdivisionGraph I).edges.length) :
    (referenceDrawing I).vertex (Dart.vertex (e, false)) ≠
      (referenceDrawing I).vertex (Dart.vertex (e, true)) :=
  fun h => referenceDrawing_segment_im_ne hI e 0 (congrArg Complex.im h)

private theorem reference_frozen_disjoint_open {I : FixedRotationInput} (hI : Valid I)
    {e f : Fin (subdivisionGraph I).edges.length} (hef : e ≠ f)
    (he : isFrozen I e) (hf : isFrozen I f) :
    let ref := referenceDrawing I
    let a (i : Fin (subdivisionGraph I).edges.length) := ref.vertex (Dart.vertex (i, false))
    let b (i : Fin (subdivisionGraph I).edges.length) := ref.vertex (Dart.vertex (i, true))
    Disjoint (segment ℝ (a e) (b e)) (openSegment ℝ (a f) (b f)) := by
  have stored (i : Fin (subdivisionGraph I).edges.length) (hi : isFrozen I i) :
      ((subdivide I)[i.val]'(by simpa only [subdivisionGraph, List.length_map] using
        i.isLt)).frozen = true := by
    have hidx : i.val < (subdivide I).length := by
      simpa only [subdivisionGraph, List.length_map] using i.isLt
    simpa only [isFrozen, frame, List.getD_eq_getElem _ _ hidx] using hi
  refine Set.disjoint_left.mpr fun z hz hw => ?_
  rw [segment_eq_image_lineMap] at hz
  rw [openSegment_eq_image_lineMap] at hw
  obtain ⟨s, hs, hsz⟩ := hz
  obtain ⟨t, ht, htz⟩ := hw
  have hval : ((referenceDrawing I).route e).eval 0 s = ((referenceDrawing I).route f).eval 0 t :=
    (Route.eval_line _ _ _ _).trans ((hsz.trans htz.symm).trans (Route.eval_line _ _ _ _).symm)
  obtain ⟨_, c, _, hc, _⟩ := referenceDrawing_frozen_edge_contacts hI e f hef
    (stored e he) (stored f hf) 0 0 hs ⟨ht.1.le, ht.2.le⟩ hval
  exact Route.not_atEnd_of_mem_Ioo _ 0 ht c hc

-- Fixed-piece separation, non-horizontality, and vertex contact for short reference stubs.
private structure ReferenceStubGeometry (I : FixedRotationInput) where
  δ : ℝ
  hδ : δ ∈ Set.Ioo (0 : ℝ) 1
  port_inj : Function.Injective (refPort I δ)
  fixed_im_ne : ∀ k : FixedPiece (isFrozen I),
    (refFixedEndpts I δ k).1.im ≠ (refFixedEndpts I δ k).2.im
  port_notMem_other : ∀ (d : Dart (subdivisionGraph I))
    (f : Fin (subdivisionGraph I).edges.length),
    d.1 ≠ f → refPort I δ d ∉ ((referenceDrawing I).route f).support
  stub_vertex_contact : ∀ (d : Dart (subdivisionGraph I)) {t : ℝ}, t ∈ Set.Icc 0 1 →
    ∀ v ∈ (subdivisionGraph I).vertices,
      AffineMap.lineMap ((referenceDrawing I).vertex d.vertex) (refPort I δ d) t =
        (referenceDrawing I).vertex v → t = 0 ∧ d.vertex = v
  fixed_disjoint_open : ∀ k l : FixedPiece (isFrozen I), k ≠ l →
    Disjoint (segment ℝ (refFixedEndpts I δ k).1 (refFixedEndpts I δ k).2)
      (openSegment ℝ (refFixedEndpts I δ l).1 (refFixedEndpts I δ l).2)
  port_notMem_open : ∀ (x : {e // ¬ isFrozen I e} × Bool) (k : FixedPiece (isFrozen I)),
    refPort I δ (x.1.val, x.2) ∉ openSegment ℝ (refFixedEndpts I δ k).1 (refFixedEndpts I δ k).2

private theorem exists_reference_stub_geometry {I : FixedRotationInput} (hI : Valid I) :
    Nonempty (ReferenceStubGeometry I) := by
  let G := subdivisionGraph I
  let ref := referenceDrawing I
  let Free := {e : Fin G.edges.length // ¬ isFrozen I e}
  obtain ⟨ρ, hρ, δ, hδ, hboxes, hlocal, hstub⟩ := exists_reference_move_stub_isolation hI
  obtain ⟨hcut, hportInj, hportAvoid⟩ := hstub δ ⟨hδ.1, le_rfl⟩
  have hportNe (d : Dart G) : ref.vertex d.vertex ≠ refPort I δ d := fun h =>
    hportAvoid d ⟨d.vertex, dart_vertex_mem hI d, h⟩
  have hportIm : ∀ d : Dart G, (ref.vertex d.vertex).im ≠ (refPort I δ d).im := by
    rintro ⟨e, s⟩
    have hab : (ref.vertex (Dart.vertex (e, false))).im ≠ (ref.vertex (Dart.vertex (e, true))).im :=
      referenceDrawing_segment_im_ne hI e 0
    have hmid : (ref.vertex (Dart.vertex (e, s))).im ≠ ((ref.route e).eval 0 (1 / 2 : ℝ)).im := by
      rw [show (ref.route e).eval 0 (1 / 2 : ℝ) = AffineMap.lineMap
        (ref.vertex (Dart.vertex (e, false))) (ref.vertex (Dart.vertex (e, true))) (1 / 2 : ℝ) from
        Route.eval_line ..]
      cases s
      · simpa only [AffineMap.lineMap_apply_zero] using
          im_lineMap_ne_of_ne hab (by norm_num : (0 : ℝ) ≠ 1 / 2)
      · simpa only [AffineMap.lineMap_apply_one] using
          im_lineMap_ne_of_ne hab (by norm_num : (1 : ℝ) ≠ 1 / 2)
    simpa only [AffineMap.lineMap_apply_zero] using im_lineMap_ne_of_ne hmid hδ.1.ne
  have hportMiss (d : Dart G) (f : Fin G.edges.length) (hdf : d.1 ≠ f)
      (h : refPort I δ d ∈ (ref.route f).support) : False := by
    obtain ⟨hb, hs⟩ := hcut d (right_mem_segment ℝ _ _)
    exact hportNe d (hlocal d.vertex (dart_vertex_mem hI d) d.1 f hdf _ hb hs h).symm
  have hstubVertex (d : Dart G) {t : ℝ} (ht : t ∈ Set.Icc 0 1) {v : ℕ} (hv : v ∈ G.vertices)
      (he : AffineMap.lineMap (ref.vertex d.vertex) (refPort I δ d) t = ref.vertex v) :
      t = 0 ∧ d.vertex = v := by
    have hball : ref.vertex v ∈ Metric.closedBall (ref.vertex d.vertex) ρ :=
      he ▸ (hcut d (lineMap_mem_segment ℝ _ _ ht)).1
    have hdv : d.vertex = v := by_contra fun hne =>
      Set.disjoint_left.mp (hboxes _ (dart_vertex_mem hI d) _ hv hne)
        hball (Metric.mem_closedBall_self hρ.le)
    exact ⟨(AffineMap.lineMap_eq_left_iff.mp (hdv ▸ he)).resolve_left (hportNe d), hdv⟩
  have stub_segs (x : Free × Bool) :
      segment ℝ (refFixedEndpts I δ (.inl x)).1 (refFixedEndpts I δ (.inl x)).2 =
        segment ℝ (ref.vertex (Dart.vertex (x.1.val, x.2))) (refPort I δ (x.1.val, x.2)) ∧
      openSegment ℝ (refFixedEndpts I δ (.inl x)).1 (refFixedEndpts I δ (.inl x)).2 =
        openSegment ℝ (ref.vertex (Dart.vertex (x.1.val, x.2))) (refPort I δ (x.1.val, x.2)) := by
    rcases x with ⟨_, _ | _⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨segment_symm ℝ _ _, openSegment_symm ℝ _ _⟩
  have stub_other_contact (y : Free × Bool) (k : FixedPiece (isFrozen I)) (hne : k ≠ .inl y)
      {z : ℂ} (hy : z ∈ segment ℝ (ref.vertex (Dart.vertex (y.1.val, y.2)))
        (refPort I δ (y.1.val, y.2)))
      (hk : z ∈ segment ℝ (refFixedEndpts I δ k).1 (refFixedEndpts I δ k).2) :
      z = ref.vertex (Dart.vertex (y.1.val, y.2)) := by
    obtain ⟨hyb, hys⟩ := hcut (y.1.val, y.2) hy
    rcases k with ⟨e, s⟩ | e
    · obtain ⟨hxb, hxs⟩ := hcut (e.val, s) ((stub_segs (e, s)).1 ▸ hk)
      by_cases hef : e.val = y.1.val
      · obtain rfl : e = y.1 := Subtype.ext hef
        have hneV : Dart.vertex (y.1.val, s) ≠ Dart.vertex (y.1.val, y.2) := by
          rcases y with ⟨e', t⟩
          cases s <;> cases t
          exacts [(hne rfl).elim, (subdivision_endpoint_spec hI e'.val).2,
            (subdivision_endpoint_spec hI e'.val).2.symm, (hne rfl).elim]
        exact (Set.disjoint_left.mp
          (hboxes _ (dart_vertex_mem hI (y.1.val, s)) _ (dart_vertex_mem hI (y.1.val, y.2)) hneV)
          hxb hyb).elim
      · exact hlocal _ (dart_vertex_mem hI (y.1.val, y.2)) y.1.val e.val (Ne.symm hef) z hyb hys hxs
    · exact hlocal _ (dart_vertex_mem hI (y.1.val, y.2)) y.1.val e.val
        (fun h => y.1.property (h ▸ e.property)) z hyb hys ((Route.support_line _ _).symm ▸ hk)
  have hfixDisj (k l : FixedPiece (isFrozen I)) (hne : k ≠ l) :
      Disjoint (segment ℝ (refFixedEndpts I δ k).1 (refFixedEndpts I δ k).2)
        (openSegment ℝ (refFixedEndpts I δ l).1 (refFixedEndpts I δ l).2) := by
    refine Set.disjoint_left.mpr fun z hz hw => ?_
    rcases l with y | f
    · have h := stub_other_contact y k hne
        ((stub_segs y).1 ▸ openSegment_subset_segment ℝ _ _ hw) hz
      rw [(stub_segs y).2, h] at hw
      exact hportNe (y.1.val, y.2) (left_mem_openSegment_iff.mp hw)
    · rcases k with x | e
      · have h := stub_other_contact x (.inr f) (by simp)
          ((stub_segs x).1 ▸ hz) (openSegment_subset_segment ℝ _ _ hw)
        exact ref.vertex_notMem_openSegment_of_vertex_contacts (Dart.vertex (x.1.val, x.2))
          (fun e i _ ht => referenceDrawing_vertex_contacts hI e i ht
            (dart_vertex_mem hI (x.1.val, x.2))) ⟨f.val, 0⟩ (h ▸ hw)
      · exact Set.disjoint_left.mp (reference_frozen_disjoint_open hI
          (fun h => hne (congrArg Sum.inr (Subtype.ext h))) e.property f.property) hz hw
  refine ⟨⟨δ, hδ, hportInj, ?_, hportMiss, fun d _ ht v hv => hstubVertex d ht hv,
    hfixDisj, fun x k hw => ?_⟩⟩
  · rintro (⟨e, _ | _⟩ | e)
    exacts [hportIm (e.val, false), (hportIm (e.val, true)).symm,
      referenceDrawing_segment_im_ne hI e.val 0]
  · by_cases hk : k = .inl x
    · rw [hk, (stub_segs x).2] at hw
      exact hportNe (x.1.val, x.2) (right_mem_openSegment_iff.mp hw)
    · exact Set.disjoint_left.mp (hfixDisj (.inl x) k (Ne.symm hk))
        ((stub_segs x).1 ▸ right_mem_segment ℝ _ _) hw

-- Bundled geometry of a reassembled drawing whose middle bends are in general position.
private structure PerturbedDrawing (I : FixedRotationInput) where
  hI : Valid I
  S : ReferenceStubGeometry I
  q : {e : Fin (subdivisionGraph I).edges.length // ¬ isFrozen I e} → Route
  D : PolygonalDrawing (subdivisionGraph I)
  hDvertex : D.vertex = (referenceDrawing I).vertex
  hDfree : ∀ e : {e // ¬ isFrozen I e}, D.route e.val =
    wrapLineEnds ((referenceDrawing I).vertex (Dart.vertex (e.val, false)))
      ((referenceDrawing I).vertex (Dart.vertex (e.val, true))) (q e)
  hDfrozen : ∀ e, isFrozen I e → D.route e = (referenceDrawing I).route e
  hqEnd : ∀ e s, (q e).endpoint s = refPort I S.δ (e.val, s)
  hbends : ∀ e, 0 < (q e).bends
  hqMiss : ∀ e, ∀ v ∈ (subdivisionGraph I).vertices,
    (referenceDrawing I).vertex v ∉ (q e).support
  trace : D.SegmentIndex ↪ SegmentPiece (isFrozen I) q
  htraceEdge : ∀ i, pieceEdge (trace i) = i.1
  htrace : ∀ i, (D.segmentStart i, D.segmentFinish i) =
    pieceEndpoints (fun e s => (referenceDrawing I).vertex (Dart.vertex (e, s))) (trace i)
  hinj : Function.Injective (middleBend q)
  hfixed : ∀ d, middleBend q d ∉ fixedPointsSet I q
  hspans : ∀ d a b, a ∈ fixedPointsSet I q ∪ Set.range (middleBend q) →
    b ∈ fixedPointsSet I q ∪ Set.range (middleBend q) → a ≠ b →
    middleBend q d ≠ a → middleBend q d ≠ b → middleBend q d ∉ affineSpan ℝ ({a, b} : Set ℂ)
  htriple : Cslib.NoTripleLineContact (fixedPointsSet I q ∪ Set.range (middleBend q))
    (Set.range (middleBend q))
  hheight : ∀ d z, z ∈ fixedPointsSet I q ∪ Set.range (middleBend q) →
    middleBend q d ≠ z → (middleBend q d).im ≠ z.im

private abbrev PerturbedDrawing.pointOwned {I : FixedRotationInput} (M : PerturbedDrawing I)
    (e : Fin (subdivisionGraph I).edges.length) (z : ℂ) : Prop :=
  z ∈ refVerts I ∨
    (∃ x : {e // ¬ isFrozen I e} × Bool, x.1.val = e ∧ (M.q x.1).endpoint x.2 = z) ∨
    ∃ x : (f : {e // ¬ isFrozen I e}) × Fin (M.q f).bends, x.1.val = e ∧ middleBend M.q x = z

private theorem PerturbedDrawing.qEnd_injective {I : FixedRotationInput} (M : PerturbedDrawing I) :
    Function.Injective (fun x : {e // ¬ isFrozen I e} × Bool => (M.q x.1).endpoint x.2) :=
  fun x y h =>
    let hp := M.S.port_inj ((M.hqEnd x.1 x.2).symm.trans (h.trans (M.hqEnd y.1 y.2)))
    Prod.ext (Subtype.ext (congrArg Prod.fst hp))
      (congrArg (fun d : Dart (subdivisionGraph I) => d.2) hp)

private theorem PerturbedDrawing.vertex_contacts {I : FixedRotationInput} (M : PerturbedDrawing I) :
    ∀ e (i : Fin (M.D.route e).segments) (t : ℝ), t ∈ Set.Icc 0 1 →
      ∀ v ∈ (subdivisionGraph I).vertices, (M.D.route e).eval i t = M.D.vertex v →
        ∃ side, (M.D.route e).AtEnd i t side ∧ Dart.vertex (e, side) = v := by
  intro e
  rw [M.hDvertex]
  by_cases he : isFrozen I e
  · rw [M.hDfrozen e he]
    exact fun i _ ht _ hv h => referenceDrawing_vertex_contacts M.hI e i ht hv h
  · let f : {e // ¬ isFrozen I e} := ⟨e, he⟩
    rw [M.hDfree f]
    intro i t ht v hv hhit
    rcases eval_wrapLineEnds _ _ (M.q f) i with ⟨hi, hval⟩ | ⟨j, _, hval⟩ | ⟨hi, hval⟩
    · have hh := (hval t).symm.trans hhit
      rw [show (M.q f).start = refPort I M.S.δ (e, false) from M.hqEnd f false] at hh
      obtain ⟨ht0, hvert⟩ := M.S.stub_vertex_contact (e, false) ht v hv hh
      exact ⟨false, by simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte,
        hi, ht0, Nat.cast_zero, add_zero], hvert⟩
    · exact (M.hqMiss f v hv (((hval t).symm.trans hhit) ▸ (M.q f).at_mem_support j ht)).elim
    · have hh := (hval t).symm.trans hhit
      rw [← AffineMap.lineMap_apply_one_sub,
        show (M.q f).finish = refPort I M.S.δ (e, true) from M.hqEnd f true] at hh
      obtain ⟨ht1, hvert⟩ := M.S.stub_vertex_contact (e, true)
        ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ v hv hh
      refine ⟨true, ?_, hvert⟩
      simp only [Route.AtEnd, Route.position, ↓reduceIte, hi, (sub_eq_zero.mp ht1).symm,
        wrapLineEnds, Route.segments_concat]
      change (↑(1 + (M.q f).segments) : ℝ) + 1 = ↑(1 + (M.q f).segments + 1)
      simp only [Nat.cast_add, Nat.cast_one]

private theorem PerturbedDrawing.point_owned {I : FixedRotationInput} (M : PerturbedDrawing I)
    (e : Fin (subdivisionGraph I).edges.length) (k : Fin ((M.D.route e).segments + 1)) :
    M.pointOwned e ((M.D.route e).point k) := by
  let endpts := pieceEndpoints (fun f s => (referenceDrawing I).vertex (Dart.vertex (f, s)))
    (middle := M.q)
  have middle_owned (f : {e // ¬ isFrozen I e}) (j : Fin ((M.q f).bends + 2)) :
      M.pointOwned f.val ((M.q f).point j) :=
    Fin.lastCases (.inr (.inl ⟨(f, true), rfl, rfl⟩))
      (fun j => Fin.cases (.inr (.inl ⟨(f, false), rfl, rfl⟩))
        (fun l => .inr (.inr ⟨⟨f, l⟩, rfl, rfl⟩)) j) j
  have piece_owned (p : SegmentPiece (isFrozen I) M.q) :
      M.pointOwned (pieceEdge p) (endpts p).1 ∧ M.pointOwned (pieceEdge p) (endpts p).2 := by
    rcases p with ⟨f, j⟩ | (⟨f, _ | _⟩ | f)
    · exact ⟨middle_owned f _, middle_owned f _⟩
    · exact ⟨.inl (dart_vertex_mem_refVerts M.hI (f.val, false)),
        .inr (.inl ⟨(f, false), rfl, rfl⟩)⟩
    · exact ⟨.inr (.inl ⟨(f, true), rfl, rfl⟩), .inl (dart_vertex_mem_refVerts M.hI (f.val, true))⟩
    · exact ⟨.inl (dart_vertex_mem_refVerts M.hI (f.val, false)),
        .inl (dart_vertex_mem_refVerts M.hI (f.val, true))⟩
  refine Fin.lastCases ?_ (fun i => ?_) k
  · have h := (piece_owned (M.trace ⟨e, Fin.last (M.D.route e).bends⟩)).2
    rwa [M.htraceEdge, ← congrArg Prod.snd (M.htrace _)] at h
  · have h := (piece_owned (M.trace ⟨e, i⟩)).1
    rwa [M.htraceEdge, ← congrArg Prod.fst (M.htrace _)] at h

private theorem PerturbedDrawing.shared_ends_are_vertices {I : FixedRotationInput}
    (M : PerturbedDrawing I) : M.D.SharedSegmentEndsAreVertices := by
  intro i j hij s t hs ht he
  rw [M.hDvertex]
  have eval_owned (idx : M.D.SegmentIndex) {u : ℝ} (hu : u ∈ ({0, 1} : Set ℝ)) :
      M.pointOwned idx.1 ((M.D.route idx.1).eval idx.2 u) := by
    rcases hu with rfl | rfl
    · simpa only [Route.eval, AffineMap.lineMap_apply_zero] using M.point_owned idx.1 idx.2.castSucc
    · simpa only [Route.eval, AffineMap.lineMap_apply_one] using M.point_owned idx.1 idx.2.succ
  have hportMem (e : {e // ¬ isFrozen I e}) (b : Bool) :
      (M.q e).endpoint b ∈ fixedPointsSet I M.q := by
    cases b <;> [exact .inl (.inr ⟨e, rfl⟩); exact .inr ⟨e, rfl⟩]
  have hj : M.pointOwned j.1 ((M.D.route i.1).eval i.2 s) := he.symm ▸ eval_owned j ht
  rcases eval_owned i hs with hv' | ⟨x, hx, hpx⟩ | ⟨x, hx, hpx⟩
  · exact hv'
  · rcases hj with hv' | ⟨y, hy, hpy⟩ | ⟨y, _, hpy⟩
    · exact hv'
    · exact (hij (hx.symm.trans
        ((congrArg (·.1.val) (M.qEnd_injective (hpx.trans hpy.symm))).trans hy))).elim
    · exact (M.hfixed y (hpy.trans hpx.symm ▸ hportMem x.1 x.2)).elim
  · rcases hj with hv' | ⟨y, _, hpy⟩ | ⟨y, hy, hpy⟩
    · exact hv'
    · exact (M.hfixed x (hpx.trans hpy.symm ▸ hportMem y.1 y.2)).elim
    · exact (hij (hx.symm.trans ((congrArg (·.1.val) (M.hinj (hpx.trans hpy.symm))).trans hy))).elim

private theorem PerturbedDrawing.point_notMem_ref_support {I : FixedRotationInput}
    (M : PerturbedDrawing I) (e f : Fin (subdivisionGraph I).edges.length)
    (hind : ∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c))
    (k : Fin ((M.D.route e).segments + 1)) :
    (M.D.route e).point k ∉ ((referenceDrawing I).route f).support := by
  intro h
  rcases M.point_owned e k with ⟨v, hv, hvp⟩ | ⟨x, hx, hxp⟩ | ⟨x, _, hxp⟩
  · obtain ⟨i, s, hs, hse⟩ :=
      ((M.D.route e).mem_support_iff _).mp (hvp.symm ▸ (M.D.route e).point_mem_support k)
    obtain ⟨j, t, ht, htf⟩ := (((referenceDrawing I).route f).mem_support_iff _).mp (hvp.symm ▸ h)
    obtain ⟨b, _, hb⟩ := M.vertex_contacts e i s hs v hv (hse.trans (congrFun M.hDvertex.symm v))
    obtain ⟨c, _, hc⟩ := referenceDrawing_vertex_contacts M.hI f j ht hv htf
    exact hind b c (hb.trans hc.symm)
  · have hef : x.1.val ≠ f := fun heq =>
      hind false false (congrArg (fun j => Dart.vertex (j, false)) (hx.symm.trans heq))
    exact M.S.port_notMem_other (x.1.val, x.2) f hef (M.hqEnd x.1 x.2 ▸ hxp.symm ▸ h)
  · exact M.hspans x _ _ (.inl (.inl (.inl (dart_vertex_mem_refVerts M.hI (f, false)))))
      (.inl (.inl (.inl (dart_vertex_mem_refVerts M.hI (f, true))))) (ref_endpoints_ne M.hI f)
      (fun heq => M.hfixed x (heq.symm ▸ .inl (.inl (dart_vertex_mem_refVerts M.hI (f, false)))))
      (fun heq => M.hfixed x (heq.symm ▸ .inl (.inl (dart_vertex_mem_refVerts M.hI (f, true)))))
      (mem_affineSpan_of_mem_segment ((Route.support_line _ _).symm ▸ hxp.symm ▸ h))

private theorem PerturbedDrawing.hasRegularContacts_and_im_ne {I : FixedRotationInput}
    (M : PerturbedDrawing I) :
    M.D.HasRegularContacts ∧
      ∀ i : M.D.SegmentIndex, (M.D.segmentStart i).im ≠ (M.D.segmentFinish i).im := by
  let endpts := pieceEndpoints
    (fun e s => (referenceDrawing I).vertex (Dart.vertex (e, s))) (middle := M.q)
  let pool := fixedPointsSet I M.q ∪ Set.range (middleBend M.q)
  have hstart (i) : M.D.segmentStart i = (endpts (M.trace i)).1 := congrArg Prod.fst (M.htrace i)
  have hfinish (i) : M.D.segmentFinish i = (endpts (M.trace i)).2 := congrArg Prod.snd (M.htrace i)
  have hfixEndpts (k : FixedPiece (isFrozen I)) : endpts (.inr k) = refFixedEndpts I M.S.δ k := by
    simp only [endpts, pieceEndpoints, refFixedEndpts, M.hqEnd]
  have fixOpenDisj {a b : FixedPiece (isFrozen I)} (hab : a ≠ b) {z : ℂ}
      (ha : z ∈ openSegment ℝ (endpts (.inr a)).1 (endpts (.inr a)).2)
      (hb : z ∈ openSegment ℝ (endpts (.inr b)).1 (endpts (.inr b)).2) : False :=
    Set.disjoint_left.mp (M.S.fixed_disjoint_open a b hab)
      (openSegment_subset_segment ℝ _ _ (hfixEndpts a ▸ ha)) (hfixEndpts b ▸ hb)
  obtain ⟨middleInj, middlePoints, middleLines, separated⟩ :=
    Route.family_affineSpan_separation M.q (refVerts I) M.hbends M.qEnd_injective
      M.hinj M.hfixed M.hspans
  have fixedPoints (k : FixedPiece (isFrozen I)) :
      (endpts (.inr k)).1 ∈ fixedPointsSet I M.q ∧ (endpts (.inr k)).2 ∈ fixedPointsSet I M.q ∧
        (endpts (.inr k)).1 ≠ (endpts (.inr k)).2 := by
    have hne : (endpts (.inr k)).1 ≠ (endpts (.inr k)).2 := fun h =>
      M.S.fixed_im_ne k (by simpa only [← hfixEndpts k] using congrArg Complex.im h)
    have hv (d : Dart _) : (referenceDrawing I).vertex d.vertex ∈ fixedPointsSet I M.q :=
      .inl (.inl (dart_vertex_mem_refVerts M.hI d))
    rcases k with ⟨e, _ | _⟩ | e
    exacts [⟨hv (e.val, false), .inl (.inr ⟨e, rfl⟩), hne⟩,
      ⟨.inr ⟨e, rfl⟩, hv (e.val, true), hne⟩, ⟨hv (e.val, false), hv (e.val, true), hne⟩]
  have piecePoints : ∀ k : SegmentPiece (isFrozen I) M.q,
      (endpts k).1 ∈ pool ∧ (endpts k).2 ∈ pool ∧ (endpts k).1 ≠ (endpts k).2
    | .inl j => let ⟨ha, hb, _, hne⟩ := middlePoints j; ⟨ha, hb, hne⟩
    | .inr k => let ⟨ha, hb, hne⟩ := fixedPoints k; ⟨.inl ha, .inl hb, hne⟩
  have pieceLines : ∀ k l : SegmentPiece (isFrozen I) M.q, k ≠ l → ∀ {z : ℂ},
      z ∈ openSegment ℝ (endpts k).1 (endpts k).2 → z ∈ openSegment ℝ (endpts l).1 (endpts l).2 →
      affineSpan ℝ ({(endpts k).1, (endpts k).2} : Set ℂ) ≠
        affineSpan ℝ ({(endpts l).1, (endpts l).2} : Set ℂ)
    | .inl _, .inl _, hne, _, _, _ => middleLines.ne fun h => hne (congrArg Sum.inl h)
    | .inl a, .inr b, _, _, _, _ => let ⟨ha, hb, h⟩ := fixedPoints b; separated a _ ha _ hb h
    | .inr a, .inl b, _, _, _, _ => let ⟨ha, hb, h⟩ := fixedPoints a; (separated b _ ha _ hb h).symm
    | .inr _, .inr _, hne, _, hk, hl => (fixOpenDisj (fun h => hne (congrArg Sum.inr h)) hk hl).elim
  have poolAvoid (i : M.D.SegmentIndex) {z : ℂ} (hz : z ∈ pool)
      (hopen : z ∈ openSegment ℝ (M.D.segmentStart i) (M.D.segmentFinish i)) : False := by
    have hin : z ∈ openSegment ℝ (endpts (M.trace i)).1 (endpts (M.trace i)).2 :=
      hstart i ▸ hfinish i ▸ hopen
    rcases he : M.trace i with j | k <;> rw [he] at hin
    · obtain ⟨ha, hb, hm, hne⟩ := middlePoints j
      have offSpan {x} {u v : ℂ} (hu : middleBend M.q x = u) (hv : v ∈ pool) (huv : u ≠ v)
          (ho : z ∈ openSegment ℝ u v) : False := by
        obtain ⟨hzu, hzv⟩ := ne_of_mem_openSegment huv ho
        apply M.hspans x z v hz hv hzv (hu.trans_ne hzu.symm) (hu.trans_ne huv)
        rw [affineSpan_pair_eq_of_left_mem_of_ne
          (mem_affineSpan_of_mem_segment (openSegment_subset_segment ℝ _ _ ho)) hzv, hu]
        exact left_mem_affineSpan_pair ℝ u v
      rcases hm with ⟨x, hxa⟩ | ⟨x, hxb⟩
      · exact offSpan hxa hb hne hin
      · rw [openSegment_symm] at hin; exact offSpan hxb ha hne.symm hin
    · rcases hz with ((⟨v, hv, rfl⟩ | ⟨e, rfl⟩) | ⟨e, rfl⟩) | ⟨x, rfl⟩
      · exact M.D.vertex_notMem_openSegment_of_vertex_contacts v
          (fun e l t ht => M.vertex_contacts e l t ht v hv) i (M.hDvertex.symm ▸ hopen)
      · exact M.S.port_notMem_open (e, false) k ((M.hqEnd e false).symm ▸ hfixEndpts k ▸ hin)
      · exact M.S.port_notMem_open (e, true) k ((M.hqEnd e true).symm ▸ hfixEndpts k ▸ hin)
      · obtain ⟨ha, hb, hne⟩ := fixedPoints k
        exact M.hspans x _ _ (.inl ha) (.inl hb) hne (ne_of_mem_openSegment hne hin).1
          (ne_of_mem_openSegment hne hin).2
          (mem_affineSpan_of_mem_segment (openSegment_subset_segment ℝ _ _ hin))
  refine ⟨⟨?_, M.vertex_contacts, ?_, ?_, ?_, M.shared_ends_are_vertices⟩, ?_⟩
  · intro e
    by_cases he : isFrozen I e
    · exact M.hDfrozen e he ▸ points_injective_line (ref_endpoints_ne M.hI e)
    · exact M.hDfree ⟨e, he⟩ ▸ injective_points_wrapLineEnds _ _ (M.q ⟨e, he⟩) (middleInj ⟨e, he⟩)
        (ref_endpoints_ne M.hI e) (M.hqMiss _ _ (dart_vertex_mem M.hI (e, false)))
        (M.hqMiss _ _ (dart_vertex_mem M.hI (e, true)))
  · exact fun i j => ⟨poolAvoid j (hstart i ▸ (piecePoints (M.trace i)).1),
      poolAvoid j (hfinish i ▸ (piecePoints (M.trace i)).2.1)⟩
  · exact fun i j hij z hi hj => hstart i ▸ hfinish i ▸ hstart j ▸ hfinish j ▸
      pieceLines _ _ (M.trace.injective.ne hij) (hstart i ▸ hfinish i ▸ hi)
        (hstart j ▸ hfinish j ▸ hj)
  · intro f z hz
    let k := f.trans M.trace
    have hin (i : Fin 3) : z ∈ openSegment ℝ (endpts (k i)).1 (endpts (k i)).2 :=
      hstart (f i) ▸ hfinish (f i) ▸ hz i
    have hmove : ∃ i, (endpts (k i)).1 ∈ Set.range (middleBend M.q) ∨
        (endpts (k i)).2 ∈ Set.range (middleBend M.q) := by
      rcases h₀ : k 0 with a | a
      · exact ⟨0, h₀.symm ▸ (middlePoints a).2.2.1⟩
      rcases h₁ : k 1 with b | b
      · exact ⟨1, h₁.symm ▸ (middlePoints b).2.2.1⟩
      · exact (fixOpenDisj (fun h => (by decide : (0 : Fin 3) ≠ 1)
          (k.injective (h₀.trans ((congrArg Sum.inr h).trans h₁.symm))))
          (h₀ ▸ hin 0) (h₁ ▸ hin 1)).elim
    obtain ⟨i, hi⟩ := M.htriple (fun i => (endpts (k i)).1) (fun i => (endpts (k i)).2) z
      (fun i => piecePoints (k i)) hmove
      (fun i j hij => pieceLines _ _ (k.injective.ne hij) (hin i) (hin j))
      (fun i => mem_affineSpan_of_mem_segment (openSegment_subset_segment ℝ _ _ (hin i)))
    exact hi.elim (ne_of_mem_openSegment (piecePoints (k i)).2.2 (hin i)).1
      (ne_of_mem_openSegment (piecePoints (k i)).2.2 (hin i)).2
  · intro i
    rw [hstart i, hfinish i]
    rcases M.trace i with j | k
    · obtain ⟨ha, hb, ⟨x, hx⟩ | ⟨x, hx⟩, hne⟩ := middlePoints j
      · exact congrArg Complex.im hx ▸ M.hheight x _ hb (hx.trans_ne hne)
      · exact (congrArg Complex.im hx ▸ M.hheight x _ ha (hx.trans_ne hne.symm)).symm
    · exact hfixEndpts k ▸ M.S.fixed_im_ne k

/-- Realize the prescribed horizontal ray-parity moves by a drawing with regular contacts.
The frozen routes and declared vertices stay fixed, and all outgoing germs keep
their rays. Every segment, including the short end cuts, is nonhorizontal. A
listed point also avoids each reference route with disjoint graph endpoints. -/
theorem exists_reference_drawing_with_regular_move_contacts {I : FixedRotationInput}
    (hI : Valid I) (moves : Moves (frame I)) (hfrozen : FrozenMoves (frame I) moves) :
    let G := subdivisionGraph I
    let ref := referenceDrawing I
    let E := Fin G.edges.length
    let frozen (e : E) := ((frame I).segments.getD e.val ((0, 0), false)).frozen = true
    ∃ D : PolygonalDrawing G, D.vertex = ref.vertex ∧
      (∀ e, frozen e → D.route e = ref.route e) ∧
      (∀ e side, ∃ k : ℝ, 0 < k ∧ (D.route e).germ side = k • (ref.route e).germ side) ∧
      (∀ e (v : Fin (frame I).vertexCount),
        (D.route e).rayParity 1 (D.vertex v.val) =
          (ref.route e).rayParity 1 (ref.vertex v.val) + readMove (frame I) moves e.val v.val) ∧
      D.HasRegularContacts ∧
      (∀ i : D.SegmentIndex, (D.segmentStart i).im ≠ (D.segmentFinish i).im) ∧
      ∀ e f : E, (∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c)) →
        ∀ k : Fin ((D.route e).segments + 1), (D.route e).point k ∉ (ref.route f).support := by
  classical
  let G := subdivisionGraph I
  let ref := referenceDrawing I
  let E := Fin G.edges.length
  let Free := {e : E // ¬ isFrozen I e}
  obtain ⟨S⟩ := exists_reference_stub_geometry hI
  obtain ⟨raw, hv, hkeep, hscale, _, hparity, hmiddle⟩ :=
    exists_reference_drawing_with_move_rayParity hI moves hfrozen S.hδ (u := 1) one_ne_zero
  simp only [hv] at hparity hmiddle
  choose p hpStart hpFinish hpCount hpRoute hpMiss using fun e : Free => hmiddle e.val e.property
  let observations := G.vertices.toFinset.image ref.vertex
  have hobs : (↑observations : Set ℂ) = refVerts I := by
    simp only [observations, refVerts, G, ref, Finset.coe_image, List.coe_toFinset]
  have hpoint (v : ℕ) (hv : v ∈ G.vertices) : ref.vertex v ∈ observations :=
    Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv)
  have hmiss (e : Free) (z : ℂ) (hz : z ∈ observations) : z ∉ (p e).support := by
    obtain ⟨v, hv, rfl⟩ : z ∈ refVerts I := hobs ▸ hz
    exact hpMiss e ⟨v, List.mem_range.mp hv⟩
  obtain ⟨placed, _, hstable, hinj, hfixed, hspans, htriple, hheight⟩ :=
    Route.exists_replaceBends_avoiding_spans p observations observations hmiss one_pos
  let q (e : Free) := (p e).replaceBends (placed e)
  let endV (e : E) (s : Bool) := ref.vertex (Dart.vertex (e, s))
  let route (e : E) :=
    if he : isFrozen I e then ref.route e else wrapLineEnds (endV e false) (endV e true) (q ⟨e, he⟩)
  have hroute (e : Free) : route e.val = wrapLineEnds (endV e.val false) (endV e.val true) (q e) :=
    dite_eq_right e.property
  have hraw (e : Free) :
      raw.route e.val = wrapLineEnds (endV e.val false) (endV e.val true) (p e) := by
    rw [wrapLineEnds, hpStart e, hpFinish e]; exact hpRoute e
  have hend (e : E) (side : Bool) : (route e).endpoint side = endV e side := by
    by_cases he : isFrozen I e
    · rw [show route e = ref.route e from dite_eq_left he, ref.endpoint_eq]
    · rw [hroute ⟨e, he⟩, wrapLineEnds, Route.endpoint_concat _ _ (finish_line_concat _ _),
        Route.endpoint_concat _ _ rfl]
      cases side <;> rfl
  let D : PolygonalDrawing G := ⟨ref.vertex, route, hend⟩
  obtain ⟨trace, htraceEdge, htrace⟩ := exists_segment_piece_embedding D (isFrozen I) q
    endV hroute (fun e he => dite_eq_left he)
  have hbend : middleBend q = fun d => placed d.1 d.2 :=
    funext fun d => Route.point_replaceBends (p d.1) (placed d.1) d.2
  have hqfixed : fixedPointsSet I q = (↑observations : Set ℂ) ∪
      Set.range (fun e => (p e).start) ∪ Set.range (fun e => (p e).finish) := by
    simp only [fixedPointsSet, q, Route.start_replaceBends, Route.finish_replaceBends, hobs]; rfl
  have hqEnd (e : Free) (s : Bool) : (q e).endpoint s = refPort I S.δ (e.val, s) := by
    have hm : (ref.route e.val).eval 0 (1 / 2 : ℝ) =
        AffineMap.lineMap (endV e.val false) (endV e.val true) (1 / 2 : ℝ) := Route.eval_line ..
    change (q e).endpoint s =
      AffineMap.lineMap (endV e.val s) ((ref.route e.val).eval 0 (1 / 2)) S.δ
    rw [hm]
    cases s
    · exact (Route.start_replaceBends _ _).trans (hpStart e)
    · exact ((Route.finish_replaceBends _ _).trans (hpFinish e)).trans
        (AffineMap.lineMap_apply_one_sub _ _ _)
  let M : PerturbedDrawing I :=
    { hI, S, q, D, hDvertex := rfl, hDfree := hroute, hDfrozen := fun _ he => dite_eq_left he,
      hqEnd,
      hbends := fun e => by have : 2 ≤ (p e).bends + 1 := hpCount e; change 0 < (p e).bends; omega,
      hqMiss := fun e v hv => (hstable e _ (hpoint v hv)).1, trace, htraceEdge, htrace,
      hinj := by rwa [hbend], hfixed := by rwa [hbend, hqfixed],
      hspans := fun d a b ha hb => by
        rw [hbend, hqfixed] at ha hb; rw [hbend]; exact hspans d a b ha hb,
      htriple := by rwa [hbend, hqfixed],
      hheight := fun d z hz => by rw [hbend, hqfixed] at hz; rw [hbend]; exact hheight d z hz }
  obtain ⟨hreg, hsegIm⟩ := M.hasRegularContacts_and_im_ne
  refine ⟨D, rfl, fun _ he => dite_eq_left he, ?_, ?_, hreg, hsegIm, M.point_notMem_ref_support⟩
  · intro e side
    by_cases he : isFrozen I e
    · exact ⟨1, one_pos, by rw [show D.route e = ref.route e from dite_eq_left he, one_smul]⟩
    · obtain ⟨k, hk', heq⟩ := hscale e side
      refine ⟨k, hk', ?_⟩
      change (route e).germ side = _
      simpa only [hroute ⟨e, he⟩, hraw ⟨e, he⟩, germ_wrapLineEnds, q, Route.start_replaceBends,
        Route.finish_replaceBends] using heq
  · intro e v
    change (route e).rayParity 1 (ref.vertex v.val) = _
    by_cases he : isFrozen I e
    · rw [show route e = ref.route e from dite_eq_left he]
      simpa only [hkeep e he] using hparity e v
    · have h := hparity e v
      rw [hraw ⟨e, he⟩, rayParity_wrapLineEnds] at h
      simpa only [hroute ⟨e, he⟩, rayParity_wrapLineEnds, q, Route.start_replaceBends,
        Route.finish_replaceBends,
        (hstable ⟨e, he⟩ _ (hpoint v.val (List.mem_range.mpr v.isLt))).2 1] using h

/-- A regular drawing realizes the independent-edge crossing parity changes given by
the prescribed moves at each other's endpoints. Vertices, frozen routes, and outgoing
rays are inherited from the reference drawing. -/
theorem exists_reference_drawing_with_move_intersectionParity {I : FixedRotationInput}
    (hI : Valid I) (moves : Moves (frame I)) (hfrozen : FrozenMoves (frame I) moves) :
    let G := subdivisionGraph I
    let ref := referenceDrawing I
    let E := Fin G.edges.length
    ∃ D : PolygonalDrawing G, D.vertex = ref.vertex ∧
      (∀ e : E, ((frame I).segments.getD e.val ((0, 0), false)).frozen = true →
        D.route e = ref.route e) ∧
      (∀ e side, ∃ k : ℝ, 0 < k ∧ (D.route e).germ side = k • (ref.route e).germ side) ∧
      D.HasRegularContacts ∧
      ∀ e f : E, (∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c)) →
        (D.route e).intersectionParity (D.route f) =
          (ref.route e).intersectionParity (ref.route f) +
          (readMove (frame I) moves e.val (Dart.vertex (f, false)) +
            readMove (frame I) moves e.val (Dart.vertex (f, true))) +
          (readMove (frame I) moves f.val (Dart.vertex (e, false)) +
            readMove (frame I) moves f.val (Dart.vertex (e, true))) := by
  let G := subdivisionGraph I
  let ref := referenceDrawing I
  let E := Fin G.edges.length
  obtain ⟨D, hvertex, hkeep, hgerm, hray, hregular, hheight, hmixed⟩ :=
    exists_reference_drawing_with_regular_move_contacts hI moves hfrozen
  refine ⟨D, hvertex, hkeep, hgerm, hregular, ?_⟩
  have ends (e : E) (b : Bool) : (D.route e).endpoint b = ref.vertex (Dart.vertex (e, b)) :=
    (D.endpoint_eq e b).trans (congrFun hvertex _)
  have delta (e : E) (v : ℕ) (hv : v ∈ G.vertices) :
      (D.route e).rayParity 1 (ref.vertex v) + (ref.route e).rayParity 1 (ref.vertex v) =
        readMove (frame I) moves e.val v := by
    have h := hray e ⟨v, List.mem_range.mp hv⟩
    change (D.route e).rayParity 1 (D.vertex v) = _ at h
    rw [hvertex] at h
    rw [h, add_right_comm, BooleanRing.add_self, zero_add]
  have ref_avoids (B : PolygonalDrawing G) (hB : B.vertex = ref.vertex)
      (contacts : ∀ f (j : Fin (B.route f).segments) {s : ℝ}, s ∈ Set.Icc 0 1 →
        ∀ {v}, v ∈ G.vertices → (B.route f).eval j s = B.vertex v →
          ∃ b, (B.route f).AtEnd j s b ∧ Dart.vertex (f, b) = v)
      (e f : E) (hind : ∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c))
      (i : Fin ((ref.route e).segments + 1)) : (ref.route e).point i ∉ (B.route f).support := by
    obtain ⟨b, hb⟩ : ∃ b, (ref.route e).point i = ref.vertex (Dart.vertex (e, b)) := by
      change Fin 2 at i
      fin_cases i <;> [exact ⟨false, rfl⟩; exact ⟨true, rfl⟩]
    intro h
    obtain ⟨j, s, hs, hjs⟩ := ((B.route f).mem_support_iff _).mp (hB ▸ hb ▸ h)
    obtain ⟨c, _, hc⟩ := contacts f j hs (dart_vertex_mem hI (e, b)) hjs
    exact hind b c hc.symm
  intro e f hind
  have hind' (b c : Bool) : Dart.vertex (f, b) ≠ Dart.vertex (e, c) := fun h => hind c b h.symm
  have end_eq (i : E) (b : Bool) : (D.route i).endpoint b = (ref.route i).endpoint b :=
    (ends i b).trans (ref.endpoint_eq i b).symm
  have hcompare := Route.intersectionParity_add_eq_rayParity_of_matching_pairs
    (u := 1) one_ne_zero (end_eq e false) (end_eq e true) (end_eq f false) (end_eq f true)
    (fun j => by simpa only [one_mul, PolygonalDrawing.segmentStart,
      PolygonalDrawing.segmentFinish] using hheight ⟨e, j⟩)
    (fun j => by simpa only [one_mul, PolygonalDrawing.segmentStart,
      PolygonalDrawing.segmentFinish] using hheight ⟨f, j⟩)
    (fun j => by simpa only [one_mul] using referenceDrawing_segment_im_ne hI e j)
    (fun j => by simpa only [one_mul] using referenceDrawing_segment_im_ne hI f j)
    (hregular.point_notMem_other_support e f hind) (hregular.point_notMem_other_support f e hind')
    (ref_avoids D hvertex (fun f j _ hs _ hv => hregular.vertex_contacts f j _ hs _ hv) e f hind)
    (hmixed f e hind')
    (ref_avoids ref rfl (referenceDrawing_vertex_contacts hI) e f hind)
    (ref_avoids ref rfl (referenceDrawing_vertex_contacts hI) f e hind')
  rw [show (D.route f).start = _ from ends f false,
    show (D.route f).finish = _ from ends f true,
    show (D.route e).start = _ from ends e false,
    show (D.route e).finish = _ from ends e true,
    delta e _ (dart_vertex_mem hI (f, false)), delta e _ (dart_vertex_mem hI (f, true)),
    delta f _ (dart_vertex_mem hI (e, false)), delta f _ (dart_vertex_mem hI (e, true))] at hcompare
  calc (D.route e).intersectionParity (D.route f)
    _ = ((D.route e).intersectionParity (D.route f) +
          (ref.route e).intersectionParity (ref.route f)) +
        (ref.route e).intersectionParity (ref.route f) := by
      rw [add_assoc, BooleanRing.add_self, add_zero]
    _ = _ := by rw [hcompare]; ac_rfl

private theorem exists_regular_independently_even_reference_drawing {I : FixedRotationInput}
    (hquery : query I = true) :
    let G := subdivisionGraph I
    let ref := referenceDrawing I
    ∃ D : PolygonalDrawing G, D.vertex = ref.vertex ∧
      (∀ e : Fin G.edges.length, ((frame I).segments.getD e.val ((0, 0), false)).frozen = true →
        D.route e = ref.route e) ∧
      (∀ e side, ∃ k : ℝ, 0 < k ∧ (D.route e).germ side = k • (ref.route e).germ side) ∧
      D.HasRegularContacts ∧
      ∀ e f : Fin G.edges.length, (∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c)) →
        (D.route e).intersectionParity (D.route f) = false := by
  obtain ⟨hI, moves, hfrozen, heq⟩ := (query_eq_true_iff_exists_frozen_moves I).mp hquery
  obtain ⟨D, hv, hkeep, hgerm, hregular, hpar⟩ :=
    exists_reference_drawing_with_move_intersectionParity hI moves hfrozen
  have sorted (e f : Fin (subdivisionGraph I).edges.length) (hlt : f < e)
      (hsep : ∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c)) :
      (D.route e).intersectionParity (D.route f) = false := by
    have hind := (independent_iff_dart_vertex_ne e f).mpr hsep
    have hrow := (moveEquations_iff_subdivision_edges hfrozen).mp heq e f hlt hind
    simpa only [referenceDrawing_intersectionParity_eq_crossing hI e f hind, add_assoc, hrow,
      BooleanRing.add_self, Bool.zero_eq_false] using hpar e f hsep
  refine ⟨D, hv, hkeep, hgerm, hregular, fun e f hsep => ?_⟩
  have hef : e ≠ f := fun h => hsep false false (congrArg (fun i => Dart.vertex (i, false)) h)
  rcases lt_or_gt_of_ne hef with hlt | hlt
  · exact (Route.intersectionParity_symm _ _).trans (sorted f e hlt fun b c h => hsep c b h.symm)
  · exact sorted e f hlt hsep

private theorem frozen_at_prescribed_vertex {I : FixedRotationInput} (hI : Valid I)
    (d : Dart (subdivisionGraph I)) (hd : (I.orders.getD d.vertex none).isSome = true) :
    isFrozen I d.1 := by
  have hv : d.vertex < I.graph.vertices.length := by
    by_contra! h
    rw [List.getD_eq_default _ _ (hI.2.2.1 ▸ h)] at hd
    cases hd
  let a := (subdivisionDartEquiv I d.vertex hv).symm ⟨d, rfl⟩
  have ha : subdivisionDart I a.val = d := subdivisionDart_subdivisionDartEquiv_symm I _ hv _
  have hindex : d.1.val < (subdivide I).length := by
    simpa only [subdivisionGraph, List.length_map] using d.1.isLt
  rw [isFrozen, frame, List.getD_eq_getElem _ _ hindex]
  exact (frozen_iff_exists_subdivisionDart I d.1).mpr
    ⟨a.val, congrArg Prod.fst ha.symm, by rwa [a.property]⟩

/-- A successful fixed-rotation query gives a regular drawing with simple routes and a
realized clockwise rotation. Independent edges and distinct edges incident to a vertex
with a prescribed order cross evenly. Reference vertices, frozen routes, and outgoing
directions are preserved. -/
theorem exists_independently_even_reference_drawing {I : FixedRotationInput}
    (hquery : query I = true) :
    let G := subdivisionGraph I
    let ref := referenceDrawing I
    ∃ (D : PolygonalDrawing G) (r : RotationSystem G), D.vertex = ref.vertex ∧
      (∀ e : Fin G.edges.length, ((frame I).segments.getD e.val ((0, 0), false)).frozen = true →
        D.route e = ref.route e) ∧
      (∀ d, D.direction d = ref.direction d) ∧
      D.HasRegularContacts ∧ (∀ e, (D.route e).IsSimple) ∧ D.Realizes r ∧
      D.EvenCrossings (fun v => (I.orders.getD v none).isSome = true) := by
  have hI := ((query_eq_true_iff_exists_frozen_moves I).mp hquery).1
  obtain ⟨D, hD, hfixed, hgerm, hregular, heven⟩ :=
    exists_regular_independently_even_reference_drawing hquery
  obtain ⟨E, hE, hreg, hs, hkeep, hgerm', hparity⟩ := hregular.exists_simple_routes
  have hkept (e : Fin (subdivisionGraph I).edges.length) (he : isFrozen I e) :
      E.route e = (referenceDrawing I).route e :=
    (hkeep e (hfixed e he ▸ referenceDrawing_simple hI e)).trans (hfixed e he)
  let hdir := hreg.directions_injective hs
  refine ⟨E, E.rotationOfDirections hdir, hE.trans hD, hkept, ?_, hreg, hs,
    E.realizes_rotationOfDirections (fun d => (hs d.1).germ_ne_zero d.2) hdir, ?_⟩
  · rintro ⟨e, side⟩
    obtain ⟨a, ha, heq⟩ := hgerm' e side
    obtain ⟨b, hb, hdq⟩ := hgerm e side
    simp only [PolygonalDrawing.direction, PolygonalDrawing.germ, heq, hdq, Complex.real_smul,
      Complex.arg_ofReal_mul ha, Complex.arg_ofReal_mul hb]
  · intro e f hef hpair
    rcases hpair with hsep | ⟨b, c, hv, hm⟩
    · exact (hparity e f hef).trans (heven e f hsep)
    have hfa := frozen_at_prescribed_vertex hI (e, b) hm
    have hfb := frozen_at_prescribed_vertex hI (f, c) (hv ▸ hm)
    rw [hkept _ hfa, hkept _ hfb]
    change (Route.line _ _).intersectionParity (Route.line _ _) = false
    rw [Route.intersectionParity_line_line, decide_eq_false_iff_not]
    rintro ⟨z, hz, hw⟩
    exact Set.disjoint_left.mp (reference_frozen_disjoint_open hI hef hfa hfb)
      (openSegment_subset_segment ℝ _ _ hz) hw

end Cslib.Complexity.Graph.RotationRecognition
