/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicSubdivisionContraction
import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
import Mathlib.Tactic.IntervalCases

/-!
# Locality of the periodic polygonal refinement

The two endpoint cells of a local protoedge form a closed rectangle. The fan connectors
respect its boundary, and their anchors enclose each raster core in that rectangle.

Adapted from `PeriodicGridDrawingRawBendContractionLocality` in the lean-trominoes
companion at revision `96661a4d0aec857da619478f5f6ac0e3b4011f9c`.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d}

private def cellPairLower (D : PeriodicDrawing G) (z : Fin d → ℤ) : Point :=
  (min 0 (D.cellOffset z).1, min 0 (D.cellOffset z).2)

private def cellPairUpper (D : PeriodicDrawing G) (z : Fin d → ℤ) : Point :=
  (max 0 (D.cellOffset z).1 + D.gridSize, max 0 (D.cellOffset z).2 + D.gridSize)

private theorem cellBox_union_eq_rectangle (D : PeriodicDrawing G) {z : Fin d → ℤ}
    (hz : (∑ i, (z i).natAbs) ≤ 1) :
    D.cellBox 0 ∪ D.cellBox z = Set.Icc (realPoint (cellPairLower D z))
      (realPoint (cellPairUpper D z)) := by
  have hM : 0 ≤ (D.gridSize : ℝ) := Nat.cast_nonneg _
  ext p
  simp only [Set.mem_union, Set.mem_Icc, cellBox, Set.mem_ofPred_eq, D.cellOffset_zero,
    cellPairLower, cellPairUpper, Prod.le_def, realPoint, Prod.fst_zero, Prod.snd_zero,
    Int.cast_zero, zero_add, Int.cast_min, Int.cast_max, Int.cast_add, Int.cast_natCast,
    D.cellOffset_eq_cellCoordinates]
  have h := cellCoordinates_local hz
  rcases h with h | (h | h | h | h) <;>
    norm_num only [h, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero, mul_one, mul_neg,
      Int.cast_neg, Int.cast_one, add_zero, zero_add, min_self, max_self] <;>
    grind

private theorem cellPairBounds_scale (D E : PeriodicDrawing G) {k : ℕ}
    (hsize : E.gridSize = k * D.gridSize) (z : Fin d → ℤ) :
    cellPairLower E z = k • cellPairLower D z ∧
      cellPairUpper E z = k • cellPairUpper D z := by
  have hoff := (cellOffset_eq_of_gridSize_eq (D := E) (D' := D.dilate k) hsize z).trans
    (D.cellOffset_dilate k z)
  have hk := Int.natCast_nonneg k
  have lower (x : ℤ) : min 0 ((k : ℤ) * x) = (k : ℤ) * min 0 x := by
    rw [mul_min_of_nonneg _ _ hk, mul_zero]
  have upper (x : ℤ) : max 0 ((k : ℤ) * x) + (k : ℤ) * (D.gridSize : ℤ) =
      (k : ℤ) * (max 0 x + (D.gridSize : ℤ)) := by
    rw [mul_add, mul_max_of_nonneg _ _ hk, mul_zero]
  rw [cellPairLower, cellPairUpper, hoff, hsize]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · exact lower _
  · exact lower _
  · change max 0 ((k : ℤ) * (D.cellOffset z).1) + ↑(k * D.gridSize) = _
    rw [Int.natCast_mul]
    exact upper _
  · change max 0 ((k : ℤ) * (D.cellOffset z).2) + ↑(k * D.gridSize) = _
    rw [Int.natCast_mul]
    exact upper _

private theorem mem_scaled_rectangle_of_fanPoint {a L U : Point} {q : ℝ × ℝ} {k m : ℕ}
    (hk : 10 ≤ k) (ha : realPoint a ∈ Set.Icc (realPoint L) (realPoint U))
    (hq : -10 ≤ q.1 ∧ q.1 ≤ 10 ∧ -10 ≤ q.2 ∧ q.2 ≤ 10)
    (hwall : (a.1 = L.1 → 0 ≤ q.1) ∧ (a.1 = U.1 → q.1 ≤ 0) ∧
      (a.2 = L.2 → 0 ≤ q.2) ∧ (a.2 = U.2 → q.2 ≤ 0)) :
    (m : ℝ) • (q + realPoint (k • a)) ∈
      Set.Icc (realPoint ((m * k) • L)) (realPoint ((m * k) • U)) := by
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have coord (x : ℝ) (l z u : ℤ) (hl : (l : ℝ) ≤ z) (hu : (z : ℝ) ≤ u)
      (hx₀ : -10 ≤ x) (hx₁ : x ≤ 10) (hel : z = l → 0 ≤ x) (heu : z = u → x ≤ 0) :
      (m : ℝ) * ((k : ℝ) * l) ≤ (m : ℝ) * (x + (k : ℝ) * z) ∧
        (m : ℝ) * (x + (k : ℝ) * z) ≤ (m : ℝ) * ((k : ℝ) * u) := by
    have hlow : (k : ℝ) * l ≤ x + (k : ℝ) * z := by
      by_cases he : z = l
      · rw [he]
        exact le_add_of_nonneg_left (hel he)
      · have hgap : (l : ℝ) + 1 ≤ z := by
          have hl' : l ≤ z := by exact_mod_cast hl
          exact_mod_cast (show l + 1 ≤ z by omega)
        have h := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        linarith only [h, hx₀, hk']
    have hhigh : x + (k : ℝ) * z ≤ (k : ℝ) * u := by
      by_cases he : z = u
      · rw [he]
        exact add_le_of_nonpos_left (heu he)
      · have hgap : (z : ℝ) + 1 ≤ u := by
          have hu' : z ≤ u := by exact_mod_cast hu
          exact_mod_cast (show z + 1 ≤ u by omega)
        have h := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        linarith only [h, hx₁, hk']
    exact ⟨mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg m)⟩
  obtain ⟨hx₀, hx₁⟩ := coord q.1 L.1 a.1 U.1 ha.1.1 ha.2.1 hq.1 hq.2.1 hwall.1 hwall.2.1
  obtain ⟨hy₀, hy₁⟩ := coord q.2 L.2 a.2 U.2 ha.1.2 ha.2.2 hq.2.2.1 hq.2.2.2
    hwall.2.2.1 hwall.2.2.2
  simp only [mul_smul, realPoint_nsmul]
  exact ⟨⟨hx₀, hy₀⟩, ⟨hx₁, hy₁⟩⟩

section

variable [DecidableEq V]

private theorem bendSubdivisionRefinementRoute_box_of_fans (D : PeriodicDrawing G)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (e : D.bendSubdivisionGraph.EdgeCopy) (L U : Point)
    (hfan : ∀ (target : Bool) p,
      p ∈ support (D.bendSubdivisionLiftedFan hG hd k m ⟨e, target⟩) →
        p ∈ Set.Icc (realPoint L) (realPoint U)) :
    support (D.bendSubdivisionRefinementRoute hG hd k m e) ⊆
      Set.Icc (realPoint L) (realPoint U) := by
  intro p hp
  rw [support_bendSubdivisionRefinementRoute] at hp
  rcases hp with (hp | hp) | hp
  · exact hfan false p hp
  · have anchor (target : Bool) :
        realPoint (m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, target⟩) ∈
          Set.Icc (realPoint L) (realPoint U) :=
      hfan target _ (Or.inl ⟨_, List.mem_of_getLast?
        (D.bendSubdivisionLiftedFan_endpoints hG hd k m ⟨e, target⟩).2, rfl⟩)
    obtain ⟨hx, hy⟩ := rasterSegmentWithHorizontalEnds_box hp
    have ha := anchor false
    have hb := anchor true
    rw [Set.mem_uIcc] at hx hy
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact hx.elim (ha.1.1.trans ·.1) (hb.1.1.trans ·.1)
    · exact hy.elim (ha.1.2.trans ·.1) (hb.1.2.trans ·.1)
    · exact hx.elim (·.2.trans hb.2.1) (·.2.trans ha.2.1)
    · exact hy.elim (·.2.trans hb.2.2) (·.2.trans ha.2.2)
  · exact hfan true p hp

omit [DecidableEq V] in
private theorem bendSubdivisionIncidence_point_mem_parent (D : PeriodicDrawing G)
    (hD : D.HasEndpoints) (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    realPoint (D.bendSubdivisionDrawing.liftPoint i.vertexCopy) ∈
      support (D.liftRoute (D.bendSegmentCopy i.edge).parent) := by
  apply bendSegmentCopy_point_mem_parent_of_endpoint hD
  rw [subdivisionEdge_bendSegmentCopy]
  obtain ⟨e, t⟩ := i
  cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem Bend.fanRoute_inward {D : PeriodicDrawing G} (b : Bend D) (hD : D.IsDrawing)
    (z : Fin d → ℤ) {L U : Point}
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy)
    (hi : i.vertexCopy = ⟨Sum.inr b, z⟩)
    (hbox : support (D.liftRoute (D.bendSegmentCopy i.edge).parent) ⊆
      Set.Icc (realPoint L) (realPoint U))
    {second : Bool} {q : ℝ × ℝ} (hq : q ∈ support (b.fanRoute second)) :
    let a := D.bendSubdivisionDrawing.liftPoint ⟨Sum.inr b, z⟩
    (a.1 = L.1 → 0 ≤ q.1) ∧ (a.1 = U.1 → q.1 ≤ 0) ∧
      (a.2 = L.2 → 0 ≤ q.2) ∧ (a.2 = U.2 → q.2 ≤ 0) := by
  let N := D.bendSubdivisionDrawing
  let a := N.liftPoint ⟨Sum.inr b, z⟩
  have hsign (second : Bool) :
      ∃ c : Point, realPoint c ∈ Set.Icc (realPoint L) (realPoint U) ∧
        (BendFan.RayClass.ofRay (b.clockwiseRay second)).horizontalSign = (c.1 - a.1).sign ∧
        (BendFan.RayClass.ofRay (b.clockwiseRay second)).verticalSign = (c.2 - a.2).sign := by
    obtain ⟨l, hl, hray⟩ := b.exists_lifted_clockwiseRay z second
    let j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨l.edge, !l.atTarget⟩
    let c := N.liftPoint j.vertexCopy
    have hc := D.bendSubdivisionIncidence_point_mem_parent hD.endpoints j
    change realPoint c ∈ support (D.liftRoute (D.bendSegmentCopy l.edge).parent) at hc
    rw [b.lifted_parent_eq hl hi] at hc
    refine ⟨c, hbox hc, ?_⟩
    rw [← hray]
    have h := BendFan.RayClass.signs_ofDisplacement (bendSubdivisionIncidence_displacement_ne_zero
      hD l)
    change (BendFan.RayClass.ofRay (D.bendSubdivisionRay l)).horizontalSign =
        (c.1 - (N.liftPoint l.vertexCopy).1).sign ∧
      (BendFan.RayClass.ofRay (D.bendSubdivisionRay l)).verticalSign =
        (c.2 - (N.liftPoint l.vertexCopy).2).sign at h
    simpa only [hl] using h
  have both (P : BendFan.RayClass → Prop)
      (h : ∀ t : Bool, P (.ofRay (b.clockwiseRay t))) :
      P b.fanProfile.first ∧ P b.fanProfile.second :=
    (BendFan.Profile.ofRays_forall _ _ P).2 ⟨h false, h true⟩
  have signNonneg {x : ℤ} (hx : 0 ≤ x) : 0 ≤ x.sign :=
    (eq_or_lt_of_le hx).elim (fun h => by simp [← h]) (fun h => by
      rw [Int.sign_eq_one_of_pos h]
      decide)
  have signNonpos {x : ℤ} (hx : x ≤ 0) : x.sign ≤ 0 :=
    (eq_or_lt_of_le hx).elim (fun h => by simp [h]) (fun h => by
      rw [Int.sign_eq_neg_one_of_neg h]
      decide)
  change q ∈ support (b.fanProfile.route _) at hq
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ :=
    BendFan.Profile.route_preserves_halfPlanes (b.fanProfile_valid hD) hq
  refine ⟨fun h => hx₀ (both (fun r => 0 ≤ r.horizontalSign) ?_),
    fun h => hx₁ (both (fun r => r.horizontalSign ≤ 0) ?_),
    fun h => hy₀ (both (fun r => 0 ≤ r.verticalSign) ?_),
    fun h => hy₁ (both (fun r => r.verticalSign ≤ 0) ?_)⟩
  · intro t
    obtain ⟨c, hc, hx, _⟩ := hsign t
    change a.1 = L.1 at h
    rw [hx, h]
    exact signNonneg (sub_nonneg.mpr (Int.cast_le.mp (show (L.1 : ℝ) ≤ c.1 from hc.1.1)))
  · intro t
    obtain ⟨c, hc, hx, _⟩ := hsign t
    change a.1 = U.1 at h
    rw [hx, h]
    exact signNonpos (sub_nonpos.mpr (Int.cast_le.mp (show (c.1 : ℝ) ≤ U.1 from hc.2.1)))
  · intro t
    obtain ⟨c, hc, _, hy⟩ := hsign t
    change a.2 = L.2 at h
    rw [hy, h]
    exact signNonneg (sub_nonneg.mpr (Int.cast_le.mp (show (L.2 : ℝ) ≤ c.2 from hc.1.2)))
  · intro t
    obtain ⟨c, hc, _, hy⟩ := hsign t
    change a.2 = U.2 at h
    rw [hy, h]
    exact signNonpos (sub_nonpos.mpr (Int.cast_le.mp (show (c.2 : ℝ) ≤ U.2 from hc.2.2)))

omit [DecidableEq V] in
private theorem liftPoint_interior_cellPair {D : PeriodicDrawing G} (hD : D.IsDrawing)
    (v : PeriodicGraph.VertexCopy V d) (hv : v.vertex ∈ G.vertices) (z : Fin d → ℤ)
    (hz : v.cell = 0 ∨ v.cell = z) :
    (cellPairLower D z).1 < (D.liftPoint v).1 ∧
      (D.liftPoint v).1 < (cellPairUpper D z).1 ∧
      (cellPairLower D z).2 < (D.liftPoint v).2 ∧
      (D.liftPoint v).2 < (cellPairUpper D z).2 := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := hD.interior v.vertex hv
  simp only [liftPoint, Prod.fst_add, Prod.snd_add, cellPairLower, cellPairUpper]
  rcases hz with h | h <;> rw [h]
  · simp only [D.cellOffset_zero, Prod.fst_zero, Prod.snd_zero, add_zero]
    omega
  · omega

private theorem bendSubdivisionLiftedFan_mem_cellPair {D : PeriodicDrawing G} (hD : D.IsDrawing)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) {k m : ℕ}
    (hk : 10 ≤ k) (e : G.EdgeCopy) (he : e.cell = 0)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy)
    (hparent : (D.bendSegmentCopy i.edge).parent = e)
    (hbox : support (D.liftRoute e) ⊆ Set.Icc (realPoint (cellPairLower D G.edges[e.index].offset))
      (realPoint (cellPairUpper D G.edges[e.index].offset)))
    {p : ℝ × ℝ} (hp : p ∈ support (D.bendSubdivisionLiftedFan hG hd k m i)) :
    p ∈ Set.Icc (realPoint ((m * k) • cellPairLower D G.edges[e.index].offset))
      (realPoint ((m * k) • cellPairUpper D G.edges[e.index].offset)) := by
  let H := D.bendSubdivisionGraph
  let N := D.bendSubdivisionDrawing
  obtain ⟨⟨v, z⟩, hi⟩ : ∃ w : PeriodicGraph.VertexCopy (V ⊕ Bend D) d, i.vertexCopy = w :=
    ⟨i.vertexCopy, rfl⟩
  let w : PeriodicGraph.VertexCopy (V ⊕ Bend D) d := ⟨v, z⟩
  have hv : v ∈ H.vertices := by
    have h := i.vertex_mem (D.bendSubdivisionGraph_wellFormed hG)
    change i.vertexCopy.vertex ∈ H.vertices at h
    rw [hi] at h
    exact h
  have hfan (u : PeriodicGraph.VertexCopy (V ⊕ Bend D) d) (hu : i.vertexCopy = u)
      (hdeg : H.degree u.vertex ≤ 4) :
      D.bendSubdivisionLiftedFan hG hd k m i =
        dilateRoute m (translate (k • N.liftPoint u)
          (D.bendSubdivisionFanRoute hdeg ((H.incidenceEquiv u).symm ⟨i, hu⟩))) := by
    subst u
    rfl
  rw [hfan w hi (hd v hv), support_dilateRoute, support_translate] at hp
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hp
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := bendSubdivisionFanRoute_bounds hq
  have ha := D.bendSubdivisionIncidence_point_mem_parent hD.endpoints i
  rw [hparent, hi] at ha
  refine mem_scaled_rectangle_of_fanPoint hk (hbox ha)
    ⟨by linarith only [hx₀], by linarith only [hx₁], hy₀, hy₁⟩ ?_
  cases v with
  | inl v =>
    let u : PeriodicGraph.VertexCopy V d := ⟨v, z⟩
    have hu : v ∈ G.vertices := (D.original_mem_bendSubdivisionGraph v).1 hv
    rw [D.liftPoint_bendSubdivision_original u] at ha
    have hc : u.cell = 0 ∨ u.cell = G.edges[e.index].offset := by
      rcases hD.avoidsVertices e u hu ha with hs | ht
      · exact Or.inl ((congrArg PeriodicGraph.VertexCopy.cell hs).trans he)
      · exact Or.inr (by simp only [ht, PeriodicGraph.EdgeCopy.target, he, zero_add])
    obtain ⟨hl, hr, hb, ht⟩ := liftPoint_interior_cellPair hD u hu _ hc
    have hpt : N.liftPoint w = D.liftPoint u := D.liftPoint_bendSubdivision_original u
    rw [hpt]
    exact ⟨fun h => False.elim (hl.ne h.symm), fun h => False.elim (hr.ne h),
      fun h => False.elim (hb.ne h.symm), fun h => False.elim (ht.ne h)⟩
  | inr b =>
    exact b.fanRoute_inward hD z i hi (by rw [hparent]; exact hbox) hq

/-- Contracting the refined subdivision preserves locality in the scaled endpoint cells. -/
theorem bendContractionDrawing_isLocal {D : PeriodicDrawing G} (hD : D.IsDrawing)
    (hG : G.IsWellFormed) (hL : D.IsLocal) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k : ℕ} (hk : 10 ≤ k) (m : ℕ) : (D.bendContractionDrawing hG hd k m).IsLocal := by
  let E := D.bendContractionDrawing hG hd k m
  refine ⟨hL.1, ?_⟩
  intro i p hp
  let e : G.EdgeCopy := ⟨i, 0⟩
  let z := G.edges[i].offset
  have hz : (∑ a, (z a).natAbs) ≤ 1 := hL.1 _ (List.getElem_mem i.isLt)
  have hbox : support (D.liftRoute e) ⊆
      Set.Icc (realPoint (cellPairLower D z)) (realPoint (cellPairUpper D z)) := by
    rw [← cellBox_union_eq_rectangle D hz]
    simpa only [e, PeriodicGraph.EdgeCopy.source, PeriodicGraph.EdgeCopy.target, zero_add]
      using ((D.isLocal_iff_lift.mp hL).2 e)
  obtain ⟨j, hj⟩ := (mem_support_bendContractionRoute hG hd k m e).1 hp
  let s : BendSegmentCopy D := ⟨⟨i, j⟩, 0⟩
  rw [bendSubdivisionPiece, liftRoute_bendSubdivisionRefinement] at hj
  have h := bendSubdivisionRefinementRoute_box_of_fans D hG hd k m s.subdivisionEdge
    ((m * k) • cellPairLower D z) ((m * k) • cellPairUpper D z)
    (fun target q hq => bendSubdivisionLiftedFan_mem_cellPair hD hG hd hk e rfl
      ⟨s.subdivisionEdge, target⟩ (by rw [bendSegmentCopy_subdivisionEdge]; rfl) hbox hq) hj
  obtain ⟨hl, hu⟩ := cellPairBounds_scale D E (k := m * k) rfl z
  change p ∈ E.cellBox 0 ∪ E.cellBox z
  rw [cellBox_union_eq_rectangle E hz, hl, hu]
  exact h

end

/-- The cubic analogue of Lemma 2.2 in [Tromino2025] (arXiv v1), adapted from
`polygonal_cubic_refinement` in the lean-trominoes companion
(`PeriodicGridDrawingCubicRefinementTheorem.lean` at the revision above).
Integer coordinates represent the rational grid with denominator `D.gridSize`. The period and
all vertex coordinates grow by the same factor, preserving rational placements. The predicate
`IsPlanar` governs the real polygonal supports, and `IsLocal` includes locality of the edge
offsets. Both drawings use the same well-formed finite graph presentation and lattice offsets. -/
theorem polygonal_cubic_refinement [DecidableEq V] {D : PeriodicDrawing G}
    (hG : G.IsWellFormed) (hD : D.IsPlanar) (hL : D.IsLocal) (hdegree : G.DegreeAtMost 4) :
    let k := 160 * D.gridSize + 1600
    let m := 16 * D.gridSize + 32
    ∃ E : PeriodicDrawing G, E.IsPlanar ∧ E.IsLocal ∧ E.IsOrthogonal ∧
      E.gridSize ≤ 84480 * D.gridSize ^ 3 ∧ E.gridSize = (m * k) * D.gridSize ∧
      ∀ v, E.vertexPosition v = (m * k) • D.vertexPosition v := by
  dsimp only
  let M := D.gridSize
  let k := 160 * M + 1600
  let m := 16 * M + 32
  let hd := D.bendSubdivision_degreeAtMost (by decide : 2 ≤ 4) hdegree
  have hM : 0 < M := hD.1.gridSize_pos
  have hk : 160 * (D.gridSize : ℤ) + 800 < (k : ℤ) := by
    change 160 * (M : ℤ) + 800 < ((160 * M + 1600 : ℕ) : ℤ)
    omega
  have hm : 12 * D.gridSize + 6 < m := by
    change 12 * M + 6 < 16 * M + 32
    omega
  have hk₀ : 10 ≤ k := by dsimp only [k]; omega
  have hm₀ : m ≠ 0 := by omega
  have hmk : m * k * M ≤ 84480 * M ^ 3 := calc
    m * k * M ≤ (48 * M) * (1760 * M) * M := by
      have h₁ : m ≤ 48 * M := by dsimp only [m]; omega
      have h₂ : k ≤ 1760 * M := by dsimp only [k]; omega
      exact Nat.mul_le_mul_right M (Nat.mul_le_mul h₁ h₂)
    _ = 84480 * M ^ 3 := by ring
  exact ⟨D.bendContractionDrawing hG hd k m, bendContractionDrawing_isPlanar hD hG hL hd hk hm,
    bendContractionDrawing_isLocal hD.1 hG hL hd hk₀ m,
    bendContractionDrawing_isOrthogonal hG hd k hm₀, hmk, rfl, fun _ => rfl⟩

/-! A loop with two inserted bends on the seam `x = 0`. Adjacent copies are three units apart. -/

private def seamLoopGraph : PeriodicGraph Unit 1 := ⟨[()], [⟨(), (), 0⟩]⟩

private def seamLoopDrawing : PeriodicDrawing seamLoopGraph :=
  ⟨3, fun _ => (1, 1), fun _ => [(1, 1), (0, 1), (0, 2), (1, 2), (1, 1)]⟩

private theorem seamLoopDrawing_simple (i : Fin seamLoopGraph.edges.length) :
    ∃ h : 2 ≤ (seamLoopDrawing.protoRoute i).length,
      (toPolygonalRoute (seamLoopDrawing.protoRoute i) h).IsSimple := by
  let v : ℕ → Point
    | 1 => (0, 1)
    | 2 => (0, 2)
    | 3 => (1, 2)
    | _ => (1, 1)
  let pieces : List Route := [[v 0, v 1], [v 1, v 2], [v 2, v 3], [v 3, v 4]]
  have hpair {a b : Point} (h : a ≠ b) : IsSimple [a, b] := by
    refine ⟨by simp [h], fun e he f hf hef => ?_⟩
    exact (hef ((List.mem_singleton.mp he).trans (List.mem_singleton.mp hf).symm)).elim
  change ∃ h : 2 ≤ (joinRouteChain pieces).length,
    (toPolygonalRoute (joinRouteChain pieces) h).IsSimple
  refine isSimple_toPolygonalRoute_joinRouteChain (by decide) ?_ ?_ v ?_ ?_ ?_ ?_
  · intro r hr
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  · intro r hr
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hpair (by decide)
  · intro j hj
    change j < 4 at hj
    interval_cases j <;> rfl
  · intro j hj
    change j < 4 at hj
    interval_cases j <;> rfl
  · intro j k hjk hk he
    change k ≤ 4 at hk
    have hj : j < 4 := by omega
    interval_cases j <;> interval_cases k <;> first
    | omega
    | decide
    | norm_num [v] at he
  · intro j k hj hk hjk p hp hq
    let ends := [v j, v (j + 1)].filter (fun q => decide (q = v k ∨ q = v (k + 1)))
    have hc : routeContactCheck ends pieces[j] pieces[k] = true := by
      dsimp only [ends]
      change j < 4 at hj
      change k < 4 at hk
      interval_cases j <;> interval_cases k <;> first | omega | exact of_decide_eq_true rfl
    obtain ⟨q, hqend, rfl⟩ := routeContactCheck_sound hc hp hq
    simp only [ends, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hqend
    exact ⟨hqend.1.imp (congrArg realPoint) (congrArg realPoint),
      hqend.2.imp (congrArg realPoint) (congrArg realPoint)⟩

private theorem seamLoop_support {i : Fin seamLoopGraph.edges.length} {p : ℝ × ℝ}
    (hp : p ∈ support (seamLoopDrawing.protoRoute i)) :
    p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2 := by
  refine support_subset_rectangle (fun q hq => ?_) hp
  simp only [seamLoopDrawing, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num [realPoint]

private theorem seamLoop_lift_bounds {e : seamLoopGraph.EdgeCopy} {p : ℝ × ℝ}
    (hp : p ∈ support (seamLoopDrawing.liftRoute e)) :
    3 * (e.cell 0 : ℝ) ≤ p.1 ∧ p.1 ≤ 3 * (e.cell 0 : ℝ) + 1 := by
  rw [liftRoute, support_translate] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hx := (seamLoop_support hq).1
  simp only [Set.mem_Icc] at hx
  have hoff : (realPoint (seamLoopDrawing.cellOffset e.cell)).1 = 3 * (e.cell 0 : ℝ) := by
    norm_num [cellOffset_one, seamLoopDrawing, realPoint]
  rw [Prod.fst_add, hoff]
  constructor <;> linarith [hx.1, hx.2]

private theorem seamLoopDrawing_planar : seamLoopDrawing.IsPlanar := by
  refine ⟨⟨Or.inl rfl, by decide, fun a _ b _ _ => Subsingleton.elim a b,
    fun _ _ => by decide +revert, ?_, seamLoopDrawing_simple, ?_⟩, ?_⟩
  · intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst i
    simp [seamLoopDrawing, seamLoopGraph, cellOffset_zero]
  · rintro e ⟨⟨⟩, z⟩ _ hp
    have hx := seamLoop_lift_bounds hp
    have hz : (realPoint (seamLoopDrawing.liftPoint ⟨(), z⟩)).1 = 1 + 3 * (z 0 : ℝ) := by
      norm_num [liftPoint, cellOffset_one, seamLoopDrawing, realPoint, Prod.mk_add_mk]
    rw [hz] at hx
    have hlo : (3 * e.cell 0 : ℤ) ≤ 1 + 3 * z 0 := by exact_mod_cast hx.1
    have hhi : (1 + 3 * z 0 : ℤ) ≤ 3 * e.cell 0 + 1 := by exact_mod_cast hx.2
    have h : z 0 = e.cell 0 := by omega
    left
    exact congrArg₂ PeriodicGraph.VertexCopy.mk (Subsingleton.elim _ _)
      (funext fun j => by simpa only [Fin.eq_zero j] using h)
  · rintro ⟨i, z⟩ ⟨j, w⟩ hne p hp hq
    have hz := seamLoop_lift_bounds hp
    have hw := seamLoop_lift_bounds hq
    have hlo : (3 * z 0 : ℤ) ≤ 3 * w 0 + 1 := by exact_mod_cast hz.1.trans hw.2
    have hhi : (3 * w 0 : ℤ) ≤ 3 * z 0 + 1 := by exact_mod_cast hw.1.trans hz.2
    have h : z 0 = w 0 := by omega
    exact (hne (congrArg₂ PeriodicGraph.EdgeCopy.mk
      (Fin.ext ((Nat.lt_one_iff.mp i.isLt).trans (Nat.lt_one_iff.mp j.isLt).symm))
      (funext fun a => by simpa only [Fin.eq_zero a] using h))).elim

private theorem seamLoopDrawing_local : seamLoopDrawing.IsLocal := by
  refine ⟨?_, fun i p hp => Or.inl ?_⟩
  · intro e he
    have he' : e = ⟨(), (), 0⟩ := List.mem_singleton.mp he
    subst e
    simp
  · obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := seamLoop_support hp
    rw [cellBox, cellOffset_zero]
    have hb : (0 : ℝ) ≤ p.1 ∧ p.1 ≤ 3 ∧ (0 : ℝ) ≤ p.2 ∧ p.2 ≤ 3 :=
      ⟨hx, hx'.trans (by norm_num), (by norm_num : (0 : ℝ) ≤ 1).trans hy,
        hy'.trans (by norm_num)⟩
    simpa [realPoint, Prod.zero_eq_mk, seamLoopDrawing] using hb

private example : ∃ E : PeriodicDrawing seamLoopGraph, E.IsPlanar ∧ E.IsLocal ∧
    E.IsOrthogonal ∧ E.gridSize ≤ 84480 * 3 ^ 3 := by
  have hg : seamLoopGraph.IsWellFormed := by simp [seamLoopGraph, PeriodicGraph.IsWellFormed]
  have hd : seamLoopGraph.DegreeAtMost 4 := by
    intro v _
    cases v
    rw [← PeriodicGraph.protoEndsList_length]
    decide
  obtain ⟨E, hP, hL, hO, hB, _, _⟩ :=
    polygonal_cubic_refinement hg seamLoopDrawing_planar seamLoopDrawing_local hd
  exact ⟨E, hP, hL, hO, hB⟩

end Cslib.Orthogonal.PeriodicDrawing
