/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Encoding
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Polygonal
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalPath
import CslibFrontier.Computability.Geometry.Orthogonal.Subdivision
import CslibFrontier.Computability.PolyTime.Graph.OrthogonalRotation
import CslibFrontier.Foundations.Geometry.Orthogonal.Layout
import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
import CslibFrontier.Foundations.Geometry.Orthogonal

/-!
# Tests for orthogonal routes, contacts, macrocells, subdivision, paths, and drawings

Covers route contact and bounding-box separation certificates, 240-by-240 macrocell translation and
cell-port separation, signed unit subdivision and polytime bounded subdivision, crossing-site
occupancy, rotation-system certificates, and polygonal embedding normalization.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OrthogonalDrawing

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Orthogonal

/-! ### Route contacts and separation -/

section Contacts

private def horizontal : Route := [(0, 0), (4, 0)]
private def vertical : Route := [(2, -2), (2, 2)]

example :
    routeContactCheck [] horizontal vertical = false ∧
      routeContactCheck [(2, 0)] horizontal vertical = true ∧
      routeBoxDisjoint horizontal [(5, -2), (5, 2)] = true ∧
      routeBoxDisjoint horizontal [(0, 2), (4, 2)] = true ∧
      Disjoint (support horizontal) (support [(5, -2), (5, 2)]) ∧
      routeContactCheck [] horizontal [(5, -2), (5, 2)] = true ∧
      routeBoxDisjoint [(0, 0), (2, 0), (2, 2)] [(0, 2), (0, 4)] = false ∧
      routeContactCheck [] [(0, 0), (2, 0), (2, 2)] [(0, 2), (0, 4)] = true ∧
      routeBoxDisjoint horizontal [(4, 0), (4, 3)] = false ∧
      routeContactCheck [] horizontal [(4, 0), (4, 3)] = false ∧
      routeBoxDisjoint horizontal [(2, 0), (6, 0)] = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    disjoint_support_of_routeBoxDisjoint (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

example {p : ℝ × ℝ} (hh : p ∈ support horizontal) (hv : p ∈ support vertical) :
    p = ((2 : ℝ), (0 : ℝ)) := by
  obtain ⟨q, hq, hp⟩ := routeContactCheck_sound
    (show routeContactCheck [(2, 0)] horizontal vertical = true by decide) hh hv
  obtain rfl := List.mem_singleton.mp hq
  simpa only [realPoint, Int.cast_ofNat, Int.cast_zero] using hp

example :
    routeContactCheck [(0, 0), (2, 0), (4, 0), (6, 0)] horizontal [(2, 0), (6, 0)] = false ∧
      routeContactCheck [(4, 0)] horizontal [(4, 0), (4, 3)] = true ∧
      routeContactCheck [] horizontal [(2, 0)] = false ∧
      realPoint (2, 1) ∉ support horizontal ∧
      Disjoint (support ([] : Route)) (support horizontal) ∧
      routeContactCheck [(1, 1)] [(1, 1)] [(1, 1)] = true ∧
      routeContactCheck [] [(1, 1)] [(1, 1)] = false ∧
      segmentContactCheck [] (0, 0) (1, 1) (0, 1) (1, 0) = false ∧
      AxisAligned (0, 0) (-1, 0) :=
  ⟨by decide, by decide, by decide,
    not_mem_support_of_routeContactCheck (by decide),
    disjoint_support_of_routeContactCheck (by decide),
    by decide, by decide, by decide,
    axisAligned_of_length_eq_one (by decide)⟩

example : IsOrthogonal [(4, 0)] ∧ IsSimple [(4, 0)] :=
  ⟨(show IsOrthogonal horizontal by decide).of_cons,
    (show IsSimple horizontal by simp [IsSimple, horizontal, List.consecutivePairs]).of_cons⟩

end Contacts

/-! ### Macrocell tiling and translation -/

section Macrocell

example :
    translate (-240, 480) [(0, 0), (120, 0), (120, 120)] =
      [(-240, 480), (-120, 480), (-120, 600)] ∧
    cellPort 120 (0, 0) 1 = cellPort 120 (1, 0) 0 ∧
    cellPort 120 (-1, -2) 3 = cellPort 120 (-1, -1) 2 ∧
    cellPort 120 (0, 0) 1 ≠ cellPort 120 (2, 0) 0 ∧
    cellPort 0 (0, 0) 0 = cellPort 0 (20, -30) 3 := by
  decide

example : wireLength (translate (-240, 480) [(0, 0), (120, 0), (120, 120)]) = 240 := by
  rw [wireLength_translate]; decide

example : IsOrthogonal (translate (-240, 480) [(0, 0), (120, 0), (120, 120)]) ∧
    IsSimple (translate (-240, 480) [(0, 0), (120, 0)]) := by
  rw [isOrthogonal_translate_iff, isSimple_translate_iff]
  exact ⟨by simp [IsOrthogonal, List.consecutivePairs, AxisAligned],
    by simp [IsSimple, List.consecutivePairs]⟩

example : ((-239.5 : ℝ), (480 : ℝ)) ∈
    support (translate (-240, 480) [(0, 0), (120, 0)]) := by
  have h : ((0.5 : ℝ), (0 : ℝ)) ∈ support [(0, 0), (120, 0)] := by
    rw [support_cons_cons]
    apply Or.inl
    norm_num [Cslib.Orthogonal.segment, realPoint, mem_horizontal, Set.mem_uIcc]
  convert (mem_support_translate_iff (-240, 480) _ _).2 h using 1
  norm_num [realPoint]

example : realPoint (cellPort 120 (0, 0) 1) ∈ closedCell 120 (0, 0) ∩ closedCell 120 (1, 0) ∧
    ((0.5 : ℝ), (239.5 : ℝ)) ∈ openCell 120 (0, 0) ∧
    ((240 : ℝ), (120 : ℝ)) ∉ openCell 120 (0, 0) := by
  norm_num [cellPort, cellOrigin, realPoint, closedCell, openCell]

example : Disjoint (openCell 120 (0, 0)) (closedCell 120 (1, 0)) ∧
    Disjoint (openCell 120 (-1, -2)) (openCell 120 (-1, -1)) :=
  ⟨disjoint_openCell_closedCell (by decide) (by decide),
    disjoint_openCell (by decide) (by decide)⟩

end Macrocell

/-! ### Signed unit subdivision -/

section Subdivision

private def signedRoute : Route := [(-2, 1), (1, 1), (1, -1)]

private theorem signedRoute_orthogonal : IsOrthogonal signedRoute := by
  norm_num [signedRoute, IsOrthogonal, AxisAligned, List.consecutivePairs, Prod.mk.injEq]

private def selfCrossing : Route := [(0, 1), (2, 1), (2, 0), (1, 0), (1, 2)]

example :
    subdivide [] = [] ∧
    subdivide [(3, -4)] = [(3, -4)] ∧
    subdivide signedRoute = [(-2, 1), (-1, 1), (0, 1), (1, 1), (1, 0), (1, -1)] ∧
    segmentWalk (1, -1) (1, 2) = [(1, -1), (1, 0), (1, 1), (1, 2)] ∧
    segmentWalk (2, 0) (-1, 0) = [(2, 0), (1, 0), (0, 0), (-1, 0)] ∧
    (subdivide signedRoute).length = 6 ∧
    wireLength (subdivide signedRoute) = 5 ∧
    (subdivide signedRoute).head? = some (-2, 1) ∧
    (subdivide signedRoute).getLast? = some (1, -1) ∧
    subdivideWithin 2 signedRoute ≠ subdivide signedRoute ∧
    subdivideWithin 0 signedRoute = [(1, -1)] ∧
    selfCrossing.Nodup ∧
    ¬ (subdivide selfCrossing).Nodup := by
  decide

example :
    support (subdivide signedRoute) = support signedRoute ∧
    (∀ e ∈ (subdivide signedRoute).consecutivePairs, length e.1 e.2 = 1) ∧
    IsOrthogonal (subdivide signedRoute) ∧
    subdivideWithin 5 signedRoute = subdivide signedRoute ∧
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × Route => subdivideWithin p.1 p.2)
      (Cslib.Encoding.encProd Turing.MultiTapeTM.encUnary encRoute) encRoute ∧
    (subdivide (Layout.route 2 0 0 1 1 2)).Nodup :=
  ⟨support_subdivide signedRoute_orthogonal,
    fun _ he => subdivide_unit signedRoute_orthogonal he,
    subdivide_orthogonal signedRoute_orthogonal,
    subdivideWithin_eq_of_wireLength_le signedRoute_orthogonal (by decide),
    computableInPolyTime_subdivideWithin,
    subdivide_nodup (Layout.route_orthogonal (by decide) (by decide) (by decide) 1 2)
      (Layout.route_simple (by decide) (by decide) (by decide) 1 2)⟩

end Subdivision

/-! ### Orthogonal unit paths and crossing neighborhoods -/

section UnitPaths

private def exampleGraph : Graph := ⟨[0, 1, 2, 3, 4, 5], [(0, 2), (1, 3), (4, 5)]⟩

private theorem declared :
    ∀ e ∈ exampleGraph.edges, e.1 ∈ exampleGraph.vertices ∧ e.2 ∈ exampleGraph.vertices := by
  intro e he
  simp only [exampleGraph, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

private theorem loopless : ∀ e ∈ exampleGraph.edges, e.1 ≠ e.2 := by
  intro e he
  simp only [exampleGraph, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

private theorem degree : ∀ v, exampleGraph.incidenceVertices.count v ≤ 3 := by
  have hn : exampleGraph.incidenceVertices.Nodup := by decide
  exact fun v => (List.nodup_iff_count_le_one.1 hn v).trans (by decide)

private def crossing : Point := (10, 50)
private theorem first_member : crossing ∈ exampleGraph.unitPath 0 := by decide
private theorem second_member : crossing ∈ exampleGraph.unitPath 1 := by decide
private theorem not_center : crossing ∉ exampleGraph.orthogonalPositions := by decide

private theorem strict_crossing : exampleGraph.BridgeStemCrossing 0 1 false crossing := by
  change Transverse (2, 50) (18, 50) (10, 12) (10, 52) (realPoint (10, 50))
  norm_num [Transverse, realPoint]

example :
    exampleGraph.unitPaths.length = 3 ∧
    exampleGraph.unitPath 3 = [] ∧
    ((exampleGraph.unitPath 0).head? = some (4, 4) ∧
      (exampleGraph.unitPath 0).getLast? = some (20, 20)) ∧
    (StraightThrough (exampleGraph.unitPath 0) crossing (1, 0) ∧
      StraightThrough (exampleGraph.unitPath 1) crossing (0, 1)) ∧
    crossing ∉ exampleGraph.unitPath 2 ∧
    Layout.center 2 ∉ exampleGraph.unitPath 1 ∧
    ((exampleGraph.unitPath 0).getD 55 crossing = crossing - (1, 0) ∧
      (exampleGraph.unitPath 0).getD 57 crossing = crossing + (1, 0)) ∧
    ((exampleGraph.unitPath 1).getD 39 crossing = crossing - (0, 1) ∧
      (exampleGraph.unitPath 1).getD 41 crossing = crossing + (0, 1)) ∧
    (0 < 56 ∧ 56 + 1 < (exampleGraph.unitPath 0).length ∧
      (((exampleGraph.unitPath 0).getD 55 crossing = crossing - (1, 0) ∧
        (exampleGraph.unitPath 0).getD 57 crossing = crossing + (1, 0)) ∨
        ((exampleGraph.unitPath 0).getD 55 crossing = crossing + (1, 0) ∧
          (exampleGraph.unitPath 0).getD 57 crossing = crossing - (1, 0)))) ∧
    (crossing ∉ (exampleGraph.orthogonalRoutes exampleGraph.canonicalPorts)[0] ∧
      crossing ∉ (exampleGraph.orthogonalRoutes exampleGraph.canonicalPorts)[1]) ∧
    ((exampleGraph.unitPath 0).head? ≠ some crossing ∧
      (exampleGraph.unitPath 0).getLast? ≠ some crossing) ∧
    (length ((exampleGraph.unitPath 0).getD 1 (2, 4)) (2, 4) = 1 ∧
      length (2, 4) ((exampleGraph.unitPath 0).getD 3 (2, 4)) = 1) ∧
    (exampleGraph.unitPath 0).getD 1 (2, 4) ≠ (exampleGraph.unitPath 0).getD 3 (2, 4) ∧
    crossing ∈ exampleGraph.crossingCandidates exampleGraph.canonicalPorts := by
  refine ⟨by decide, by decide, by decide,
    strict_crossing.neighbors declared loopless (by decide) (by decide), ?_, ?_,
    by decide, by decide,
    (strict_crossing.neighbors declared loopless (by decide) (by decide)).1.getD_neighbors
      (Graph.unitPath_nodup exampleGraph declared loopless (by decide))
      (k := 56) (by decide) (by decide),
    strict_crossing.not_listed declared (by decide) (by decide),
    Graph.unitPath_not_endpoints exampleGraph declared loopless (by decide) not_center,
    Graph.unitPath_neighbor_lengths exampleGraph declared loopless (by decide)
      (k := 2) (by decide) (by decide) (by decide),
    Graph.unitPath_neighbors_distinct exampleGraph declared loopless (by decide)
      (k := 2) (by decide) (by decide) (by decide),
    Graph.unitPath_shared_mem_crossingCandidates exampleGraph declared loopless degree
      (by decide) (by decide) (by decide) not_center first_member second_member⟩
  · intro h
    have hindex := Graph.unitPath_atMostTwo exampleGraph declared loopless degree
      (by decide : 0 < exampleGraph.edges.length) (by decide : 1 < exampleGraph.edges.length)
      (by decide : 2 < exampleGraph.edges.length) (by decide) not_center first_member
      second_member h
    omega
  · rw [Graph.unitPath_center_iff exampleGraph declared loopless (by decide) (by decide)]
    decide

private def reverseGraph : Graph := ⟨[0, 1, 2, 3, 4, 5], [(2, 0), (3, 1), (4, 5)]⟩
private def starGraph : Graph := ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩
private def returnStar : Graph := ⟨[0, 1, 2, 3], [(1, 0), (2, 0), (3, 0)]⟩

private theorem star_declared :
    ∀ e ∈ starGraph.edges, e.1 ∈ starGraph.vertices ∧ e.2 ∈ starGraph.vertices := by
  intro e he
  simp only [starGraph, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

private theorem star_loopless : ∀ e ∈ starGraph.edges, e.1 ≠ e.2 := by
  intro e he
  simp only [starGraph, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

private theorem star_degree : ∀ v, starGraph.incidenceVertices.count v ≤ 3 := by
  intro v
  by_cases hv : v ∈ starGraph.incidenceVertices
  · have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
      simpa [starGraph, Graph.incidenceVertices, or_assoc, or_left_comm, or_comm] using hv
    rcases hv' with rfl | rfl | rfl | rfl <;> decide
  · rw [List.count_eq_zero_of_not_mem hv]
    decide

example (d : Point) :
    ((reverseGraph.unitPath 0).getD 39 crossing = crossing + (1, 0) ∧
      (reverseGraph.unitPath 0).getD 41 crossing = crossing - (1, 0)) ∧
    ((reverseGraph.unitPath 1).getD 43 crossing = crossing + (0, 1) ∧
      (reverseGraph.unitPath 1).getD 45 crossing = crossing - (0, 1)) ∧
    (Layout.center 0 ∈ starGraph.unitPath 0 ∧ Layout.center 0 ∈ starGraph.unitPath 1 ∧
      Layout.center 0 ∈ starGraph.unitPath 2) ∧
    (starGraph.endpointNeighbor 0 false = (3, 4) ∧
      starGraph.endpointNeighbor 1 false = (4, 5) ∧
      starGraph.endpointNeighbor 2 false = (5, 4)) ∧
    (returnStar.endpointNeighbor 0 true = (3, 4) ∧
      returnStar.endpointNeighbor 1 true = (4, 5) ∧
      returnStar.endpointNeighbor 2 true = (5, 4)) ∧
    (exampleGraph.unitPath 0).getD 1 d =
      Layout.center (exampleGraph.vertices.idxOf (exampleGraph.edgeEndpoint 0 false)) +
        Layout.portStep (Graph.portAt exampleGraph.canonicalPorts 0 false) ∧
    (exampleGraph.unitPath 0).getD ((exampleGraph.unitPath 0).length - 2) d =
      Layout.center (exampleGraph.vertices.idxOf (exampleGraph.edgeEndpoint 0 true)) +
        Layout.portStep (Graph.portAt exampleGraph.canonicalPorts 0 true) ∧
    starGraph.endpointNeighbor 0 false ≠ starGraph.endpointNeighbor 1 false :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   Graph.unitPath_first_neighbor exampleGraph declared loopless (by decide) d,
   Graph.unitPath_last_neighbor exampleGraph declared loopless (by decide) d,
   Graph.endpointNeighbor_ne starGraph star_declared star_loopless star_degree
     (by decide) (by decide) (by decide) false false (by decide)⟩

end UnitPaths

/-! ### Rotation certificates and polygonal embeddings -/

section RotationAndPolygonal

private def fourRayGraph : Graph :=
  ⟨[0, 1, 2, 3, 4], [(0, 1), (0, 2), (0, 3), (0, 4)]⟩

private def fourRayDrawing : OrthogonalDrawing :=
  ⟨[(0, 0), (2, 0), (0, -2), (-2, 0), (0, 2)],
    [[(0, 0), (2, 0)], [(0, -2), (0, 0)], [(-2, 0), (0, 0)], [(0, 0), (0, 2)]]⟩

example :
    (OrthogonalDrawing.rotationCertificate fourRayGraph fourRayDrawing).successor =
      [2, 1, 4, 3, 6, 5, 0, 7] ∧
    RotationCertificate.verifyGenusZero fourRayGraph
      (OrthogonalDrawing.rotationCertificate fourRayGraph fourRayDrawing) = true ∧
    (OrthogonalDrawing.rotationCertificate fourRayGraph ⟨[], []⟩).successor =
      [0, 1, 0, 3, 0, 5, 0, 7] ∧
    RotationCertificate.verifyRotation fourRayGraph
      (OrthogonalDrawing.rotationCertificate fourRayGraph ⟨[], []⟩) = false ∧
    (OrthogonalDrawing.rotationCertificate (⟨[], []⟩ : Graph) ⟨[], []⟩).successor = [] := by
  decide

/-- `encOrthogonalDrawing` preserves the exact encoded words of the former pair encoding
`encProd encRoute (encList encRoute)`. -/
example (d : OrthogonalDrawing) :
    encOrthogonalDrawing d =
      Cslib.Encoding.encProd encRoute (Turing.MultiTapeTM.encList encRoute)
        (d.positions, d.routes) :=
  rfl

private def oneEdge : Graph := ⟨[7, 23], [(7, 23)]⟩
private def oneEdgeIdx : Fin oneEdge.edges.length := ⟨0, by simp [oneEdge]⟩
private def reversedDrawing : OrthogonalDrawing := ⟨[(0, 0), (2, 0)], [[(2, 0), (0, 0)]]⟩

private theorem validDrawing : IsPlanarOrthogonalDrawing oneEdge reversedDrawing where
  vertexCount := rfl
  edgeCount := rfl
  labelsNodup := by decide
  positionsNodup := by decide
  endpointsDeclared := by simp [oneEdge]
  loopless := by simp [oneEdge]
  endpoints i hi := by
    have hi0 : i = 0 := by simpa [oneEdge] using hi
    subst i
    exact .inr ⟨rfl, rfl⟩
  orthogonal i hi := by
    have hi0 : i = 0 := by simpa [oneEdge] using hi
    subst i
    simp [reversedDrawing, IsOrthogonal, List.consecutivePairs, AxisAligned]
  simple i hi := by
    have hi0 : i = 0 := by simpa [oneEdge] using hi
    subst i
    simp [reversedDrawing, IsSimple, List.consecutivePairs]
  avoidsVertices i hi v hv _ := by
    have hi0 : i = 0 := by simpa [oneEdge] using hi
    subst i
    simpa [oneEdge] using hv
  contacts i hi j hj hij := by
    have hi0 : i = 0 := by simpa [oneEdge] using hi
    have hj0 : j = 0 := by simpa [oneEdge] using hj
    exact False.elim (hij (hi0.trans hj0.symm))

example :
    validDrawing.polygonalDrawing.IsEmbedding ∧
    (validDrawing.polygonalDrawing.route oneEdgeIdx).bends = 0 ∧
    (validDrawing.polygonalDrawing.route oneEdgeIdx).endpoint false =
      validDrawing.polygonalDrawing.vertex 7 ∧
    validDrawing.polygonalDrawing.vertex 7 ≠ validDrawing.polygonalDrawing.vertex 23 :=
  ⟨validDrawing.isEmbedding_polygonalDrawing, rfl,
    validDrawing.polygonalDrawing.endpoint_eq oneEdgeIdx false,
    validDrawing.isEmbedding_polygonalDrawing.vertex_ne (by decide) (by decide) (by decide)⟩

end RotationAndPolygonal

end CslibFrontierTests.OrthogonalDrawing
