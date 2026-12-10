/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Star
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeContractionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Bouquet
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.EdgeTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Forward
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Restoration
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Star
import CslibFrontier.Foundations.Geometry.Polygonal.CircleConnector
import Mathlib.Tactic.IntervalCases

/-!
Ordinary-import clients APPLY the complete general forward theorem with no supplied drawing
or local split. Families cover arbitrary degree, empty graphs, points and bridges. Concrete
certificates cover one empty contraction block, nonbridge parallel edges, loops at both
endpoints, untouched loop components, sparse duplicate declarations and isolates. A realized
clockwise triple also excludes its reflected cyclic order.
-/

namespace CslibFrontierTests.PolygonalForward

open Cslib Cslib.Polygonal Cslib.Complexity Cslib.Complexity.Graph
open RotationSystem

-- This applies general forward directly to a nonloop graph of every degree, including >4.
example (n : ℕ) : ∃ D : PolygonalDrawing (starGraph n),
    D.IsEmbedding ∧ D.Realizes (starRotation n) :=
  (starRotation n).exists_polygonalDrawing (starGraph_endpoints_declared n)
    (numericalGenusZero_starRotation n)

example : ∃ D : PolygonalDrawing (starGraph 13), ∃ hD : D.IsEmbedding,
    ∀ d, (D.rotationOfDirections hD.directions_injective).rotate d =
      (starRotation 13).rotate d := by
  obtain ⟨D, hD, hr⟩ := (starRotation 13).exists_polygonalDrawing
    (starGraph_endpoints_declared 13) (numericalGenusZero_starRotation 13)
  exact ⟨D, hD,
    (D.realizes_rotationOfDirections hD.germ_ne_zero hD.directions_injective).rotate_eq hr⟩

private theorem checkedGenus {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (h : RotationCertificate.verifyEuler G (RotationCertificate.ofRotation r) = true) :
    r.NumericalGenusZero := by
  have he := (RotationCertificate.verifyEuler_eq_true_iff
    (RotationCertificate.verifyRotation_ofRotation r hG)).mp h
  exact RotationCertificate.decode_ofRotation r hG ▸ he

private abbrev points : Graph := ⟨[7, 11, 1000000, 7, 1000000], []⟩

private def soleEdge : RotationSystem (lastEdgeGraph points 7 11) where
  rotate := Equiv.refl _
  sameCycle_iff := by decide +kernel

-- Both retained blocks are empty. Isolated declarations include sparse duplicates.
example : ∃ D : PolygonalDrawing (lastEdgeGraph points 7 11),
    D.IsEmbedding ∧ D.Realizes soleEdge :=
  soleEdge.exists_polygonalDrawing (by decide +kernel)
    (checkedGenus soleEdge (by decide +kernel) (by decide +kernel))

private abbrev oneBlock : Graph := ⟨[0, 1, 12, 12], [(0, 0)]⟩

private def pendant : RotationSystem (lastEdgeGraph oneBlock 0 1) where
  rotate := Equiv.swap ((⟨0, by decide⟩, false) : Dart (lastEdgeGraph oneBlock 0 1))
    (⟨0, by decide⟩, true) * Equiv.swap
      ((⟨0, by decide⟩, true) : Dart (lastEdgeGraph oneBlock 0 1)) (⟨1, by decide⟩, false)
  sameCycle_iff := by decide +kernel

-- One source cycle has an empty tail; its precise connector insertion is reconstructed.
example : ∃ D : PolygonalDrawing (lastEdgeGraph oneBlock 0 1),
    D.IsEmbedding ∧ D.Realizes pendant :=
  pendant.exists_polygonalDrawing (by decide +kernel)
    (checkedGenus pendant (by decide +kernel) (by decide +kernel))

private abbrev otherBlock : Graph := ⟨[0, 1, 12, 12], [(1, 1)]⟩

private def pendantOther : RotationSystem (lastEdgeGraph otherBlock 0 1) where
  rotate := Equiv.swap ((⟨0, by decide⟩, false) : Dart (lastEdgeGraph otherBlock 0 1))
    (⟨0, by decide⟩, true) * Equiv.swap
      ((⟨0, by decide⟩, true) : Dart (lastEdgeGraph otherBlock 0 1)) (⟨1, by decide⟩, true)
  sameCycle_iff := by decide +kernel

-- The opposite empty-tail orientation is also reconstructed without a supplied gap.
example : ∃ D : PolygonalDrawing (lastEdgeGraph otherBlock 0 1),
    D.IsEmbedding ∧ D.Realizes pendantOther :=
  pendantOther.exists_polygonalDrawing (by decide +kernel)
    (checkedGenus pendantOther (by decide +kernel) (by decide +kernel))

private abbrev residual : Graph :=
  ⟨[7, 11, 50, 1000000, 7, 1000000], [(7, 7), (11, 11), (7, 11), (50, 50)]⟩

private def certificate : RotationCertificate := ⟨[1, 4, 3, 9, 8, 2, 7, 6, 0, 5]⟩

private noncomputable def nonbridge : RotationSystem (lastEdgeGraph residual 7 11) :=
  RotationCertificate.decode _ certificate (by decide +kernel)

private theorem nonbridgeGenus : nonbridge.NumericalGenusZero :=
  (RotationCertificate.verifyEuler_eq_true_iff
    (G := lastEdgeGraph residual 7 11) (c := certificate) (by decide +kernel)).mp
      (by decide +kernel)

-- The selected nonbridge has a parallel occurrence that becomes a target loop and
-- must reopen at two separate cut ends. The third loop component and isolates stay intact.
example : ∃ D : PolygonalDrawing (lastEdgeGraph residual 7 11),
    D.IsEmbedding ∧ D.Realizes nonbridge :=
  nonbridge.exists_polygonalDrawing (by decide +kernel) nonbridgeGenus

-- General forward also covers empty listed graphs and repeated isolated declarations.
private def emptyRotation : RotationSystem points where
  rotate := Equiv.refl _
  sameCycle_iff := by decide

example : ∃ D : PolygonalDrawing points, D.IsEmbedding ∧ D.Realizes emptyRotation :=
  emptyRotation.exists_polygonalDrawing (by decide)
    (checkedGenus emptyRotation (by decide) (by decide +kernel))

example (r : RotationSystem ⟨[], []⟩) :
    ∃ D : PolygonalDrawing ⟨[], []⟩, D.IsEmbedding ∧ D.Realizes r := by
  apply r.exists_polygonalDrawing
  · simp [Graph.incidenceVertices]
  · intro root hroot
    simp at hroot

private theorem starInterval : starDartEquiv 5 (1, true) ∈ (starRotation 5).rotationInterval
    (starDartEquiv 5 (0, true)) (starDartEquiv 5 (2, true)) := by
  have hdist₁ : (starRotation 5).rotationDistance (starDartEquiv 5 (0, true))
      (starDartEquiv 5 (1, true)) = 1 := by
    apply (starRotation 5).rotationDistance_eq _ _ (by decide +kernel) 1 (by decide +kernel)
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    decide +kernel
  have hdist₂ : (starRotation 5).rotationDistance (starDartEquiv 5 (0, true))
      (starDartEquiv 5 (2, true)) = 2 := by
    apply (starRotation 5).rotationDistance_eq _ _ (by decide +kernel) 2 (by decide +kernel)
    intro k hk
    interval_cases k <;> decide +kernel
  have hmem : starDartEquiv 5 (1, true) ∈ (starRotation 5).rotationInterval
      (starDartEquiv 5 (0, true)) (starDartEquiv 5 (2, true)) := by
    apply ((starRotation 5).mem_rotationInterval_iff_lt_distance _ _ _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).mpr
    omega
  exact hmem

-- The actual produced drawing pins the clockwise sign, independent of coordinates.
example : ∃ D : PolygonalDrawing (starGraph 5), D.IsEmbedding ∧ D.Realizes (starRotation 5) ∧
    sbtw (D.direction (starDartEquiv 5 (2, true)))
      (D.direction (starDartEquiv 5 (1, true))) (D.direction (starDartEquiv 5 (0, true))) ∧
    ¬sbtw (D.direction (starDartEquiv 5 (0, true)))
      (D.direction (starDartEquiv 5 (1, true))) (D.direction (starDartEquiv 5 (2, true))) := by
  obtain ⟨D, hD, hR⟩ := (starRotation 5).exists_polygonalDrawing
    (starGraph_endpoints_declared 5) (numericalGenusZero_starRotation 5)
  have hclock := (hR.clockwise (starDartEquiv 5 (0, true)) (starDartEquiv 5 (1, true))
    (starDartEquiv 5 (2, true)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).mpr starInterval
  exact ⟨D, hD, hR, hclock, hclock.not_sbtw⟩

-- This is the literal reflection of the explicit star across the real axis.
private def reflectedStar : PolygonalDrawing (starGraph 5) where
  vertex := fun w => if w = 5 then 0 else ⟨(w : ℝ) + 1, -1⟩
  route := fun e => Route.line ⟨(e.val : ℝ) + 1, -1⟩ 0
  endpoint_eq := by
    intro e side
    let i : Fin 5 := ⟨e.val, by simpa [starGraph] using e.isLt⟩
    have he : (e, side) = starDartEquiv 5 (i, side) := rfl
    rw [he, vertex_starDartEquiv]
    cases side
    · have hi : i.val ≠ 5 := Nat.ne_of_lt i.isLt
      simp [Route.endpoint, hi, i]
    · simp [Route.endpoint]

example (w : ℕ) : reflectedStar.vertex w =
    (starRingEnd ℂ) ((PolygonalDrawing.star 5).vertex w) := by
  by_cases hw : w = 5
  · simp [reflectedStar, PolygonalDrawing.star, PolygonalDrawing.starPoint, hw]
  · simp only [reflectedStar, PolygonalDrawing.star, PolygonalDrawing.starPoint, ite_eq_right hw]
    rfl

-- Reflection keeps an actual drawing but reverses the required clockwise order.
example : ¬reflectedStar.Realizes (starRotation 5) := by
  have hdir (i : Fin 5) : reflectedStar.direction (starDartEquiv 5 (i, true)) =
      -((⟨(i.val : ℝ) + 1, 1⟩ : ℂ).arg : Real.Angle) := by
    change (((Route.line ⟨(i.val : ℝ) + 1, -1⟩ 0).germ true).arg : Real.Angle) = _
    rw [Route.germ_line]
    simp only [↓reduceIte, sub_zero]
    exact Complex.arg_conj_coe_angle ⟨(i.val : ℝ) + 1, 1⟩
  have h01 := arg_port_strictAnti (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have h12 := arg_port_strictAnti (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  have h1 := arg_port_mem (x := 1) (by norm_num)
  have h3 := arg_port_mem (x := 3) (by norm_num)
  have href : sbtw (reflectedStar.direction (starDartEquiv 5 (0, true)))
      (reflectedStar.direction (starDartEquiv 5 (1, true)))
      (reflectedStar.direction (starDartEquiv 5 (2, true))) := by
    rw [hdir, hdir, hdir]
    norm_num
    rw [← Real.Angle.coe_neg, ← Real.Angle.coe_neg, ← Real.Angle.coe_neg]
    exact sbtw_angle_of_lt_of_span_lt (by linarith) (by linarith)
      (by linarith [h1.2, h3.1, Real.pi_pos])
  intro hR
  exact hR.not_counterclockwise (starDartEquiv 5 (0, true)) (starDartEquiv 5 (1, true))
    (starDartEquiv 5 (2, true)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) starInterval href

end CslibFrontierTests.PolygonalForward

/-!
Ordinary-import regression clients for the complete loop-only forward realization. The
unbounded-degree family uses the existing numerical duality and ordered stars; no genus-zero
assumption is supplied by the test caller. Concrete successor tables also exercise nested and
disjoint loops, repeated edge pairs, disconnected components, sparse duplicated declarations,
isolates, and the empty graph. The wrong cyclic order and interlacing obstruction are negative
checks. No full-graph or geometric-converse equivalence is claimed.
-/

namespace CslibFrontierTests.PolygonalBouquet

open Cslib Cslib.Complexity Cslib.Complexity.Graph
open Polygonal RotationSystem

private theorem star_dual_loops (n : ℕ) (e : Fin (starRotation n).dualGraph.edges.length) :
    (Dart.vertex (G := (starRotation n).dualGraph) (e, false)) = Dart.vertex (e, true) := by
  let i : Fin (starGraph n).edges.length := ⟨e.val, by simpa using e.isLt⟩
  have he (b : Bool) : (e, b) = (starRotation n).dualDartEquiv (i, b) := rfl
  rw [he false, he true, vertex_dualDartEquiv, vertex_dualDartEquiv, faceId_eq_iff]
  exact sameFace_starRotation _ _

-- This produces an embedded bouquet of n indexed loops, for every n, with no degree bound.
example (n : ℕ) : ∃ D : PolygonalDrawing (starRotation n).dualGraph,
    D.IsEmbedding ∧ D.Realizes (starRotation n).dualRotation :=
  (starRotation n).dualRotation.exists_polygonalDrawing_of_loops
    (starRotation n).dualGraph_endpoints_declared
    (((starRotation n).numericalGenusZero_dual_iff (starGraph_endpoints_declared n)).mpr
      (numericalGenusZero_starRotation n)) (star_dual_loops n)

-- All 2*n darts of this family lie at one vertex whenever a dart exists.
example (n : ℕ) : Fintype.card (Dart (starRotation n).dualGraph) = 2 * n := by
  rw [Dart.card, dualGraph_length]
  simp [starGraph]

example (n : ℕ) (a b : Dart (starRotation n).dualGraph) : a.vertex = b.vertex := by
  obtain ⟨a, rfl⟩ := (starRotation n).dualDartEquiv.surjective a
  obtain ⟨b, rfl⟩ := (starRotation n).dualDartEquiv.surjective b
  rw [vertex_dualDartEquiv, vertex_dualDartEquiv, faceId_eq_iff]
  exact sameFace_starRotation _ _

-- Three repeated loops at 100: cyclic word 0-,1-,1+,0+,2-,2+.
-- Two repeated loops at 7 are disjoint; 42 and 1000000 are disconnected isolates.
private abbrev listed : Graph :=
  ⟨[100, 7, 100, 42, 1000000, 7], [(100, 100), (100, 100), (100, 100), (7, 7), (7, 7)]⟩

private def certificate : RotationCertificate := ⟨[2, 4, 3, 1, 5, 0, 7, 8, 9, 6]⟩

private noncomputable def rotation : RotationSystem listed :=
  RotationCertificate.decode listed certificate (by decide)

private theorem genus : rotation.NumericalGenusZero :=
  (RotationCertificate.verifyEuler_eq_true_iff (G := listed) (c := certificate)
    (by decide)).mp (by decide)

example : ∃ D : PolygonalDrawing listed, D.IsEmbedding ∧ D.Realizes rotation :=
  rotation.exists_polygonalDrawing_of_loops (by decide) genus (by decide)

example : (PolygonalDrawing.bouquet rotation (by decide)).IsEmbedding :=
  PolygonalDrawing.bouquet_isEmbedding rotation (by decide) genus (by decide)

example : (PolygonalDrawing.bouquet rotation (by decide)).vertex 42 ≠
    (PolygonalDrawing.bouquet rotation (by decide)).vertex 1000000 :=
  (PolygonalDrawing.bouquet_isEmbedding rotation (by decide) genus (by decide)).vertex_ne
    (by decide) (by decide) (by decide)

-- Actual nested and disjoint five-segment contacts, at arbitrary real parameters.
example (i j : Fin 5) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (h : (portLoop 1 6).eval i s = (portLoop 2 3).eval j t) :
    (portLoop 1 6).eval i s = 0 :=
  portLoop_contact_eq_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) i j hs ht h

example (i j : Fin 5) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (h : (portLoop 4 1).eval i s = (portLoop 8 5).eval j t) :
    (portLoop 4 1).eval i s = 0 :=
  portLoop_contact_eq_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) i j hs ht h

example : (portLoop 1 200).IsSimple := isSimple_portLoop (by norm_num)

-- Interlacing port intervals really do cross, here along overlapping upper segments.
example : (portLoop 1 3).eval (2 : Fin 5) (3 / 4) =
    (portLoop 2 4).eval (2 : Fin 5) (1 / 4) := by
  rw [eval_portLoop 1 3 2 (3 / 4), eval_portLoop 2 4 2 (1 / 4)]
  apply Complex.ext <;> norm_num

example : (portLoop 1 3).eval (2 : Fin 5) (3 / 4) ≠ 0 := by
  intro h
  rw [eval_portLoop 1 3 2 (3 / 4)] at h
  have := congrArg Complex.im h
  norm_num at this

-- Positive ports pin the fixed clockwise orientation; reversing it fails.
example : sbtw ((⟨3, 1⟩ : ℂ).arg : Real.Angle) ((⟨2, 1⟩ : ℂ).arg : Real.Angle)
    ((⟨1, 1⟩ : ℂ).arg : Real.Angle) := clockwise_ports (by norm_num) (by norm_num) (by norm_num)

example : ¬sbtw ((⟨1, 1⟩ : ℂ).arg : Real.Angle) ((⟨2, 1⟩ : ℂ).arg : Real.Angle)
    ((⟨3, 1⟩ : ℂ).arg : Real.Angle) :=
  (clockwise_ports (a := 1) (b := 2) (c := 3) (by norm_num) (by norm_num) (by norm_num)).not_sbtw

private def wrongCertificate : RotationCertificate := ⟨[5, 3, 0, 2, 1, 4, 9, 6, 7, 8]⟩

private noncomputable def wrongRotation : RotationSystem listed :=
  RotationCertificate.decode listed wrongCertificate (by decide)

-- The exact drawing of the given rotation cannot also realize its reversed order.
example : ¬(PolygonalDrawing.bouquet rotation (by decide)).Realizes wrongRotation := by
  have hdist : rotation.rotationDistance (0, false) (1, true) = 2 := by
    apply rotation.rotationDistance_eq _ _ (by decide) 2 (by decide)
    intro k hk
    interval_cases k <;> decide
  have hmem : (1, false) ∈ rotation.rotationInterval (0, false) (1, true) := by
    unfold RotationSystem.rotationInterval
    rw [hdist]
    decide
  have hwrong : wrongRotation.rotationDistance (0, false) (1, true) = 4 := by
    apply wrongRotation.rotationDistance_eq _ _ (by decide) 4 (by decide)
    intro k hk
    interval_cases k <;> decide
  have hnot : (1, false) ∉ wrongRotation.rotationInterval (0, false) (1, true) := by
    unfold RotationSystem.rotationInterval
    rw [hwrong]
    decide
  intro h
  have hclock := (PolygonalDrawing.bouquet_realizes rotation (by decide)).clockwise
    (0, false) (1, false) (1, true) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact hnot ((h.clockwise _ _ _ (by decide) (by decide)
    (by decide) (by decide) (by decide)).mp (hclock.mpr hmem))

-- Three indexed loops in the cyclic word 0-,1-,0+,1+,2-,2+ contain a torus obstruction.
-- This differs from the existing private two-loop regression model.
private abbrev interlaced : Graph := ⟨[11, 11, 90], [(11, 11), (11, 11), (11, 11)]⟩

private def interlacedCertificate : RotationCertificate := ⟨[2, 3, 1, 4, 5, 0]⟩

private noncomputable def interlacedRotation : RotationSystem interlaced :=
  RotationCertificate.decode interlaced interlacedCertificate (by decide)

example : ¬interlacedRotation.NumericalGenusZero := by
  have hdist : interlacedRotation.rotationDistance (1, false) (1, true) = 2 := by
    apply interlacedRotation.rotationDistance_eq _ _ (by decide) 2 (by decide)
    intro k hk
    interval_cases k <;> decide
  have hcross : interlacedRotation.Alternates (0, false) (0, true) (1, false) (1, true) := by
    unfold RotationSystem.Alternates RotationSystem.rotationInterval
    rw [hdist]
    decide
  intro hr
  exact interlacedRotation.not_alternates_loops (by decide) hr 0 1 (by decide)
    (by decide) (by decide) hcross

-- No edges, repeated sparse isolates, and no declared vertices at all.
example (vs : List ℕ) (r : RotationSystem ⟨vs, []⟩) :
    ∃ D : PolygonalDrawing ⟨vs, []⟩, D.IsEmbedding ∧ D.Realizes r := by
  apply r.exists_polygonalDrawing_of_loops
  · simp [Graph.incidenceVertices]
  · intro root _
    simp [Dart]
  · intro e
    exact Fin.elim0 e

example (r : RotationSystem ⟨[], []⟩) :
    ∃ D : PolygonalDrawing ⟨[], []⟩, D.IsEmbedding ∧ D.Realizes r := by
  apply r.exists_polygonalDrawing_of_loops
  · simp [Graph.incidenceVertices]
  · intro root hroot
    simp at hroot
  · intro e
    exact Fin.elim0 e

end CslibFrontierTests.PolygonalBouquet

/-!
Automatic split layout on the actual contraction of a nonbridge parallel edge, with
loops at both original endpoints, duplicate declarations and an untouched isolate.
The remaining parallel edge becomes a loop and its two cut ends are assigned to opposite
new centers. No separator, center or connector-order premise is supplied.
The restoration client constructs and checks the actual source embedding without a supplied split.
The restored realization keeps the original clockwise convention.
-/

namespace CslibFrontierTests.PolygonalContractionSplit

open Cslib Cslib.Polygonal Cslib.Complexity Cslib.Complexity.Graph
open RotationSystem

private abbrev retained : Graph := ⟨[7, 11, 7, 100, 100], [(7, 7), (11, 11), (7, 11)]⟩

private abbrev source : Graph := lastEdgeGraph retained 7 11

private def certificate : Graph.RotationCertificate := ⟨[1, 4, 3, 7, 6, 2, 0, 5]⟩

private noncomputable def rotation : RotationSystem source :=
  Graph.RotationCertificate.decode source certificate (by decide +kernel)

private theorem genus : rotation.NumericalGenusZero :=
  (Graph.RotationCertificate.verifyEuler_eq_true_iff (G := source) (c := certificate)
    (by decide +kernel)).mp (by decide +kernel)

private abbrev target : Graph := contractLastEdgeGraph retained 7 11

private abbrev parallel : Fin target.edges.length := ⟨2, by decide +kernel⟩

private noncomputable def targetRotation : RotationSystem target :=
  rotation.contractLastEdge (by decide)

private theorem target_genus : targetRotation.NumericalGenusZero :=
  rotation.numericalGenusZero_contractLastEdge (by decide) (by decide +kernel) genus

private noncomputable def drawing : PolygonalDrawing target :=
  PolygonalDrawing.bouquet targetRotation (by decide +kernel)

private theorem embedded : drawing.IsEmbedding :=
  PolygonalDrawing.bouquet_isEmbedding targetRotation (by decide +kernel) target_genus
    (by decide +kernel)

private theorem realized : drawing.Realizes targetRotation :=
  PolygonalDrawing.bouquet_realizes targetRotation (by decide +kernel)

-- Both source endpoint loops survive; the remaining parallel edge is reopened from
-- two distinct actual cut ends, with separated continuous spokes at the new centers.
example : ∃ ρ > 0, ∃ a ∈ Metric.ball (drawing.vertex 11) ρ,
    ∃ b ∈ Metric.ball (drawing.vertex 11) ρ,
      (drawing.outsideRoute 11 ρ parallel).IsSimple ∧
      (∀ (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
        AffineMap.lineMap a (drawing.cutPort ρ (parallel, false)) s ≠
          AffineMap.lineMap b (drawing.cutPort ρ (parallel, true)) t) := by
  obtain ⟨ρ, hρ, _, hsimple, _⟩ := embedded.exists_restriction 11 (by decide +kernel)
  obtain ⟨a, ha, b, hb, f, hsep, hpa, hpb, _, _⟩ :=
    realized.exists_contraction_split rotation (by decide) embedded hρ
  refine ⟨ρ, hρ, a, ha, b, hb, hsimple parallel, fun s t hs ht => ?_⟩
  exact split_spokes_ne f hsep
    (hpa ⟨(parallel, false), by decide +kernel⟩ (by decide +kernel))
    (hpb ⟨(parallel, true), by decide +kernel⟩ (by decide +kernel)) hs ht

-- Apply the actual restoration constructor: all four source routes, including the
-- selected parallel connector and both endpoint loops, have full continuous simplicity.
example : ∃ D : PolygonalDrawing source,
    (∀ e, (D.route e).IsSimple) ∧ D.vertex 7 ≠ D.vertex 11 := by
  obtain ⟨ρ, hρ, _, hsimple, _, hcut⟩ := embedded.exists_restriction 11 (by decide +kernel)
  obtain ⟨a, ha, b, hb, f, hsep, hpa, hpb, _, _⟩ :=
    realized.exists_contraction_split rotation (by decide) embedded hρ
  let D := drawing.restoration (by decide : 7 ≠ 11) ρ a b
  have hab : a ≠ b := fun heq => (ne_of_lt hsep) (congrArg f heq.symm)
  refine ⟨D, ?_, ?_⟩
  · intro e
    change (if h : e.val < retained.edges.length then
      drawing.restoredRoute ρ a b ⟨e.val, h⟩ else Route.line a b).IsSimple
    split_ifs with he
    · exact embedded.restoredRoute_simple (by decide) hρ hsimple hcut ha hb f hsep hpa hpb _
    · exact Route.isSimple_line hab
  · change drawing.restoredVertex a b 7 ≠ drawing.restoredVertex a b 11
    simpa [PolygonalDrawing.restoredVertex] using hab

-- Apply automatic restoration with no cut radius, separator, center, fan or embedding
-- of the source graph supplied by the client. Every real contact condition is included.
example : ∃ D : PolygonalDrawing source, D.IsEmbedding ∧ D.Realizes rotation := by
  obtain ⟨ρ, _, a, b, hD, hR⟩ := realized.exists_restoration rotation (by decide)
    (by decide +kernel) embedded
  exact ⟨drawing.restoration (by decide) ρ a b, hD, hR⟩

end CslibFrontierTests.PolygonalContractionSplit

/-!
Automatic two-fan geometry on actual finite circle points, including arbitrary degrees and
empty blocks. These clients choose no centers, affine separator or connector order. They
test all real spoke parameters. They do not assert general graph restoration.
-/

namespace CslibFrontierTests.PolygonalSplitFans

open Cslib Cslib.Polygonal Cslib.Complexity Cslib.Complexity.Graph

private theorem one_mem_unit_circle : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
  norm_num [Metric.mem_sphere, dist_eq_norm]

private theorem I_mem_unit_circle : Complex.I ∈ Metric.sphere (0 : ℂ) 1 := by
  norm_num [Metric.mem_sphere, dist_eq_norm]

private theorem neg_mem_unit_circle {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    -w ∈ Metric.sphere (0 : ℂ) 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using hw

-- The two diameters meet at zero and their port ends alternate.
example :
    Xor (sbtw ((-1 : ℂ).arg : Real.Angle) ((-Complex.I).arg : Real.Angle)
        ((1 : ℂ).arg : Real.Angle))
      (sbtw ((-1 : ℂ).arg : Real.Angle) (Complex.I.arg : Real.Angle)
        ((1 : ℂ).arg : Real.Angle)) := by
  have h := circle_chord_inter_iff_alternates
    (neg_mem_unit_circle one_mem_unit_circle) one_mem_unit_circle
    (neg_mem_unit_circle I_mem_unit_circle) I_mem_unit_circle
    (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
    (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
    (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
  have hmid (w : ℂ) : (0 : ℂ) ∈ openSegment ℝ (-w) w := by
    simpa only [midpoint_neg_self] using midpoint_mem_openSegment (𝕜 := ℝ) (-w) w
  simpa only [sub_zero] using h.mp ⟨0, hmid 1, hmid Complex.I⟩

-- Opposite sides of the inscribed square have no interior contact.
example :
    ¬Xor (sbtw ((1 : ℂ).arg : Real.Angle) ((-1 : ℂ).arg : Real.Angle)
        (Complex.I.arg : Real.Angle))
      (sbtw ((1 : ℂ).arg : Real.Angle) ((-Complex.I).arg : Real.Angle)
        (Complex.I.arg : Real.Angle)) := by
  have h := circle_chord_inter_iff_alternates one_mem_unit_circle I_mem_unit_circle
    (neg_mem_unit_circle one_mem_unit_circle) (neg_mem_unit_circle I_mem_unit_circle)
    (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
    (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
    (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
  simp only [sub_zero] at h
  apply mt h.mpr
  rintro ⟨w, hw₁, hw₂⟩
  rw [openSegment_eq_image_lineMap] at hw₁ hw₂
  obtain ⟨s, _, hs⟩ := hw₁
  obtain ⟨t, _, ht⟩ := hw₂
  have he := congrArg (fun z : ℂ => z.re + z.im) (hs.trans ht.symm)
  norm_num [AffineMap.lineMap_apply_module'] at he

private noncomputable def angle (n : ℕ) (i : Fin n) : ℝ :=
  ((i.val : ℝ) + 1) * Real.pi / (n + 1)

private theorem angle_pos {n : ℕ} (i : Fin n) : 0 < angle n i := by
  unfold angle
  positivity

private theorem angle_lt_pi {n : ℕ} (i : Fin n) : angle n i < Real.pi := by
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  rw [angle, div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

private noncomputable def upper (n : ℕ) (i : Fin n) : ℂ := circlePoint 0 1 (angle n i)

private noncomputable def lower (n : ℕ) (i : Fin n) : ℂ := circlePoint 0 1 (-angle n i)

private theorem upper_im {n : ℕ} (i : Fin n) : 0 < (upper n i).im := by
  rw [upper, circlePoint, zero_add, Complex.ofReal_one, one_mul]
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero] using
    Real.sin_pos_of_pos_of_lt_pi (angle_pos i) (angle_lt_pi i)

private theorem lower_im {n : ℕ} (i : Fin n) : (lower n i).im < 0 := by
  rw [lower, circlePoint, zero_add, Complex.ofReal_one, one_mul]
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero, Real.sin_neg] using
    neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (angle_pos i) (angle_lt_pi i))

private noncomputable def upperPorts (n : ℕ) : Finset ℂ := Finset.univ.image (upper n)

private noncomputable def lowerPorts (n : ℕ) : Finset ℂ := Finset.univ.image (lower n)

-- There is no degree bound; n or m may be zero, and the full real segment is tested.
private theorem automatic_fans (n m : ℕ) :
    ∃ a ∈ Metric.ball (0 : ℂ) 1, ∃ b ∈ Metric.ball (0 : ℂ) 1,
      ∀ (i : Fin n) (j : Fin m) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
        AffineMap.lineMap a (upper n i) s ≠ AffineMap.lineMap b (lower m j) t := by
  classical
  have hA (x : ℂ) (hx : x ∈ upperPorts n) : x ∈ Metric.sphere (0 : ℂ) 1 ∧
      turnArg x ∈ Set.Ioo 0 (0 + 2 * Real.pi) ∧
      ((x - 0).arg : Real.Angle) = (turnArg x : Real.Angle) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨circlePoint_mem_sphere 0 (by norm_num) _, ?_, ?_⟩
    · simpa only [zero_add] using turnArg_mem (upper_im i).ne'
    · simp only [sub_zero, turnArg_coe_angle]
  have hB (x : ℂ) (hx : x ∈ lowerPorts m) : x ∈ Metric.sphere (0 : ℂ) 1 ∧
      turnArg x ∈ Set.Ioo 0 (0 + 2 * Real.pi) ∧
      ((x - 0).arg : Real.Angle) = (turnArg x : Real.Angle) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨circlePoint_mem_sphere 0 (by norm_num) _, ?_, ?_⟩
    · simpa only [zero_add] using turnArg_mem (lower_im i).ne
    · simp only [sub_zero, turnArg_coe_angle]
  have hAB : ∀ x ∈ upperPorts n, ∀ y ∈ lowerPorts m, turnArg x < turnArg y := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact (turnArg_lt_iff (upper_im i).ne' (lower_im j).ne).mpr
      (Or.inl ⟨upper_im i, lower_im j⟩)
  obtain ⟨a, ha, b, hb, f, hsep, hpa, hpb, _, _⟩ :=
    exists_split_fans_of_finite_blocks (by norm_num) (upperPorts n) (lowerPorts m)
      turnArg 0 hA hB hAB
  refine ⟨a, ha, b, hb, fun i j s t hs ht => split_spokes_ne f hsep
    (hpa _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    (hpb _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)) hs ht⟩

example : ∃ a ∈ Metric.ball (0 : ℂ) 1, ∃ b ∈ Metric.ball (0 : ℂ) 1,
    ∀ (i : Fin 9) (j : Fin 7) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      AffineMap.lineMap a (upper 9 i) s ≠ AffineMap.lineMap b (lower 7 j) t :=
  automatic_fans 9 7

example : ∃ a ∈ Metric.ball (0 : ℂ) 1, ∃ b ∈ Metric.ball (0 : ℂ) 1,
    ∀ (i : Fin 0) (j : Fin 6) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      AffineMap.lineMap a (upper 0 i) s ≠ AffineMap.lineMap b (lower 6 j) t :=
  automatic_fans 0 6

example : ∃ a ∈ Metric.ball (0 : ℂ) 1, ∃ b ∈ Metric.ball (0 : ℂ) 1,
    ∀ (i : Fin 0) (j : Fin 0) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      AffineMap.lineMap a (upper 0 i) s ≠ AffineMap.lineMap b (lower 0 j) t :=
  automatic_fans 0 0

-- Moving an actual selected edge of a high-degree star last retains its embedding.
example : ∃ H u v,
    ∃ e : Fin (RotationSystem.starGraph 9).edges.length ≃
        Fin (RotationSystem.lastEdgeGraph H u v).edges.length,
      ∃ D : PolygonalDrawing (RotationSystem.lastEdgeGraph H u v),
        D.IsEmbedding ∧ H.edges = (RotationSystem.starGraph 9).edges.eraseIdx 3 ∧
          (e ⟨4, by decide⟩).val = 3 := by
  obtain ⟨H, u, v, e, hV, hedges, _, hv, hindex, _⟩ :=
    exists_lastEdge_reindex (RotationSystem.starGraph 9) ⟨3, by decide⟩
  refine ⟨H, u, v, e, (PolygonalDrawing.star 9).edgeTransport e hv, ?_, hedges,
    hindex ⟨4, by decide⟩ (by decide)⟩
  exact (PolygonalDrawing.star_isEmbedding 9).edgeTransport e hv (fun w => by
    change w ∈ (RotationSystem.starGraph 9).vertices ↔ w ∈ H.vertices
    rw [hV])

end CslibFrontierTests.PolygonalSplitFans
