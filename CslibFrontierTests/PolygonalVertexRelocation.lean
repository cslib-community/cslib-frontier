/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Reflection
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexStars
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Bouquet
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Points
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Relocation
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Star
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSupport
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.VertexPlacement
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.VertexTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Forward
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.EmbeddingNecessity
import CslibFrontier.Foundations.Geometry.Polygonal.LineEnds
import CslibFrontier.Foundations.Geometry.Polygonal.NoncrossingOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option linter.privateModule false

/-!
Ordinary MODULE clients use only public APIs. The off-center star and loop tests really
move a named point. No numerical value of the internally selected radius is assumed.
These examples check the actual relocation through ordinary public imports.
-/


namespace CslibFrontierTests.PolygonalVertexRelocation

open Cslib Polygonal Cslib.Complexity Graph RotationSystem
open Graph.PolygonalDrawing

private theorem offset_mem {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    z + (ρ / 4 : ℝ) ∈ Metric.ball z ρ := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ρ / 4)]
  linarith

private theorem offset_ne {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : z + (ρ / 4 : ℝ) ≠ z := by
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re] at hr
  linarith

private theorem realizes_transport {G : Graph} {D D' : PolygonalDrawing G}
    (hD' : D'.IsEmbedding) {r : RotationSystem G} (hR : D.Realizes r)
    (horder : ∀ x y z : Dart G, x.vertex = y.vertex → y.vertex = z.vertex →
      x ≠ y → y ≠ z → x ≠ z →
      (sbtw (D'.direction z) (D'.direction y) (D'.direction x) ↔
        sbtw (D.direction z) (D.direction y) (D.direction x))) : D'.Realizes r where
  nonzero := hD'.germ_ne_zero
  directions_injective := hD'.directions_injective
  clockwise := fun x y z hxy hyz hne hne' hne'' =>
    (horder x y z hxy hyz hne hne' hne'').trans
      (hR.clockwise x y z hxy hyz hne hne' hne'')

-- Twenty incident routes, without a degree bound or a caller-selected cut radius.
/-- A twenty-valent embedded vertex admits actual nontrivial local movement. -/
theorem star_twenty_relocation : ∃ ρ > 0,
    let D := PolygonalDrawing.star 20
    let a := D.vertex 20 + (ρ / 4 : ℝ)
    (D.relocateVertex 20 ρ a).vertex 20 ≠ D.vertex 20 ∧
    (D.relocateVertex 20 ρ a).IsEmbedding ∧
    (D.relocateVertex 20 ρ a).Realizes (PolygonalDrawing.star_isEmbedding 20).rotation := by
  let D := PolygonalDrawing.star 20
  have hD := PolygonalDrawing.star_isEmbedding 20
  obtain ⟨ρ, hρ, hmove⟩ := hD.exists_vertex_relocation_radius 20 (by decide)
  let a := D.vertex 20 + (ρ / 4 : ℝ)
  obtain ⟨hD', _, _, horder⟩ := hmove a (offset_mem hρ)
  refine ⟨ρ, hρ, ?_, hD', realizes_transport hD' hD.realizes_rotation horder⟩
  simpa only [relocateVertex, Function.update_self] using offset_ne (z := D.vertex 20) hρ

-- A literal clockwise triple remains clockwise, and its reversed order fails.
example : ∃ ρ > 0,
    let D := PolygonalDrawing.star 5
    let D' := D.relocateVertex 5 ρ (D.vertex 5 + (ρ / 4 : ℝ))
    let x := (starDartEquiv 5 (⟨0, by decide⟩, true))
    let y := (starDartEquiv 5 (1, true))
    let z := (starDartEquiv 5 (2, true))
    sbtw (D'.direction z) (D'.direction y) (D'.direction x) ∧
      ¬sbtw (D'.direction x) (D'.direction y) (D'.direction z) := by
  let D := PolygonalDrawing.star 5
  obtain ⟨ρ, hρ, hmove⟩ := (PolygonalDrawing.star_isEmbedding 5).exists_vertex_relocation_radius
    5 (by decide)
  obtain ⟨_, _, _, horder⟩ := hmove _ (offset_mem (z := D.vertex 5) hρ)
  have hold : sbtw
      (D.direction (starDartEquiv 5 (2, true)))
      (D.direction (starDartEquiv 5 (1, true)))
      (D.direction (starDartEquiv 5 (⟨0, by decide⟩, true))) := by
    dsimp only [D, direction, PolygonalDrawing.germ, PolygonalDrawing.star,
      starDartEquiv, Route.germ, Route.line, Route.start, Route.finish, Route.segments]
    convert clockwise_ports (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3) using 1 <;>
      norm_num [D, direction, PolygonalDrawing.germ, PolygonalDrawing.star,
        starDartEquiv, Route.germ, Route.line, Route.start, Route.finish, Route.segments]
  have hnew := (horder (starDartEquiv 5 (⟨0, by decide⟩, true)) (starDartEquiv 5 (1, true))
    (starDartEquiv 5 (2, true)) (by decide) (by decide) (by decide) (by decide)
    (by decide)).mpr hold
  exact ⟨ρ, hρ, hnew, hnew.not_sbtw⟩

-- Two actual parallel loop records plus a disconnected isolate, with a finite genus check.
private def loopGraph : Graph := ⟨[17, 42], [(17, 17), (17, 17)]⟩
private def loopCertificate : RotationCertificate := ⟨[1, 2, 3, 0]⟩
private noncomputable def loopRotation : RotationSystem loopGraph :=
  RotationCertificate.decode loopGraph loopCertificate (by decide)
private theorem loop_genus : loopRotation.NumericalGenusZero :=
  (RotationCertificate.verifyEuler_eq_true_iff
    (G := loopGraph) (c := loopCertificate) (by decide)).mp (by decide)
private noncomputable def loops : PolygonalDrawing loopGraph :=
  PolygonalDrawing.bouquet loopRotation (by decide)
private theorem loops_embedding : loops.IsEmbedding :=
  PolygonalDrawing.bouquet_isEmbedding loopRotation (by decide) loop_genus (by decide)

example : ∃ ρ > 0,
    let a := loops.vertex 17 + (ρ / 4 : ℝ)
    let D' := loops.relocateVertex 17 ρ a
    D'.IsEmbedding ∧ D'.vertex 17 ≠ loops.vertex 17 ∧
    D'.germ (⟨0, by decide⟩, false) =
      loops.cutPort ρ (⟨0, by decide⟩, false) - a ∧
    D'.germ (⟨0, by decide⟩, true) = loops.cutPort ρ (⟨0, by decide⟩, true) - a ∧
    loops.cutPort ρ (⟨0, by decide⟩, false) ≠ loops.cutPort ρ (⟨0, by decide⟩, true) := by
  obtain ⟨ρ, hρ, hmove⟩ := loops_embedding.exists_vertex_relocation_radius 17 (by decide)
  obtain ⟨hD', hg, _, _⟩ := hmove _ (offset_mem (z := loops.vertex 17) hρ)
  refine ⟨ρ, hρ, hD', ?_, hg (⟨0, by decide⟩, false) (by decide),
    hg (⟨0, by decide⟩, true) (by decide), ?_⟩
  · simpa only [relocateVertex, Function.update_self] using
      offset_ne (z := loops.vertex 17) hρ
  · intro h
    have hd := loops_embedding.cutPort_injective hρ (⟨0, by decide⟩, false)
      (⟨0, by decide⟩, true) (by decide) h
    exact Bool.false_ne_true (congrArg Prod.snd hd)

-- Moving the isolate leaves the entire unrelated loop component LITERALLY unchanged.
example : ∃ ρ > 0,
    let a := loops.vertex 42 + (ρ / 4 : ℝ)
    (loops.relocateVertex 42 ρ a).IsEmbedding ∧
      ∀ e, (loops.relocateVertex 42 ρ a).route e = loops.route e := by
  obtain ⟨ρ, hρ, hmove⟩ := loops_embedding.exists_vertex_relocation_radius 42 (by decide)
  refine ⟨ρ, hρ, (hmove _ (offset_mem hρ)).1, ?_⟩
  intro e
  have hends : Dart.vertex (e, false) ≠ 42 ∧ Dart.vertex (e, true) ≠ 42 := by
    fin_cases e <;> decide
  simp only [relocateVertex, ite_eq_left hends]

-- A separate genuine nonloop parallel example obtains its embedding from a checked
-- numerical certificate, before any geometric relocation is invoked.
private def parallelGraph : Graph := ⟨[4, 9], [(4, 9), (4, 9)]⟩
private def parallelCertificate : RotationCertificate := ⟨[2, 3, 0, 1]⟩
private noncomputable def parallelRotation : RotationSystem parallelGraph :=
  RotationCertificate.decode parallelGraph parallelCertificate (by decide)

example : ∃ (D : PolygonalDrawing parallelGraph) (ρ : ℝ), 0 < ρ ∧
    D.IsEmbedding ∧
    (D.relocateVertex 4 ρ (D.vertex 4 + (ρ / 4 : ℝ))).IsEmbedding ∧
    (D.relocateVertex 4 ρ (D.vertex 4 + (ρ / 4 : ℝ))).Realizes parallelRotation := by
  have hr : parallelRotation.NumericalGenusZero :=
    (RotationCertificate.verifyEuler_eq_true_iff
      (G := parallelGraph) (c := parallelCertificate) (by decide)).mp (by decide)
  obtain ⟨D, hD, hR⟩ := parallelRotation.exists_polygonalDrawing (by decide) hr
  obtain ⟨ρ, hρ, hmove⟩ := hD.exists_vertex_relocation_radius 4 (by decide)
  obtain ⟨hD', _, _, horder⟩ := hmove _ (offset_mem hρ)
  exact ⟨D, ρ, hρ, hD, hD', realizes_transport hD' hR horder⟩

-- The inactive leaf end of a single straight edge really shortens. No literal-vector
-- preservation is asserted merely because the name of that endpoint stays fixed.
example :
    let D := PolygonalDrawing.star 1
    (D.relocateVertex 1 (1 / 8) 0).germ (⟨0, by decide⟩, false) ≠
      D.germ (⟨0, by decide⟩, false) := by
  dsimp only
  let D := PolygonalDrawing.star 1
  let t : ℝ := (1 / 8) / ‖D.germ (⟨0, by decide⟩, true)‖
  have ht : 0 < t := div_pos (by norm_num)
    (norm_pos_iff.mpr ((PolygonalDrawing.star_isEmbedding 1).germ_ne_zero (⟨0, by decide⟩, true)))
  have hg : (D.relocateVertex 1 (1 / 8) 0).germ (⟨0, by decide⟩, false) =
      (1 - t) • D.germ (⟨0, by decide⟩, false) := by
    change (((D.outsideRoute 1 (1 / 8) ⟨0, by decide⟩).append 0).germ false) = _
    rw [Route.germ_append]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [outsideRoute, Route.germ_cutEnds]
    simp only [restrictionTime, Route.cutUpper, Route.cutLower, Route.endSegment]
    norm_num [D, PolygonalDrawing.star, PolygonalDrawing.germ, Route.line,
      Route.segments, Dart.vertex, Graph.edgeEndpoint, starGraph, t]
  intro h
  rw [hg] at h
  have him := congrArg Complex.im h
  dsimp only [D, PolygonalDrawing.germ, PolygonalDrawing.star, Route.germ, Route.line,
    Route.start, Route.finish, Route.segments] at him
  norm_num [Complex.smul_im, smul_eq_mul] at him
  linarith

-- A boundary target equal to its own cut port gives a ZERO actual outgoing spoke.
-- Thus the open-ball conclusion cannot be changed to a closed-ball conclusion.
example (ρ : ℝ) (hρ : 0 < ρ) :
    let D := PolygonalDrawing.star 1
    let a := D.cutPort ρ (⟨0, by decide⟩, true)
    a ∈ Metric.sphere (D.vertex 1) ρ ∧ ¬(D.relocateVertex 1 ρ a).IsEmbedding := by
  let D := PolygonalDrawing.star 1
  let a := D.cutPort ρ (⟨0, by decide⟩, true)
  have hg : (D.relocateVertex 1 ρ a).germ (⟨0, by decide⟩, true) = 0 := by
    change ((D.outsideRoute 1 ρ ⟨0, by decide⟩).append a).germ true = 0
    rw [Route.germ_append]
    simp only [↓reduceIte]
    have hp := D.endpoint_outsideRoute 1 ρ ⟨0, by decide⟩ true
    change (D.outsideRoute 1 ρ ⟨0, by decide⟩).finish = _ at hp
    norm_num [Dart.vertex, Graph.edgeEndpoint, starGraph] at hp
    rw [hp, sub_self]
  refine ⟨?_, fun hD' => hD'.germ_ne_zero (⟨0, by decide⟩, true) hg⟩
  rw [Metric.mem_sphere]
  exact (PolygonalDrawing.star_isEmbedding 1).dist_cutPort hρ.le (⟨0, by decide⟩, true)

open Graph.RotationRecognition

-- This is an ordinary consumer, not a new public recognition wrapper. The target
-- must lie in the internally chosen local ball and no frozen edge may be incident.
private theorem local_query {I : FixedRotationInput} (hI : Valid I)
    (D : PolygonalDrawing (subdivisionGraph I)) (hD : D.IsEmbedding)
    (v : ℕ) (hv : v ∈ (subdivisionGraph I).vertices)
    (hother : ∀ w ∈ (subdivisionGraph I).vertices, w ≠ v →
      D.vertex w = (referenceDrawing I).vertex w)
    (haway : ∀ e : Fin (subdivisionGraph I).edges.length,
      ((subdivide I)[e.val]'(by
        simpa only [subdivisionGraph, List.length_map] using e.isLt)).frozen = true →
        Dart.vertex (e, false) ≠ v ∧ Dart.vertex (e, true) ≠ v)
    (hkeep : ∀ e : Fin (subdivisionGraph I).edges.length,
      ((subdivide I)[e.val]'(by
        simpa only [subdivisionGraph, List.length_map] using e.isLt)).frozen = true →
        D.route e = (referenceDrawing I).route e)
    (r : RotationSystem (subdivisionGraph I)) (hR : D.Realizes r) :
    ∃ ρ > 0, (referenceDrawing I).vertex v ∈ Metric.ball (D.vertex v) ρ →
      query I = true ∧ ∃ D' : PolygonalDrawing (subdivisionGraph I),
        D'.IsEmbedding ∧ D'.Realizes r ∧ ∀ w ∈ (subdivisionGraph I).vertices,
          D'.vertex w = (referenceDrawing I).vertex w := by
  obtain ⟨ρ, hρ, hmove⟩ := hD.exists_vertex_relocation_radius v hv
  refine ⟨ρ, hρ, fun htarget => ?_⟩
  let D' := D.relocateVertex v ρ ((referenceDrawing I).vertex v)
  obtain ⟨hD', _, _, horder⟩ := hmove _ htarget
  have hV : ∀ w ∈ (subdivisionGraph I).vertices,
      D'.vertex w = (referenceDrawing I).vertex w := by
    intro w hwmem
    by_cases hw : w = v
    · subst w
      simp only [D', relocateVertex, Function.update_self]
    · simpa only [D', relocateVertex, Function.update_of_ne hw] using hother w hwmem hw
  have hF (e : Fin (subdivisionGraph I).edges.length)
      (he : ((subdivide I)[e.val]'(by
        simpa only [subdivisionGraph, List.length_map] using e.isLt)).frozen = true) :
      D'.route e = (referenceDrawing I).route e := by
    simp only [D', relocateVertex, ite_eq_left (haway e he)]
    exact hkeep e he
  have hquery := query_eq_true_of_positioned_frozen_embedding hI D' hD'
    hV hF
  exact ⟨hquery, D', hD', realizes_transport hD' hR horder, hV⟩

-- A satisfying degenerate local-necessity application: the target equals the old point,
-- hence lies in EVERY internally selected positive ball. Its premise is not impossible.
private def pointInput : FixedRotationInput := ⟨⟨[0], []⟩, [none]⟩

example : query pointInput = true := by
  have hI : Valid pointInput := (validate_eq_true_iff _).mp (by decide)
  let D : PolygonalDrawing (subdivisionGraph pointInput) := PolygonalDrawing.points [0]
  have hD : D.IsEmbedding := PolygonalDrawing.points_isEmbedding [0]
  obtain ⟨ρ, hρ, hcall⟩ := local_query hI D hD 0 (by decide)
    (by
      intro w hw hne
      have hw0 : w = 0 := by simpa [subdivisionGraph, subdivisionSize, pointInput] using hw
      exact False.elim (hne hw0))
    (by intro e; exact Fin.elim0 e) (by intro e; exact Fin.elim0 e)
    hD.rotation hD.realizes_rotation
  apply (hcall ?_).1
  have hmem : D.vertex 0 ∈ Metric.ball (D.vertex 0) ρ := Metric.mem_ball_self hρ
  convert hmem using 1
  norm_num [D, pointInput, referenceDrawing, referencePoint, referenceOrder, centerBlocks,
      PolygonalDrawing.points, parabolaPoint, Complex.norm_def, Complex.ext_iff]

end CslibFrontierTests.PolygonalVertexRelocation

/-!
Ordinary MODULE clients of actual single-vertex transport. The star target2+2I aligns with
an intervening leaf, obstructing a single directly aligned horizontal chart. Another client
places a leaf on an OLD nonincident edge interior; only the new route must avoid it. The
bouquet has two indexed loops and one declared name. Coheight isolates and an occupied-target
negative separate the input premises. No internally chosen intermediate point or width is
assigned numerical coordinates.
-/


namespace CslibFrontierTests.PolygonalVertexTransport

open Cslib Polygonal Cslib.Complexity Graph RotationSystem
open Graph.PolygonalDrawing

/-- A public twenty-valent star moves to a genuinely obstructed direct direction. -/
theorem star_twenty_arbitrary_target : ∃ E : PolygonalDrawing (starGraph 20),
    E.IsEmbedding ∧ E.vertex 20 = (2 + 2 * Complex.I) ∧
    (∀ w < 20, E.vertex w = (PolygonalDrawing.star 20).vertex w) ∧
    E.Realizes (PolygonalDrawing.star_isEmbedding 20).rotation ∧
    (∀ e, (E.route e).segments ≤ 25) := by
  let D := PolygonalDrawing.star 20
  have hD := PolygonalDrawing.star_isEmbedding 20
  have htarget : ∀ w ∈ (starGraph 20).vertices, w ≠ 20 →
      (2 + 2 * Complex.I : ℂ) ≠ D.vertex w := by
    intro w _ hw he
    have hi := congrArg Complex.im he
    norm_num [D, PolygonalDrawing.star, starPoint, hw] at hi
  obtain ⟨E, hE, hv, _, ho, hc, _⟩ := hD.exists_single_vertex_transport
    (by decide) 20 (by decide) _ htarget
  refine ⟨E, hE, ?_, ?_, ?_, ?_⟩
  · simpa only [ite_true] using hv 20 (by decide)
  · intro w hw
    have hw' : w ∈ (starGraph 20).vertices := by simp [starGraph]; omega
    simpa only [ite_eq_right (Nat.ne_of_lt hw)] using hv w hw'
  · refine ⟨hE.germ_ne_zero, hE.directions_injective, ?_⟩
    intro x y z hxy hyz hne hne' hne''
    exact (ho x y z hxy hyz hne hne' hne'').trans
      (hD.realizes_rotation.clockwise x y z hxy hyz hne hne' hne'')
  · intro e
    simpa only [D, PolygonalDrawing.star, Route.line, Route.segments] using hc e

-- If the direct target becomes horizontal, the intermediate leaf is coheight too.
example (u : ℂ) (hu : (u * (2 + 2 * Complex.I)).im = 0) :
    (u * (PolygonalDrawing.star 20).vertex 0).im =
      (u * (PolygonalDrawing.star 20).vertex 20).im := by
  norm_num [PolygonalDrawing.star, starPoint, Complex.mul_im] at hu ⊢
  linarith

-- A target on an OLD nonincident route is admitted; that route changes under ambient transport.
example : ∃ E : PolygonalDrawing (starGraph 3), E.IsEmbedding ∧
    E.vertex 0 = (⟨1, 1 / 2⟩ : ℂ) ∧
    (⟨1, 1 / 2⟩ : ℂ) ∈ ((PolygonalDrawing.star 3).route ⟨1, by decide⟩).support ∧
    (⟨1, 1 / 2⟩ : ℂ) ∉ (E.route ⟨1, by decide⟩).support := by
  have hq : ∀ w ∈ (starGraph 3).vertices, w ≠ 0 →
      (⟨1, 1 / 2⟩ : ℂ) ≠ (PolygonalDrawing.star 3).vertex w := by
    intro w _ _ he
    have hi := congrArg Complex.im he
    by_cases hw : w = 3 <;> norm_num [PolygonalDrawing.star, starPoint, hw] at hi
  obtain ⟨E, hE, hv, _, _, _, _⟩ :=
    (PolygonalDrawing.star_isEmbedding 3).exists_single_vertex_transport
      (by decide) 0 (by decide) _ hq
  have hv0 : E.vertex 0 = (⟨1, 1 / 2⟩ : ℂ) := by
    simpa only [ite_true] using hv 0 (by decide)
  refine ⟨E, hE, hv0, ?_, ?_⟩
  · change (⟨1, 1 / 2⟩ : ℂ) ∈
      (Route.line (⟨((1 : ℕ) : ℝ) + 1, 1⟩ : ℂ) 0).support
    apply (Route.mem_support_iff _ _).mpr
    refine ⟨0, 1 / 2, by constructor <;> norm_num, ?_⟩
    rw [Route.eval_line]
    apply Complex.ext <;> norm_num [AffineMap.lineMap_apply_module', Complex.smul_re,
      Complex.smul_im]
  · intro hz
    obtain ⟨i, t, ht, he⟩ := (Route.mem_support_iff _ _).mp hz
    obtain ⟨b, _, hb⟩ := hE.vertex_contacts ⟨1, by decide⟩ i t ht 0 (by decide)
      (he.trans hv0.symm)
    cases b <;> norm_num [Dart.vertex, Graph.edgeEndpoint, starGraph] at hb

private def loopGraph : Graph := ⟨[7], [(7, 7), (7, 7)]⟩
private def loopCertificate : RotationCertificate := ⟨[1, 2, 3, 0]⟩
private noncomputable def loopRotation : RotationSystem loopGraph :=
  RotationCertificate.decode loopGraph loopCertificate (by decide)

private noncomputable def loops : PolygonalDrawing loopGraph :=
  PolygonalDrawing.bouquet loopRotation (by decide)

private theorem loops_embedding : loops.IsEmbedding := by
  have hgenus : loopRotation.NumericalGenusZero :=
    (RotationCertificate.verifyEuler_eq_true_iff
      (G := loopGraph) (c := loopCertificate) (by decide)).mp (by decide)
  exact PolygonalDrawing.bouquet_isEmbedding loopRotation (by decide) hgenus (by decide)

-- A real finite certificate supplies the starting bouquet, not an assumed loop embedding.
example : ∃ (D E : PolygonalDrawing loopGraph), D.IsEmbedding ∧ E.IsEmbedding ∧
    E.vertex 7 = D.vertex 7 + Complex.I ∧
    (∀ a : Dart loopGraph, ∃ c : ℝ, 0 < c ∧ E.germ a = c • D.germ a) ∧
    E.Realizes loopRotation := by
  let D := loops
  have hD : D.IsEmbedding := loops_embedding
  have hR : D.Realizes loopRotation := PolygonalDrawing.bouquet_realizes loopRotation (by decide)
  have hq : ∀ w ∈ loopGraph.vertices, w ≠ 7 → D.vertex 7 + Complex.I ≠ D.vertex w := by
    intro w hw hn
    simp only [loopGraph, List.mem_singleton] at hw
    exact (hn hw).elim
  obtain ⟨E, hE, hv, hg, ho, _, _⟩ := hD.exists_single_vertex_transport
    (by decide) 7 (by decide) _ hq
  refine ⟨D, E, hD, hE, ?_, hg, ?_⟩
  · simpa only [ite_true] using hv 7 (by decide)
  · refine ⟨hE.germ_ne_zero, hE.directions_injective, ?_⟩
    intro x y z hxy hyz hne hne' hne''
    exact (ho x y z hxy hyz hne hne' hne'').trans
      (hR.clockwise x y z hxy hyz hne hne' hne'')

-- The actual closed bouquet selects the literal original when its target is unchanged.
example : ∃ E : PolygonalDrawing loopGraph, E.IsEmbedding ∧ E = loops := by
  have hq : ∀ w ∈ loopGraph.vertices, w ≠ 7 → loops.vertex 7 ≠ loops.vertex w := by
    intro w hw hne
    exact loops_embedding.vertex_ne (by decide) hw (Ne.symm hne)
  obtain ⟨E, hE, _, _, _, _, hid⟩ := loops_embedding.exists_single_vertex_transport
    (by decide) 7 (by decide) (loops.vertex 7) hq
  exact ⟨E, hE, hid rfl⟩

-- Two coheight isolates are admitted; no direction or width comes from the caller.
example : ∃ E : PolygonalDrawing ⟨[7, 8], []⟩, E.IsEmbedding ∧
    E.vertex 7 = (8 + Complex.I) ∧ E.vertex 8 = (8 : ℂ) := by
  have hq : ∀ w ∈ ([7, 8] : List ℕ), w ≠ 7 →
      (8 + Complex.I : ℂ) ≠ (PolygonalDrawing.points [7, 8]).vertex w := by
    intro w _ _ he
    have hi := congrArg Complex.im he
    norm_num [PolygonalDrawing.points] at hi
  obtain ⟨E, hE, hv, _, _, _, _⟩ :=
    (PolygonalDrawing.points_isEmbedding [7, 8]).exists_single_vertex_transport
      (by simp [Graph.incidenceVertices]) 7 (by simp) _ hq
  refine ⟨E, hE, ?_, ?_⟩
  · simpa only [ite_true] using hv 7 (by simp)
  · have h := hv 8 (by simp)
    norm_num [PolygonalDrawing.points] at h
    exact h

-- Occupying the other CURRENT declared vertex is mathematically impossible while fixing it.
example : ¬∃ E : PolygonalDrawing ⟨[7, 8], []⟩,
    E.IsEmbedding ∧ E.vertex 7 = (8 : ℂ) ∧ E.vertex 8 = (8 : ℂ) := by
  rintro ⟨E, hE, h7, h8⟩
  have hn : (7 : ℕ) = 8 := hE.vertices_injective (by simp) (by simp) (h7.trans h8.symm)
  norm_num at hn

private def triangle : Route := ((Route.line 0 1).append Complex.I).append 0

-- A closed route retains both outgoing tags; the linear chart law is genuinely ALL-real.
example (u : ℂ) :
    (Route.mulComplex u triangle).germ false = u ∧
    (Route.mulComplex u triangle).germ true = u * Complex.I ∧
    ∀ (i : Fin triangle.segments) (t : ℝ),
      (Route.mulComplex u triangle).eval i t = u * triangle.eval i t := by
  refine ⟨?_, ?_, fun i t => Route.eval_mulComplex u triangle i t⟩
  · rw [Route.germ_mulComplex]
    simp only [triangle,Route.germ_append,Bool.false_eq_true,↓reduceIte]
    have h : (Route.line 0 1).germ false = 1 := by
      change (1 : ℂ) - 0 = 1
      exact sub_zero 1
    rw [h,mul_one]
  · rw [Route.germ_mulComplex]
    simp only [triangle,Route.germ_append,↓reduceIte]
    have h : ((Route.line 0 1).append Complex.I).finish = Complex.I :=
      Route.endpoint_append _ _ true
    rw [h,sub_zero]

-- The nonzero factor is necessary for simplicity, not for the total constructor/support law.
example : ¬(Route.mulComplex 0 (Route.line 0 1)).IsSimple := by
  intro hp
  exact hp.segment_ne 0 (by simp [Route.mulComplex, Route.line])

-- Conjugation is not the inverse of a similarity of nonunit norm.
example : starRingEnd ℂ (2 : ℂ) * ((2 : ℂ) * 1) ≠ (1 : ℂ) := by
  rw [map_ofNat]
  norm_num

end CslibFrontierTests.PolygonalVertexTransport

/-! Ordinary module clients read the rotation from actual geometry, without a supplied
realization. They check a degree-thirteen star's literal clockwise triple and reject its
reflection, and include empty graphs and sparse duplicate isolated declarations. -/

namespace CslibFrontierTests.PolygonalInducedRotation

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Polygonal RotationSystem

/-- Center-end darts of the degree-thirteen regression star. -/
private abbrev port (i : Fin 13) : Dart (starGraph 13) := starDartEquiv 13 (i, true)

private theorem star_clockwise :
    sbtw ((PolygonalDrawing.star 13).direction (port 2))
      ((PolygonalDrawing.star 13).direction (port 1))
      ((PolygonalDrawing.star 13).direction (port 0)) := by
  have hdir (i : Fin 13) : (PolygonalDrawing.star 13).direction (port i) =
      ((⟨(i.val : ℝ) + 1, 1⟩ : ℂ).arg : Real.Angle) := by
    change (((Route.line ⟨(i.val : ℝ) + 1, 1⟩ 0).germ true).arg : Real.Angle) = _
    simp only [Route.germ_line, ↓reduceIte, sub_zero]
  rw [hdir, hdir, hdir]
  convert clockwise_ports (a := 1) (b := 2) (c := 3)
    (by norm_num) (by norm_num) (by norm_num) using 1 <;>
    norm_num

-- The interval is derived from the drawing's rays, rather than a supplied star rotation.
example : port 1 ∈ (PolygonalDrawing.star_isEmbedding 13).rotation.rotationInterval
    (port 0) (port 2) := by
  exact ((PolygonalDrawing.star_isEmbedding 13).realizes_rotation.clockwise
    (port 0) (port 1) (port 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).mp star_clockwise

-- Round disk contacts realize the same nonvacuous clockwise triple at the center.
example : ∃ (D : (starGraph 13).ContinuousDrawing) (cuts : D.DiskCuts),
    D.IsEmbedding ∧ sbtw (cuts.direction (port 2)) (cuts.direction (port 1))
      (cuts.direction (port 0)) := by
  let hP := PolygonalDrawing.star_isEmbedding 13
  have hdecl := starGraph_endpoints_declared 13
  have hr := hP.numericalGenusZero hdecl hP.realizes_rotation
  obtain ⟨D, hD, cuts, hclock⟩ :=
    (hP.rotation.numericalGenusZero_iff_exists_continuous_diskCuts hdecl).mp hr
  have hvertices₁ : (port 0).vertex = (port 1).vertex := by decide +kernel
  have hvertices₂ : (port 1).vertex = (port 2).vertex := by decide +kernel
  have h₀₁ : port 0 ≠ port 1 := by decide +kernel
  have h₁₂ : port 1 ≠ port 2 := by decide +kernel
  have h₀₂ : port 0 ≠ port 2 := by decide +kernel
  have hinterval := (hP.realizes_rotation.clockwise _ _ _ hvertices₁ hvertices₂ h₀₁ h₁₂ h₀₂).mp
    star_clockwise
  exact ⟨D, cuts, hD, (hclock _ _ _ hvertices₁ hvertices₂ h₀₁ h₁₂ h₀₂).mpr hinterval⟩

-- At a high-degree center, the reversed turn appears in the reflected embedding.
example : let incoming := starDartEquiv 13 (0, false)
    let outgoing := port 12
    ∃ (D : (starGraph 13).ContinuousDrawing) (cuts : D.DiskCuts),
      D.IsEmbedding ∧ D.reflect.IsEmbedding ∧
      cuts.IsCounterclockwiseTurn incoming outgoing ∧
      cuts.reflect.IsCounterclockwiseTurn outgoing.reverse incoming.reverse ∧
      ¬ cuts.IsCounterclockwiseTurn outgoing.reverse incoming.reverse := by
  dsimp only
  have hG := starGraph_endpoints_declared 13
  obtain ⟨D, hD, cuts, hR⟩ :=
    ((starRotation 13).numericalGenusZero_iff_exists_continuous_diskCuts hG).mp
      (numericalGenusZero_starRotation 13)
  have hturn := (cuts.faceNext_eq_iff_counterclockwiseTurn hR _ _).mp
    (faceNext_starDartEquiv (n := 13) 0 false)
  refine ⟨D, cuts, hD, hD.reflect, hturn, (cuts.reflect_turn_reverse_iff _ _).mpr hturn, ?_⟩
  intro h
  have he := (cuts.faceNext_eq_iff_counterclockwiseTurn hR _ _).mpr h
  rw [reverse_starDartEquiv, faceNext_starDartEquiv, reverse_starDartEquiv] at he
  exact (by decide : (11 : Fin 13) ≠ 0)
    (congrArg Prod.fst ((starDartEquiv 13).injective he))

-- For the same three distinct ports, the cyclic order agrees across small cuts.
example :
    let D := (PolygonalDrawing.star 13).toContinuousDrawing
    ∃ (ε : ℝ) (P : D.DiskCuts), 0 < ε ∧
      (∀ v ∈ (starGraph 13).vertices, P.radius v < ε) ∧
      ∀ Q : D.DiskCuts, (∀ v ∈ (starGraph 13).vertices, Q.radius v < ε) →
        (sbtw (P.direction (port 2)) (P.direction (port 1)) (P.direction (port 0)) ↔
          sbtw (Q.direction (port 2)) (Q.direction (port 1)) (Q.direction (port 0))) := by
  let hD := (PolygonalDrawing.star_isEmbedding 13).toContinuousDrawing
  obtain ⟨ε, r, hε, _, ⟨P, hP⟩, hclock⟩ :=
    hD.exists_stable_diskCuts_rotation (starGraph_endpoints_declared 13)
  refine ⟨ε, P, hε, hP, fun Q hQ => ?_⟩
  have horder (K : (PolygonalDrawing.star 13).toContinuousDrawing.DiskCuts)
      (hK : ∀ v ∈ (starGraph 13).vertices, K.radius v < ε) :=
    hclock K hK (port 0) (port 1) (port 2) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (horder P hP).trans (horder Q hQ).symm

-- A genuine drawing alone now suffices for the numerical existence conclusion.
example : ∃ r : RotationSystem (starGraph 13), r.NumericalGenusZero :=
  (exists_numericalGenusZero_iff_exists_polygonalDrawing
    (starGraph_endpoints_declared 13)).mpr
      ⟨PolygonalDrawing.star 13, PolygonalDrawing.star_isEmbedding 13⟩

example : ∃ r : RotationSystem ⟨[], []⟩, r.NumericalGenusZero :=
  (exists_numericalGenusZero_iff_exists_polygonalDrawing (by decide)).mpr
    ⟨PolygonalDrawing.points [], PolygonalDrawing.points_isEmbedding []⟩

example : ∃ r : RotationSystem ⟨[7, 2 ^ 250, 7], []⟩, r.NumericalGenusZero :=
  (exists_numericalGenusZero_iff_exists_polygonalDrawing (by decide)).mpr
    ⟨PolygonalDrawing.points [7, 2 ^ 250, 7],
      PolygonalDrawing.points_isEmbedding [7, 2 ^ 250, 7]⟩

end CslibFrontierTests.PolygonalInducedRotation

/-! Opposite sides of an embedded segment give distinct local complement components. -/

namespace CslibFrontierTests.PolygonalSegmentSides

open Cslib.Complexity Cslib.Complexity.Graph Set

/-- The only segment of the one-edge star. -/
private abbrev edge : (PolygonalDrawing.star 1).SegmentIndex :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

example (face : Set ℂ) : ¬(PolygonalDrawing.star 1).IsSegmentSideComponent edge 0 face :=
  fun h => h.1 rfl

example :
    let D := PolygonalDrawing.star 1
    let z := (D.route edge.1).eval edge.2 (1 / 2)
    ∃ ε > 0, let N := Metric.ball z ε \ D.support
      ∃ p ∈ N, ∃ q ∈ N, connectedComponentIn N p ≠ connectedComponentIn N q := by
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨R, hR, hcomponents⟩ :=
    (PolygonalDrawing.star_isEmbedding 1).exists_segment_ball_component_eq edge ht
  obtain ⟨⟨p, hp, hpSide⟩, ⟨q, hq, hqSide⟩, hlocal⟩ := hcomponents R ⟨hR, le_rfl⟩
  refine ⟨R, hR, p, hp, q, hq, fun he => ?_⟩
  have hm := mem_connectedComponentIn hp
  rw [he, hlocal q hq] at hm
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hpSide.le hqSide.le)) hm.2

end CslibFrontierTests.PolygonalSegmentSides

/-! # Prescribed vertex placement clients -/

namespace CslibFrontierTests.PolygonalVertexPlacement

open Cslib.Complexity Graph RotationSystem PolygonalDrawing

-- Every target is occupied. In particular the center and its leaves cannot be placed
-- by moving any one vertex directly to its target first.
example : ∃ E : PolygonalDrawing (starGraph 3), E.IsEmbedding ∧
    E.vertex 0 = (PolygonalDrawing.star 3).vertex 1 ∧
    E.vertex 1 = (PolygonalDrawing.star 3).vertex 2 ∧
    E.vertex 2 = (PolygonalDrawing.star 3).vertex 3 ∧
    E.vertex 3 = (PolygonalDrawing.star 3).vertex 0 ∧
    (∀ a : Dart (starGraph 3), E.direction a = (PolygonalDrawing.star 3).direction a) := by
  let D := PolygonalDrawing.star 3
  let q (v : ℕ) := D.vertex ((v + 1) % 4)
  have hD := star_isEmbedding 3
  have hnames (v : ℕ) : v ∈ (starGraph 3).vertices ↔ v < 4 := by
    simp [starGraph]
  have hq : Set.InjOn q {v | v ∈ (starGraph 3).vertices} := by
    intro v hv w hw he
    have hmod : (v + 1) % 4 = (w + 1) % 4 := hD.vertices_injective
      ((hnames _).mpr (Nat.mod_lt _ (by decide)))
      ((hnames _).mpr (Nat.mod_lt _ (by decide))) he
    have hv' := (hnames v).mp hv
    have hw' := (hnames w).mp hw
    omega
  obtain ⟨E, hE, hpos, _, hdir, _, _⟩ := hD.exists_vertex_placement (by decide) q hq
  exact ⟨E, hE, hpos 0 (by decide), hpos 1 (by decide), hpos 2 (by decide),
    hpos 3 (by decide), hdir⟩

example : ∃ E : PolygonalDrawing (starGraph 3),
    E.IsEmbedding ∧ E = PolygonalDrawing.star 3 := by
  have hD := star_isEmbedding 3
  obtain ⟨E, hE, _, _, _, _, hid⟩ :=
    hD.exists_vertex_placement (by decide) _ hD.vertices_injective
  exact ⟨E, hE, hid (fun _ _ => rfl)⟩

end CslibFrontierTests.PolygonalVertexPlacement
