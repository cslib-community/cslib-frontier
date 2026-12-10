/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Restriction
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SplitOrder
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SquareMove
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Star
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Bouquet
import CslibFrontier.Foundations.Geometry.Polygonal.Join
import CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitFan
import CslibFrontier.Foundations.Geometry.Polygonal.Segment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
Actual real-parameter cuts, round-boundary fans spanning more than a semicircle before
moving their center, and restrictions of genuine star and bouquet embeddings. These are
local geometry tests, not nonloop restoration or general forward-realization instances.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PolygonalRestriction

open Cslib Cslib.Polygonal Cslib.Complexity Cslib.Complexity.Graph

-- Independent unequal cuts on the same one-segment edge retain [2, 15/2].
example : ((Route.line 0 10).cutEnds (1 / 5) (1 / 4)).IsSimple :=
  (Route.isSimple_line (by norm_num)).cutEnds (by norm_num) (by norm_num) (by norm_num)

example (u : ℝ) : ((Route.line 0 10).cutEnds (1 / 5) (1 / 4)).eval 0 u =
    ((2 + (11 / 2 : ℝ) * u : ℝ) : ℂ) := by
  calc
    _ = (Route.line 0 10).eval 0 ((Route.line 0 10).cutTime (1 / 5) (1 / 4) 0 u) :=
      Route.eval_cutEnds (Route.line 0 10) (1 / 5) (1 / 4) 0 u
    _ = _ := by
      rw [Route.eval_line]
      apply Complex.ext <;>
        norm_num [Route.cutTime, Route.cutLower, Route.cutUpper, Route.line, Route.segments,
          AffineMap.lineMap_apply_module, Complex.smul_re, Complex.smul_im]; ring

-- A one-end cut leaves the other endpoint exactly unchanged.
example : ((Route.line 0 10).cutEnds (1 / 5) 0).endpoint true = 10 := by
  rw [Route.endpoint_cutEnds]
  norm_num [Route.eval_line, Route.endTime]

-- Cutting a genuine high-degree nonloop star supplies its own exterior separation.
example (n : ℕ) : ∃ ρ > 0, ∀ e, ((PolygonalDrawing.star n).outsideRoute n ρ e).IsSimple := by
  obtain ⟨ρ, hρ, _, hsimple, _⟩ := (PolygonalDrawing.star_isEmbedding n).exists_restriction n
    (by simp [RotationSystem.starGraph])
  exact ⟨ρ, hρ, hsimple⟩

private abbrev big : ℕ := 2 ^ 250

private abbrev listed : Graph :=
  ⟨[big, 7, big, 12, 12], [(big, big), (big, big), (7, 7)]⟩

private def certificate : Graph.RotationCertificate := ⟨[1, 2, 3, 0, 5, 4]⟩

private noncomputable def rotation : RotationSystem listed :=
  Graph.RotationCertificate.decode listed certificate (by decide +kernel)

private theorem genus : rotation.NumericalGenusZero :=
  (Graph.RotationCertificate.verifyEuler_eq_true_iff (G := listed) (c := certificate)
    (by decide +kernel)).mp (by decide +kernel)

private noncomputable def drawing : PolygonalDrawing listed :=
  PolygonalDrawing.bouquet rotation (by decide +kernel)

private theorem embedded : drawing.IsEmbedding :=
  PolygonalDrawing.bouquet_isEmbedding rotation (by decide +kernel) genus (by decide +kernel)

private theorem realized : drawing.Realizes rotation :=
  PolygonalDrawing.bouquet_realizes rotation (by decide +kernel)

-- Both ends of a genuine closed route are cut separately into distinct boundary ports.
-- Sparse names, duplicate declarations, a second loop, and a disconnected isolate remain.
example : ∃ ρ > 0, (drawing.outsideRoute big ρ 0).IsSimple ∧
    (drawing.outsideRoute big ρ 0).start ≠ (drawing.outsideRoute big ρ 0).finish := by
  obtain ⟨ρ, hρ, _, hs, _⟩ := embedded.exists_restriction big (by simp)
  refine ⟨ρ, hρ, hs 0, ?_⟩
  -- stated for a variable route, so that the kernel does not evaluate `drawing`
  have hstart (p : Route) : p.start = p.endpoint false := rfl
  have hfinish (p : Route) : p.finish = p.endpoint true := rfl
  rw [hstart, hfinish, PolygonalDrawing.endpoint_outsideRoute,
    PolygonalDrawing.endpoint_outsideRoute]
  have hv0 : Dart.vertex (G := listed) (0, false) = big := rfl
  have hv1 : Dart.vertex (G := listed) (0, true) = big := rfl
  rw [ite_eq_left hv0, ite_eq_left hv1]
  intro heq
  have hd := embedded.cutPort_injective hρ (0, false) (0, true) (hv0.trans hv1.symm) heq
  exact Bool.false_ne_true (congrArg Prod.snd hd)

-- The nullary star also admits a restriction radius with no invented edge ends.
example : ∃ ρ > 0, ∀ e, ((PolygonalDrawing.star 0).outsideRoute 0 ρ e).IsSimple := by
  obtain ⟨ρ, hρ, _, hs, _⟩ := (PolygonalDrawing.star_isEmbedding 0).exists_restriction 0
    (by decide)
  exact ⟨ρ, hρ, hs⟩

example : ∃ ρ > 0, drawing.vertex big ∉ Metric.closedBall (drawing.vertex 12) ρ := by
  obtain ⟨ρ, hρ, hvertices, _⟩ := embedded.exists_restriction 12 (by simp)
  refine ⟨ρ, hρ, fun hz => ?_⟩
  have h := hvertices big (by simp) hz
  have hne : big ≠ 12 := by decide +kernel
  exact hne h

-- A genuinely moved center retains the supplied literal clockwise order of old ports.
example : ∃ ρ > 0,
    let x := drawing.vertex big + ((ρ / 2 : ℝ) : ℂ)
    sbtw ((drawing.cutPort ρ (1, false) - x).arg : Real.Angle)
      ((drawing.cutPort ρ (0, true) - x).arg : Real.Angle)
      ((drawing.cutPort ρ (0, false) - x).arg : Real.Angle) := by
  obtain ⟨ρ, hρ, _⟩ := embedded.exists_restriction big (by simp)
  refine ⟨ρ, hρ, ?_⟩
  have hx : drawing.vertex big + ((ρ / 2 : ℝ) : ℂ) ∈ Metric.ball (drawing.vertex big) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  apply (realized.cutPort_clockwise big hρ hx (0, false) (0, true) (1, false)
    rfl rfl rfl (by decide) (by decide) (by decide)).mpr
  have hrot0 : rotation.rotate (0, false) = (0, true) :=
    (Dart.indexEquiv listed).injective <| Fin.ext <| by
      simpa only [Dart.indexEquiv, Equiv.coe_fn_mk, rotation] using
        (Graph.RotationCertificate.index_decode_rotate (G := listed) (c := certificate)
          (by decide +kernel) (0, false)).trans (by decide)
  have hrot1 : rotation.rotate (0, true) = (1, false) :=
    (Dart.indexEquiv listed).injective <| Fin.ext <| by
      simpa only [Dart.indexEquiv, Equiv.coe_fn_mk, rotation] using
        (Graph.RotationCertificate.index_decode_rotate (G := listed) (c := certificate)
          (by decide +kernel) (0, true)).trans (by decide)
  have hpow1 : (rotation.rotate ^ 1) (0, false) = (0, true) := by
    simpa only [pow_one] using hrot0
  have hpow2 : (rotation.rotate ^ 2) (0, false) = (1, false) := by
    rw [pow_succ, Equiv.Perm.mul_apply, hrot0, pow_one, hrot1]
  have hd : rotation.rotationDistance (0, false) (1, false) = 2 := by
    apply rotation.rotationDistance_eq _ _ (by decide +kernel) 2 hpow2
    intro k hk
    interval_cases k
    · decide
    · rw [hpow1]; decide
  rw [RotationSystem.rotationInterval, hd]
  exact Finset.mem_image.mpr ⟨0, by decide, by simpa using hpow1⟩

private def ports : Fin 3 → ℂ := ![(-5 : ℂ), (⟨3, 4⟩ : ℂ), (⟨3, -4⟩ : ℂ)]

private theorem ports_on_circle (i : Fin 3) : ports i ∈ Metric.sphere 0 5 := by
  fin_cases i <;>
    norm_num [ports, Metric.mem_sphere, dist_eq_norm, Complex.norm_def, Complex.normSq]
  all_goals exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem moved_inside : (7 / 2 : ℂ) ∈ Metric.ball 0 5 := by
  norm_num [Metric.mem_ball, dist_eq_norm, Complex.norm_def, Complex.normSq]

private theorem original_order :
    sbtw ((ports 1).arg : Real.Angle) ((ports 0).arg : Real.Angle)
      ((ports 2).arg : Real.Angle) := by
  have hneg : (ports 2).arg < 0 := Complex.arg_neg_iff.mpr (by norm_num [ports])
  have hnonneg : 0 ≤ (ports 1).arg := Complex.arg_nonneg_iff.mpr (by norm_num [ports])
  have hlt : (ports 1).arg < Real.pi := Complex.arg_lt_pi_iff.mpr (by norm_num [ports])
  have hpi : (ports 0).arg = Real.pi := Complex.arg_eq_pi_iff.mpr (by norm_num [ports])
  have hspan : (ports 0).arg - (ports 2).arg < 2 * Real.pi := by
    rw [hpi]
    linarith [Complex.neg_pi_lt_arg (ports 2)]
  exact (sbtw_angle_of_lt_of_span_lt (hneg.trans_le hnonneg) (hlt.trans_eq hpi.symm)
    hspan).cyclic_left

private theorem moved_order :
    sbtw ((ports 1 - (7 / 2 : ℂ)).arg : Real.Angle)
      ((ports 0 - (7 / 2 : ℂ)).arg : Real.Angle)
      ((ports 2 - (7 / 2 : ℂ)).arg : Real.Angle) := by
  have horder := sbtw_arg_sub_iff_of_mem_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 5))
    moved_inside (ports_on_circle 1) (ports_on_circle 0) (ports_on_circle 2)
    (by norm_num [ports, Complex.ext_iff]) (by norm_num [ports, Complex.ext_iff])
    (by norm_num [ports, Complex.ext_iff])
  apply horder.mp
  simpa using original_order


-- The three ports cover an arc greater than pi around the old center 0.
-- The moved center still yields a nonintersecting fan for every pair of distinct ports.
example (i j : Fin 3) (hij : i ≠ j) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (heq : AffineMap.lineMap (7 / 2 : ℂ) (ports i) s =
      AffineMap.lineMap (7 / 2 : ℂ) (ports j) t) : s = 0 ∧ t = 0 := by
  apply fan_contact moved_inside (ports_on_circle i) (ports_on_circle j) _ hs ht heq
  have hinj : Function.Injective ports := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals
      first
      | rfl
      | (exfalso
         have hcoords := congrArg (fun z : ℂ => (z.re, z.im)) h
         norm_num [ports, Prod.mk.injEq] at hcoords)
  exact fun h => hij (hinj h)

private def separatingCoordinate : ℂ →ᵃ[ℝ] ℝ := -Complex.reLm.toAffineMap

-- The opposite spoke and connector also avoid the whole major-arc fan.
example (i : Fin 3) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    AffineMap.lineMap (7 / 2 : ℂ) (ports i) s ≠ AffineMap.lineMap (9 / 2 : ℂ) 5 t := by
  apply split_spokes_ne separatingCoordinate (by norm_num [separatingCoordinate])
    _ (by norm_num [separatingCoordinate]) hs ht
  fin_cases i <;> norm_num [separatingCoordinate, ports]

example (i : Fin 3) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (heq : AffineMap.lineMap (7 / 2 : ℂ) (ports i) s =
      AffineMap.lineMap (7 / 2 : ℂ) (9 / 2 : ℂ) t) : s = 0 ∧ t = 0 := by
  apply split_connector_contact separatingCoordinate (by norm_num [separatingCoordinate])
    _ hs ht heq
  fin_cases i <;> norm_num [separatingCoordinate, ports]

end CslibFrontierTests.PolygonalRestriction

/-! Uniform cut ports and exact contacts of cut stubs and trimmed spokes. -/

namespace CslibFrontierTests.PolygonalUniformCut

open Cslib.Complexity.Graph Cslib.Polygonal
open Cslib.Complexity.Graph.PolygonalDrawing Cslib.Complexity.Graph.RotationSystem

private abbrev G := starGraph 2
private abbrev D : PolygonalDrawing G := PolygonalDrawing.star 2
private abbrev spoke : Fin G.edges.length := ⟨0, by decide⟩
private abbrev other : Fin G.edges.length := ⟨1, by decide⟩

example : ∃ ρ : ℝ, 0 < ρ ∧
    Disjoint (Metric.closedBall (D.vertex 0) ρ) (Metric.closedBall (D.vertex 2) ρ) ∧
    let stub (d : Dart G) := segment ℝ (D.vertex d.vertex) (D.cutPort ρ d)
    let time (d : Dart G) := ρ / ‖D.germ d‖
    let p := (D.route spoke).cutEnds (time (spoke, false)) (time (spoke, true))
    Function.Injective (D.cutPort ρ) ∧
    stub (spoke, true) ∩ stub (other, true) = {D.vertex 2} ∧
    stub (spoke, true) ∩ (D.route other).support = {D.vertex 2} ∧
    p.support ∩ Metric.closedBall (D.vertex 2) ρ = {D.cutPort ρ (spoke, true)} := by
  have hD := star_isEmbedding 2
  have hdeclared := vertex_mem (starGraph_endpoints_declared 2)
  obtain ⟨ε, hε, hcut⟩ := D.exists_uniform_restriction hD.vertex_contacts hD.vertices_injective
    hdeclared hD.germ_ne_zero
  let ρ := ε / 2
  have hρ : ρ ∈ Set.Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
  obtain ⟨hdisjoint, _, hlocal, hcontact⟩ := hcut ρ hρ
  let stub (d : Dart G) := segment ℝ (D.vertex d.vertex) (D.cutPort ρ d)
  have hc : Dart.vertex (G := G) (spoke, true) = 2 := by decide
  have hc' : Dart.vertex (G := G) (other, true) = 2 := by decide
  have hcenter (d : Dart G) (hd : d.vertex = 2) : D.vertex 2 ∈ stub d :=
    (congrArg D.vertex hd) ▸ left_mem_segment ℝ (D.vertex d.vertex) (D.cutPort ρ d)
  refine ⟨ρ, hρ.1, hdisjoint 0 (by decide) 2 (by decide) (by decide),
    D.cutPort_injective_of_disjoint_balls hρ.1 hdeclared hD.germ_ne_zero
      hD.directions_injective hdisjoint, ?_, ?_, ?_⟩
  · change stub (spoke, true) ∩ stub (other, true) = {D.vertex 2}
    ext z
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨_, hz⟩ := D.eq_vertex_of_mem_cutPort_segments hρ.1 hdeclared hD.germ_ne_zero
        hD.directions_injective hdisjoint (by decide : (spoke, true) ≠ (other, true)) ha hb
      exact Set.mem_singleton_iff.mpr (hz.trans (congrArg D.vertex hc))
    · intro hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact ⟨hcenter _ hc, hcenter _ hc'⟩
  · change stub (spoke, true) ∩ (D.route other).support = {D.vertex 2}
    ext z
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨_, _, hz⟩ := D.eq_vertex_of_mem_cutPort_segment_and_route hρ.1 (spoke, true)
        (hD.germ_ne_zero _) hD.directions_injective other (by decide)
        (hlocal _ (hdeclared _) other) ha hb
      exact Set.mem_singleton_iff.mpr (hz.trans (congrArg D.vertex hc))
    · intro hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      have hpoint : (D.route other).eval 0 1 = (D.route other).endpoint true := by
        change AffineMap.lineMap _ (0 : ℂ) (1 : ℝ) = 0
        exact AffineMap.lineMap_apply_one _ _
      rw [D.endpoint_eq, hc'] at hpoint
      exact ⟨hcenter _ hc, hpoint ▸ (D.route other).at_mem_support 0 (by simp)⟩
  let time (d : Dart G) := ρ / ‖D.germ d‖
  let p := (D.route spoke).cutEnds (time (spoke, false)) (time (spoke, true))
  change p.support ∩ Metric.closedBall (D.vertex 2) ρ = {D.cutPort ρ (spoke, true)}
  ext z
  constructor
  · rintro ⟨hz, hball⟩
    obtain ⟨i, t, htime, hpoint⟩ := (p.mem_support_iff z).mp hz
    obtain ⟨b, _, hv, he⟩ := hcontact spoke 2 (by decide) i t htime (hpoint.symm ▸ hball)
    cases b
    · exact ((by decide : Dart.vertex (G := G) (spoke, false) ≠ 2) hv).elim
    · exact Set.mem_singleton_iff.mpr (hpoint.symm.trans he)
  · intro hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    have hend : p.endpoint true = D.cutPort ρ (spoke, true) := by
      rw [Route.endpoint_cutEnds, D.cutPort_eq_eval]
      rfl
    have heval : p.eval (p.endSegment true) 1 = p.endpoint true := by
      have h := p.eval_near_end true 0
      change p.eval (p.endSegment true) (1 - 0) = p.endpoint true + (0 : ℝ) • p.germ true at h
      simpa only [sub_zero, zero_smul, add_zero] using h
    refine ⟨(heval.trans hend) ▸ p.at_mem_support (p.endSegment true) (by simp), ?_⟩
    rw [Metric.mem_closedBall, ← hc, D.dist_cutPort hρ.1.le _ (hD.germ_ne_zero _)]

end CslibFrontierTests.PolygonalUniformCut

/-!
Move one leaf of a two-edge star while keeping the other edge's whole route. The unchanged
route meets the moving route at the center, so the client also exercises the mixed contact case.
-/


namespace CslibFrontierTests.PolygonalSquareMove

open Cslib Polygonal Cslib.Complexity Graph RotationSystem

private def fixedEdge : Fin (starGraph 2).edges.length := ⟨1, by decide⟩

example :
    ∃ E : PolygonalDrawing (starGraph 2), E.IsEmbedding ∧ E.vertex 0 = ⟨9 / 8, 1⟩ ∧
      E.vertex 2 = 0 ∧ E.route fixedEdge = (PolygonalDrawing.star 2).route fixedEdge := by
  let D := PolygonalDrawing.star 2
  have hleaf : D.vertex 0 = ⟨1, 1⟩ := by
    norm_num [D, PolygonalDrawing.star, PolygonalDrawing.starPoint]
  have hcenter : D.vertex 2 = 0 := by
    simp [D, PolygonalDrawing.star, PolygonalDrawing.starPoint]
  have hmove : ‖(⟨9 / 8, 1⟩ : ℂ) - D.vertex 0‖ < (1 / 4 : ℝ) := by
    rw [hleaf]
    have hdiff : (⟨9 / 8, 1⟩ : ℂ) - ⟨1, 1⟩ = ((1 / 8 : ℝ) : ℂ) := by
      apply Complex.ext <;> norm_num
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hroute : (D.route fixedEdge).support = segment ℝ (⟨2, 1⟩ : ℂ) 0 := by
    change (Route.line ⟨(fixedEdge.val : ℝ) + 1, 1⟩ 0).support = _
    rw [Route.support_line]
    norm_num [fixedEdge]
  obtain ⟨E, hE, hv, hout, he⟩ :=
    (PolygonalDrawing.star_isEmbedding 2).exists_square_move
      (starGraph_endpoints_declared 2) 0 ⟨9 / 8, 1⟩ (by norm_num) hmove
  refine ⟨E, hE, hv, (hout 2 ?_).trans hcenter, he fixedEdge ?_⟩
  · change (1 / 4 : ℝ) ≤
      max |(D.vertex 2).re - (D.vertex 0).re| |(D.vertex 2).im - (D.vertex 0).im|
    rw [hcenter, hleaf]
    norm_num
  · change ∀ z ∈ (D.route fixedEdge).support, (1 / 4 : ℝ) ≤
      max |z.re - (D.vertex 0).re| |z.im - (D.vertex 0).im|
    rw [hroute, hleaf, segment_eq_image_lineMap]
    rintro z ⟨t, _, rfl⟩
    let q := AffineMap.lineMap (⟨2, 1⟩ : ℂ) 0 t
    change (1 / 4 : ℝ) ≤ max |q.re - 1| |q.im - 1|
    have hq : q.re = 2 * q.im := by
      dsimp only [q]
      rw [AffineMap.lineMap_apply_module, smul_zero, add_zero]
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_one]
      ring
    by_contra hn
    have hlt := lt_of_not_ge hn
    have hx := abs_lt.mp ((le_max_left _ _).trans_lt hlt)
    have hy := abs_lt.mp ((le_max_right _ _).trans_lt hlt)
    linarith [hx.2, hy.1]

end CslibFrontierTests.PolygonalSquareMove

/-!
One-point route joins tested at all real segment parameters. A prepend followed by an
append constructs an actual simple triangular loop. Extending that already closed loop,
adding a zero-length segment, and retracing an old segment are rejected.
-/

namespace CslibFrontierTests.PolygonalJoin

open Cslib.Polygonal

private def elbow : Route := Route.prepend 0 (Route.line 1 Complex.I)

private theorem elbow_simple : elbow.IsSimple := by
  apply (Route.isSimple_line (by intro h; have := congrArg Complex.re h; norm_num at this)).prepend
    (by norm_num)
  intro j s t hs ht heq
  rw [Route.eval_line] at heq
  have hr := congrArg Complex.re heq
  have hi := congrArg Complex.im heq
  norm_num [AffineMap.lineMap_apply_module, Complex.smul_re, Complex.smul_im] at hr hi
  left
  refine ⟨by linarith, ?_⟩
  have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  simp [Route.AtEnd, Route.position, hj, show t = 0 by linarith]

private def triangle : Route := elbow.append 0

private theorem triangle_simple : triangle.IsSimple := by
  apply elbow_simple.append (by change Complex.I ≠ 0; exact Complex.I_ne_zero)
  intro i s t hs ht heq
  fin_cases i
  · change AffineMap.lineMap (0 : ℂ) 1 s = AffineMap.lineMap Complex.I 0 t at heq
    have hr := congrArg Complex.re heq
    have hi := congrArg Complex.im heq
    norm_num [AffineMap.lineMap_apply_module, Complex.smul_re, Complex.smul_im] at hr hi
    right
    refine ⟨?_, by linarith⟩
    simp [Route.AtEnd, Route.position, show s = 0 by linarith]
  · change AffineMap.lineMap (1 : ℂ) Complex.I s = AffineMap.lineMap Complex.I 0 t at heq
    have hr := congrArg Complex.re heq
    have hi := congrArg Complex.im heq
    norm_num [AffineMap.lineMap_apply_module, Complex.smul_re, Complex.smul_im] at hr hi
    left
    refine ⟨?_, by linarith⟩
    norm_num [Route.AtEnd, Route.position, elbow, Route.segments, Route.prepend, Route.line]
    linarith

-- Each operation adds exactly one segment; an actual closed loop needs three here.
example : triangle.segments = 3 := rfl

example : triangle.start = triangle.finish := rfl


-- The original middle segment and both new end germs keep their exact orientations.
example (t : ℝ) : elbow.eval (1 : Fin 2) t = AffineMap.lineMap 1 Complex.I t := by
  exact (Route.eval_prepend_succ 0 (Route.line 1 Complex.I) 0 t).trans (Route.eval_line _ _ _ _)

example : triangle.germ false = 1 ∧ triangle.germ true = Complex.I := by
  change (1 : ℂ) - 0 = 1 ∧ Complex.I - 0 = Complex.I
  simp

-- Closed old routes cannot be silently interpreted as simple tails or prefixes.
example (a : ℂ) : ¬(Route.prepend a triangle).IsSimple := by
  intro h
  exact h.prepend_start_ne_finish rfl

example (b : ℂ) : ¬(triangle.append b).IsSimple := by
  intro h
  exact h.append_start_ne_finish rfl

example : ¬(Route.prepend 1 (Route.line 1 Complex.I)).IsSimple := by
  intro h
  exact h.prepend_ne rfl

example : ¬((Route.line 1 Complex.I).append Complex.I).IsSimple := by
  intro h
  exact h.append_ne rfl

-- Returning along a positive-length part of an existing segment is also invalid.
example : ¬(Route.prepend (1 : ℂ) (Route.line 0 2)).IsSimple := by
  intro h
  have hsame := h 0 1 (1 / 2) (1 / 4) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by
      change AffineMap.lineMap (1 : ℂ) 0 (1 / 2 : ℝ) =
        AffineMap.lineMap (0 : ℂ) 2 (1 / 4 : ℝ)
      apply Complex.ext <;> norm_num [AffineMap.lineMap_apply_module])
  rcases hsame with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
    norm_num [Route.position, Route.AtEnd, Route.segments, Route.prepend, Route.line] at h

end CslibFrontierTests.PolygonalJoin
