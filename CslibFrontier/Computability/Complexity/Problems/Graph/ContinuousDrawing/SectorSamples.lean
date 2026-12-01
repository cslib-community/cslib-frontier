/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ProtectedMiddle
public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSectors
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
import CslibFrontier.Foundations.Geometry.Polygonal.CircleGaps
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Representatives of clockwise sectors in a vertex disk

A real angular interval parametrizes a whole clockwise sector, including the full turn
at a leaf. Its product with a positive radial interval is convex. The polar image gives
paths to a sector representative that avoid the cut support.
Near a strict point on either protected boundary tail, the appropriate open side lies
in the sector, so its points can reach the same representative.
Local support agreement identifies the sample's polygonal complement component on both
oriented boundary sides.

## Main results

* `Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts.exists_vertex_sector_sample`.
* `Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts.polygonal_side_components_of_inVertexSector`.
* `Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts.exists_near_protected_tail_inVertexSector`.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

open Cslib.Polygonal RotationSystem Set

variable {G : Graph} {D : ContinuousDrawing G}

private theorem exists_lift_in_open_turn {α : ℝ} {θ : Real.Angle}
    (hne : θ ≠ α) : ∃ t ∈ Ioo α (α + 2 * Real.pi), (t : Real.Angle) = θ := by
  let t := toIcoMod Real.two_pi_pos α θ.toReal
  have ht := toIcoMod_mem_Ico Real.two_pi_pos α θ.toReal
  have he : (t : Real.Angle) = θ :=
    (Real.Angle.coe_toIcoMod _ _).trans (Real.Angle.coe_toReal _)
  exact ⟨t, ⟨ht.1.lt_of_ne (fun h => hne (he.symm.trans
    (congrArg (fun s : ℝ => (s : Real.Angle)) h.symm))), ht.2⟩, he⟩

private theorem exists_sector_lifts (cuts : D.DiskCuts) (hD : D.IsEmbedding)
    (r : RotationSystem G) (d : G.Dart) :
    ∃ α β : ℝ, α < β ∧ (α : Real.Angle) = cuts.direction (r.rotate d) ∧
      (β : Real.Angle) = cuts.direction d ∧ ∀ θ : Real.Angle,
      cuts.InVertexSector r d θ ↔ ∃ t ∈ Ioo α β, (t : Real.Angle) = θ := by
  let α := (cuts.direction (r.rotate d)).toReal
  have hα : (α : Real.Angle) = cuts.direction (r.rotate d) := Real.Angle.coe_toReal _
  by_cases hfixed : r.rotate d = d
  · have hbase : (α : Real.Angle) = cuts.direction d := hα.trans (congrArg cuts.direction hfixed)
    have hturn : α < α + 2 * Real.pi := lt_add_of_pos_right _ Real.two_pi_pos
    have hend : ((α + 2 * Real.pi : ℝ) : Real.Angle) = cuts.direction d := by
      rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, hbase]
    refine ⟨α, _, hturn, hα, hend, fun θ => ?_⟩
    rw [InVertexSector, ite_eq_left hfixed, ← hbase]
    refine ⟨exists_lift_in_open_turn, fun ⟨t, ht, he⟩ h => ht.1.ne' ?_⟩
    let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2 * Real.pi) ⟨ht.1.le, ht.2⟩
      ⟨le_rfl, hturn⟩).mp (he.trans h)
  · have hne : cuts.direction d ≠ (α : Real.Angle) := fun he =>
      hfixed (cuts.directions_injective hD (r.vertex_rotate d) (he.trans hα).symm)
    obtain ⟨β, hβ, hangle⟩ := exists_lift_in_open_turn hne
    refine ⟨α, β, hβ.1, hα, hangle, fun θ => ?_⟩
    rw [InVertexSector, ite_eq_right hfixed, ← hα, ← hangle]
    constructor
    · intro h
      obtain ⟨t, ht, he⟩ := exists_lift_in_open_turn (fun hθ => sbtw_irrefl_left (hθ ▸ h))
      exact ⟨t, ⟨ht.1, (sbtw_angle_cut_iff_lt ht hβ).mp (he.symm ▸ h)⟩, he⟩
    · rintro ⟨t, ht, rfl⟩
      exact (sbtw_angle_cut_iff_lt ⟨ht.1, ht.2.trans hβ.2⟩ hβ).mpr ht.2

private theorem ne_direction_of_inVertexSector (cuts : D.DiskCuts)
    {r : RotationSystem G} (horder : cuts.ClockwiseOrder r) {d e : G.Dart}
    (hv : e.vertex = d.vertex) {θ : Real.Angle} (hθ : cuts.InVertexSector r d θ) :
    θ ≠ cuts.direction e := by
  let a := r.rotate d
  have ha : a.vertex = d.vertex := r.vertex_rotate d
  by_cases hf : a = d
  · have he : e = d := (((r.sameCycle_iff d e).mpr hv.symm).eq_of_left hf).symm
    subst e
    have hfixed : r.rotate d = d := hf
    simpa only [InVertexSector, ite_eq_left hfixed] using hθ
  · have hstep : r.faceNext a.reverse = d := by
      change r.rotate.symm a.reverse.reverse = d
      rw [Dart.reverse_reverse]
      exact r.rotate.symm_apply_apply d
    have he : a.reverse.reverse.vertex = d.vertex := by rw [Dart.reverse_reverse, ha]
    have hh := (cuts.faceNext_eq_and_inVertexSector_iff horder he).mp ⟨hstep, hθ⟩
    rw [Dart.reverse_reverse, ite_eq_right hf] at hh
    intro h
    exact hh.2 e hv (h ▸ hh.1)

private theorem notMem_support_of_inVertexSector (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (horder : cuts.ClockwiseOrder r) {d : G.Dart} {w : ℂ}
    (hball : w ∈ Metric.closedBall (D.vertex d.vertex) (cuts.radius d.vertex))
    (hne : w ≠ D.vertex d.vertex)
    (hsector : cuts.InVertexSector r d ((w - D.vertex d.vertex).arg : Real.Angle)) :
    w ∉ cuts.support := by
  intro hm
  rcases (cuts.mem_support_iff_in_disk hG (vertex_mem hG d) hball).mp hm with he | ⟨e, he, hs⟩
  · exact hne he
  · have harg := arg_sub_eq_of_mem_segment_left hs (by simpa only [he] using hne)
    apply cuts.ne_direction_of_inVertexSector horder he hsector
    simpa only [direction, he] using congrArg (fun t : ℝ => (t : Real.Angle)) harg

private theorem circlePoint_eq_of_angle {z w : ℂ} {θ : ℝ} (hne : 0 < dist w z)
    (hθ : (θ : Real.Angle) = ((w - z).arg : Real.Angle)) :
    circlePoint z (dist w z) θ = w := by
  suffices circlePoint z (dist w z) θ - z = w - z by exact sub_left_inj.mp this
  apply Complex.ext_norm_arg
  · rw [← dist_eq_norm, ← dist_eq_norm]
    exact circlePoint_mem_sphere z hne.le θ
  · exact Complex.arg_coe_angle_eq_iff.mp ((arg_circlePoint_sub z hne θ).trans hθ)

/-- A clockwise sector truncated at any positive radius within the vertex disk has a
representative in the cut complement. Every point of the truncated sector can be joined
to the representative in that complement. -/
theorem exists_vertex_sector_sample (cuts : D.DiskCuts) (hD : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (horder : cuts.ClockwiseOrder r) (d : G.Dart)
    {R : ℝ} (hR : 0 < R) (hRle : R ≤ cuts.radius d.vertex) :
    let z := D.vertex d.vertex
    ∃ w ∈ Metric.ball z R \ cuts.support,
      cuts.InVertexSector r d ((w - z).arg : Real.Angle) ∧
      ∀ x, dist x z ∈ Ioo 0 R → cuts.InVertexSector r d ((x - z).arg : Real.Angle) →
        JoinedIn cuts.supportᶜ x w := by
  intro z
  obtain ⟨α, β, hab, _, _, hlifts⟩ := cuts.exists_sector_lifts hD r d
  let T := (fun p : ℝ × ℝ => circlePoint z p.1 p.2) '' (Ioo 0 R ×ˢ Ioo α β)
  have hTsub : T ⊆ Metric.ball z R \ cuts.support := by
    rintro _ ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, rfl⟩
    let w := circlePoint z ρ θ
    have hw : dist w z = ρ := Metric.mem_sphere.mp (circlePoint_mem_sphere z hρ.1.le θ)
    have hsector : cuts.InVertexSector r d ((w - z).arg : Real.Angle) := by
      rw [arg_circlePoint_sub z hρ.1 θ]
      exact (hlifts _).mpr ⟨θ, hθ, rfl⟩
    refine ⟨Metric.mem_ball.mpr (hw.trans_lt hρ.2), ?_⟩
    have hne : w ≠ z := fun he => hρ.1.ne ((dist_eq_zero.mpr he).symm.trans hw)
    have hball : w ∈ Metric.closedBall z (cuts.radius d.vertex) :=
      Metric.mem_closedBall.mpr (hw.trans_le (hρ.2.le.trans hRle))
    exact cuts.notMem_support_of_inVertexSector hG horder hball hne hsector
  obtain ⟨ρ, hρ⟩ := exists_between hR
  obtain ⟨θ, hθ⟩ := exists_between hab
  let w := circlePoint z ρ θ
  have hwT : w ∈ T := ⟨(ρ, θ), ⟨hρ, hθ⟩, rfl⟩
  have hT : IsPathConnected T := by
    apply (((convex_Ioo 0 R).prod (convex_Ioo α β)).isPathConnected
      ⟨(ρ, θ), hρ, hθ⟩).image
    unfold circlePoint
    fun_prop
  refine ⟨w, hTsub hwT, ?_, fun x hx hs => ?_⟩
  · rw [show w = circlePoint z ρ θ from rfl, arg_circlePoint_sub z hρ.1 θ]
    exact (hlifts _).mpr ⟨θ, hθ, rfl⟩
  · obtain ⟨t, ht, harg⟩ := (hlifts _).mp hs
    exact (hT.joinedIn x ⟨(dist x z, t), ⟨hx, ht⟩, circlePoint_eq_of_angle hx.1 harg⟩ w hwT).mono
      (fun _ hp => (hTsub hp).2)

/-- When the supports agree in a vertex ball and the two outgoing directions agree,
a point of the continuous clockwise sector has the polygonal complement component
incident to both boundary sides. -/
theorem polygonal_side_components_of_inVertexSector (cuts : D.DiskCuts) (hD : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (horder : cuts.ClockwiseOrder r) (d : G.Dart)
    {P : PolygonalDrawing G} (hP : P.IsEmbedding) (hvertex : P.vertex = D.vertex)
    (hd : P.direction d = cuts.direction d)
    (hs : P.direction (r.rotate d) = cuts.direction (r.rotate d))
    {R : ℝ} (hRle : R ≤ cuts.radius d.vertex)
    (hlocal : ∀ p ∈ Metric.ball (D.vertex d.vertex) R, p ∈ P.support ↔ p ∈ cuts.support)
    {w : ℂ} (hw : dist w (D.vertex d.vertex) ∈ Ioo 0 R)
    (hsector : cuts.InVertexSector r d ((w - D.vertex d.vertex).arg : Real.Angle)) :
    let face := connectedComponentIn P.supportᶜ w
    P.IsSegmentSideComponent (P.segmentEnd (r.rotate d)).1 (if (r.rotate d).2 then -1 else 1) face ∧
      P.IsSegmentSideComponent (P.segmentEnd d).1 (if d.2 then 1 else -1) face := by
  obtain ⟨α, β, hab, ha, hb, hlifts⟩ := cuts.exists_sector_lifts hD r d
  obtain ⟨θ, hθ, hangle⟩ := (hlifts _).mp hsector
  have hv : (r.rotate d).vertex = d.vertex := r.vertex_rotate d
  have hcenter : P.vertex (r.rotate d).vertex = D.vertex d.vertex := by rw [hvertex, hv]
  have havoid (ρ : ℝ) (hρ : ρ ∈ Ioo 0 R) (t : ℝ) (ht : t ∈ Ioo α β) :
      circlePoint (P.vertex (r.rotate d).vertex) ρ t ∉ P.support := by
    rw [hcenter]
    have hdist := circlePoint_mem_sphere (D.vertex d.vertex) hρ.1.le t
    have hball := Metric.mem_ball.mpr (hdist.trans_lt hρ.2)
    refine fun hp => cuts.notMem_support_of_inVertexSector hG horder (d := d)
      (Metric.mem_closedBall.mpr (hdist.trans_le (hρ.2.le.trans hRle)))
      (dist_pos.mp (hdist.symm ▸ hρ.1)) ?_ ((hlocal _ hball).mp hp)
    rw [arg_circlePoint_sub _ hρ.1]
    exact (hlifts _).mpr ⟨t, ht, rfl⟩
  have hpoint := circlePoint_eq_of_angle hw.1 hangle
  simpa only [hcenter, hpoint] using hP.vertex_sector_side_components (r.rotate d) d hv.symm
    (hw.1.trans hw.2) hab (hs.trans ha.symm) (hd.trans hb.symm) havoid hw hθ

/-- Near a strict point of a protected boundary tail, its sector occupies the side
clockwise from the indexed dart, or counterclockwise from the successor dart.
The side normal is computed using the actual outgoing tail vector. -/
theorem exists_near_protected_tail_inVertexSector (cuts : D.DiskCuts) (hD : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (r : RotationSystem G) (d : G.Dart)
    (upper : Bool) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let a := if upper then d else r.rotate d
    let v := D.vertex a.vertex
    let u := cuts.innerContact a - v
    ∃ ε > 0, ∀ w ∈ Metric.ball (AffineMap.lineMap v (cuts.innerContact a) t) ε,
      0 < ((w - v) / u).im * (if upper then -1 else 1) →
      dist w (D.vertex d.vertex) ∈ Ioo 0 (cuts.radius d.vertex / 4) ∧
        cuts.InVertexSector r d ((w - D.vertex d.vertex).arg : Real.Angle) := by
  intro a v u
  obtain ⟨α, β, hab, hα, hβ, hlifts⟩ := cuts.exists_sector_lifts hD r d
  have ha : a.vertex = d.vertex := by cases upper <;> simp [a, r.vertex_rotate]
  have hr := cuts.radius_pos _ (vertex_mem hG a)
  have hu : u ≠ 0 := sub_ne_zero.mpr (cuts.innerContact_ne_vertex a (vertex_mem hG a))
  have hunorm : ‖u‖ = cuts.radius a.vertex / 4 := by
    change ‖cuts.innerContact a - D.vertex a.vertex‖ = _
    rw [cuts.innerContact_sub_vertex, norm_smul,
      Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ)),
      ← dist_eq_norm, Metric.mem_sphere.mp (cuts.contact_mem_sphere a)]
    ring
  let φ := if upper then β else α
  have huarg : (u.arg : Real.Angle) = φ := by
    change ((cuts.innerContact a - D.vertex a.vertex).arg : Real.Angle) = _
    rw [cuts.innerContact_sub_vertex, Complex.real_smul,
      Complex.arg_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 4)]
    change cuts.direction a = _
    cases upper
    · exact hα.symm
    · exact hβ.symm
  let z := AffineMap.lineMap v (cuts.innerContact a) t
  let q (w : ℂ) := (w - v) / u
  have hqz : q z = (t : ℂ) := by
    dsimp only [q, z]
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, Complex.real_smul,
      mul_div_cancel_right₀ _ hu]
  have hargz : (q z).arg = 0 := by rw [hqz, Complex.arg_ofReal_of_nonneg ht.1.le]
  have hcont : ContinuousAt (fun w => (q w).arg) z := by
    have hq : Continuous q := by dsimp only [q]; fun_prop
    have hslit : q z ∈ Complex.slitPlane := by
      rw [hqz]
      exact Or.inl (by simpa only [Complex.ofReal_re] using ht.1)
    exact (Complex.continuousAt_arg hslit).comp hq.continuousAt
  obtain ⟨δ, hδ, harg⟩ := Metric.continuousAt_iff.mp hcont (β - α) (sub_pos.mpr hab)
  have hzdist : dist z v = t * (cuts.radius a.vertex / 4) := by
    dsimp only [z]
    rw [dist_lineMap_left, Real.norm_of_nonneg ht.1.le, dist_comm, dist_eq_norm]
    exact congrArg (t * ·) hunorm
  have hR : 0 < cuts.radius a.vertex / 4 := by positivity
  have hz : dist z v ∈ Ioo 0 (cuts.radius a.vertex / 4) :=
    hzdist.symm ▸ ⟨mul_pos ht.1 hR, mul_lt_of_lt_one_left hR ht.2⟩
  have hopen : IsOpen {w | dist w v ∈ Ioo 0 (cuts.radius a.vertex / 4)} :=
    isOpen_Ioo.preimage (continuous_id.dist continuous_const)
  obtain ⟨η, hη, hrad⟩ := Metric.isOpen_iff.mp hopen z hz
  refine ⟨min δ η, lt_min hδ hη, fun w hw hside => ?_⟩
  have hradw : dist w v ∈ Ioo 0 (cuts.radius a.vertex / 4) :=
    hrad (Metric.ball_subset_ball (min_le_right _ _) hw)
  have hsmall := harg (Metric.ball_subset_ball (min_le_left _ _) hw : w ∈ Metric.ball z δ)
  rw [hargz, Real.dist_eq, sub_zero, abs_lt] at hsmall
  have hqne : q w ≠ 0 := by
    intro he
    change 0 < (q w).im * _ at hside
    rw [he, Complex.zero_im, zero_mul] at hside
    exact (lt_irrefl _ hside)
  have hwphase : ((w - v).arg : Real.Angle) = (φ + (q w).arg : ℝ) := by
    rw [Real.Angle.coe_add, ← huarg, ← Complex.arg_mul_coe_angle hu hqne, mul_comm]
    exact congrArg (fun x : ℂ => (x.arg : Real.Angle)) (div_mul_cancel₀ _ hu).symm
  have hinterior : φ + (q w).arg ∈ Ioo α β := by
    change 0 < (q w).im * _ at hside
    cases upper
    · simp only [φ, ↓reduceIte, Bool.false_eq_true, mul_one] at hside ⊢
      have hp : 0 < (q w).arg := (Complex.arg_nonneg_iff.mpr hside.le).lt_of_ne fun he =>
        hside.ne' (Complex.arg_eq_zero_iff.mp he.symm).2
      exact ⟨by linarith, by linarith [hsmall.2]⟩
    · simp only [φ, ↓reduceIte, mul_neg_one] at hside ⊢
      have hn := Complex.arg_neg_iff.mpr (neg_pos.mp hside)
      exact ⟨by linarith [hsmall.1], by linarith⟩
  have hsector := (hlifts _).mpr ⟨_, hinterior, hwphase.symm⟩
  simpa only [v, ha] using And.intro hradw hsector

end Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts
