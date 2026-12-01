/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.RadialHomotopy
public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ComplementTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.ArcStar
import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import CslibFrontier.Foundations.Geometry.Polygonal.AnnularPaths
import CslibFrontier.Foundations.Topology.RelativeComponents
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Complement components under radial cuts

Small vertex disks are covered within the support by contractible stars of
edge prefixes. The original stars and their images under the terminal
homeomorphism let each component reach the shared exterior. Joining the same
pairs of exterior points then identifies the original and cut components,
including their frontiers near a protected set. For sufficiently small disk cuts,
the incident edge prefixes also give the same clockwise rotation.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Bornology Metric RotationSystem Set

variable {G : Graph} {D : ContinuousDrawing G}

private noncomputable def endTime (side : Bool) (t : ℝ) : ℝ :=
  if side then 1 - t / 3 else t / 3

private theorem endTime_mem {t : ℝ} (ht : t ∈ Icc 0 1) (side : Bool) :
    endTime side t ∈ Icc 0 1 := by
  cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [ht.1, ht.2]

private theorem endTime_mem_interior (t : unitInterval) (ht : t ≠ 0) (side : Bool) :
    endTime side t ∈ Ioo 0 1 := by
  have hpos : 0 < (t : ℝ) := t.property.1.lt_of_ne (fun hz => ht (Subtype.ext hz.symm))
  cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [t.property.2]

private noncomputable def endArc {v : ℕ} (d : {d : G.Dart // d.vertex = v}) :
    Path (D.vertex v) ((D.route d.val.1).extend (endTime d.val.2 1)) :=
  Path.ofLine (f := fun t => (D.route d.val.1).extend (endTime d.val.2 t))
    ((D.route d.val.1).continuous_extend.comp
      (by unfold endTime; split <;> fun_prop)).continuousOn
    (by
      have he := congrArg D.vertex d.property
      obtain ⟨⟨e, side⟩, hd⟩ := d
      cases side
      · change (D.route e).extend (0 / 3) = D.vertex v
        rw [zero_div, Path.extend_zero]
        exact he
      · change (D.route e).extend (1 - 0 / 3) = D.vertex v
        rw [zero_div, sub_zero, Path.extend_one]
        exact he)
    rfl

private theorem endArc_injective (h : D.IsEmbedding) {v : ℕ} (hv : v ∈ G.vertices)
    (d : {d : G.Dart // d.vertex = v}) : Function.Injective (endArc (D := D) d) := by
  intro t u he
  by_cases ht : t = 0
  · subst t
    by_cases hu : u = 0
    · exact hu.symm
    · exact (h.vertex_contacts d.val.1 _ (endTime_mem_interior u hu _) v hv
        (he.symm.trans (endArc (D := D) d).source)).elim
  by_cases hu : u = 0
  · subst u
    exact (h.vertex_contacts d.val.1 _ (endTime_mem_interior t ht _) v hv
      (he.trans (endArc (D := D) d).source)).elim
  have htime := h.simple d.val.1 (endTime_mem_interior t ht d.val.2)
    (endTime_mem_interior u hu d.val.2) he
  apply Subtype.ext
  unfold endTime at htime
  split at htime <;> linarith

private theorem endArc_meet (h : D.IsEmbedding) {v : ℕ}
    (d e : {d : G.Dart // d.vertex = v}) (hne : d ≠ e) (t u : unitInterval)
    (he : endArc (D := D) d t = endArc (D := D) e u) :
    endArc (D := D) d t = D.vertex v := by
  by_cases ht : t = 0
  · subst t
    exact (endArc d).source
  by_cases hu : u = 0
  · subst u
    exact he.trans (endArc e).source
  have hsame : d.val.1 = e.val.1 := by
    by_contra hne'
    exact h.edge_contacts _ _ hne' _ _ (endTime_mem_interior t ht _)
      (endTime_mem_interior u hu _) he
  have hside : d.val.2 ≠ e.val.2 :=
    fun h => hne (Subtype.ext (Prod.ext hsame h))
  have hp : (D.route d.val.1).extend (endTime d.val.2 t) =
      (D.route d.val.1).extend (endTime e.val.2 u) := by
    change (D.route d.val.1).extend (endTime d.val.2 t) =
      (D.route e.val.1).extend (endTime e.val.2 u) at he
    rwa [← hsame] at he
  have htime := h.simple _ (endTime_mem_interior t ht _) (endTime_mem_interior u hu _) hp
  have hclock {s r : Bool} {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
      (heq : endTime s a = endTime r b) : s = r := by
    cases s <;> cases r
    · rfl
    · change a / 3 = 1 - b / 3 at heq
      linarith
    · change 1 - a / 3 = b / 3 at heq
      linarith
    · rfl
  exact (hside (hclock t.property.2 u.property.2 htime)).elim

private theorem endArc_mem_support {v : ℕ} (d : {d : G.Dart // d.vertex = v}) (t : unitInterval) :
    endArc (D := D) d t ∈ D.support :=
  Or.inr (mem_iUnion.mpr ⟨d.val.1, endTime d.val.2 t, endTime_mem t.property _, rfl⟩)

private theorem radius_lt_of_closedBall_subset_ball {z : ℂ} {r ε : ℝ} (hε : 0 ≤ ε)
    (h : closedBall z r ⊆ ball z ε) : r < ε := by
  obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (E := ℂ) (x := z)).mpr hε
  have hdist := mem_sphere.mp hw
  exact lt_of_not_ge fun hle => (mem_ball.mp (h (mem_closedBall.mpr (hdist.trans_le hle)))).ne hdist

private theorem injective_triple {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Function.Injective ![a, b, c] := by
  simp only [Matrix.vecCons, Fin.cons_injective_iff]
  simp [hab, hac, hbc, Function.Injective, eq_iff_true_of_subsingleton]

private theorem exists_stable_path_contact_order {z : ℂ} {x : Fin 3 → ℂ}
    (p : ∀ i, Path z (x i))
    (hnz : ∀ i (t : unitInterval), t ≠ 0 → p i t ≠ z)
    (hdisj : ∀ i j, i ≠ j → ∀ (s t : unitInterval), s ≠ 0 → t ≠ 0 → p i s ≠ p j t) :
    ∃ δ > (0 : ℝ), ∀ {r R : ℝ}, 0 < r → r < δ → 0 < R → R < δ →
      ∀ (s t : Fin 3 → unitInterval),
        (∀ i, dist (p i (s i)) z = r) →
        (∀ i (u : unitInterval), s i < u → r < dist (p i u) z) →
        (∀ i, dist (p i (t i)) z = R) →
        (∀ i (u : unitInterval), t i < u → R < dist (p i u) z) →
        (sbtw ((p 0 (s 0) - z).arg : Real.Angle) ((p 1 (s 1) - z).arg : Real.Angle)
          ((p 2 (s 2) - z).arg : Real.Angle) ↔
        sbtw ((p 0 (t 0) - z).arg : Real.Angle) ((p 1 (t 1) - z).arg : Real.Angle)
          ((p 2 (t 2) - z).arg : Real.Angle)) := by
  let A (i : Fin 3) := ((p i).map
    (continuous_id.sub (continuous_const (y := z)))).cast (sub_self z).symm rfl
  have hA (i : Fin 3) (t : unitInterval) : A i t = p i t - z := rfl
  have hne (i : Fin 3) (t : unitInterval) (ht : t ≠ 0) : A i t ≠ 0 := by
    rw [hA, sub_ne_zero]
    exact hnz i t ht
  have hAdisj (i j : Fin 3) (hij : i ≠ j) (s t : unitInterval) (hs : s ≠ 0) (ht : t ≠ 0) :
      A i s ≠ A j t := by
    rw [hA, hA]
    exact fun he => hdisj i j hij s t hs ht (sub_left_injective he)
  obtain ⟨R, hR, hfar⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ))
    (fun i => norm_pos_iff.mpr (hne i 1 one_ne_zero))
  obtain ⟨δ, _, hδ, _, hstable⟩ :=
    Cslib.Polygonal.exists_stable_sbtw_last_contacts A hR (fun i => by
      simpa only [zero_add, Path.target] using hfar i) hne hAdisj
  refine ⟨δ, hδ, fun hr hsmall hR hsmall' s t hs hpostS ht hpostT => ?_⟩
  have hdist (i : Fin 3) (u : unitInterval) : ‖A i u‖ = dist (p i u) z := by
    rw [hA, dist_eq_norm]
  exact (hstable hr hsmall s (fun i => (hdist i _).trans (hs i))
    (fun i u hu => (hpostS i u hu).trans_eq (hdist i u).symm)).trans
    (hstable hR hsmall' t (fun i => (hdist i _).trans (ht i))
      (fun i u hu => (hpostT i u hu).trans_eq (hdist i u).symm)).symm

private theorem DiskCuts.exists_endArc_last_contact (cuts : D.DiskCuts) {v : ℕ}
    (hv : v ∈ G.vertices) (d : {d : G.Dart // d.vertex = v}) :
    ∃ t : unitInterval, endArc (D := D) d t = cuts.contact d.val ∧
      dist (endArc (D := D) d t) (D.vertex v) = cuts.radius v ∧
      ∀ u : unitInterval, t < u → cuts.radius v < dist (endArc (D := D) d u) (D.vertex v) := by
  let t : unitInterval :=
    ⟨if d.val.2 then 3 * (1 - cuts.finish d.val.1) else 3 * cuts.start d.val.1,
      by split <;> linarith [(cuts.finish_mem d.val.1).2, (cuts.start_mem d.val.1).1],
      by split <;> linarith [(cuts.finish_mem d.val.1).1, (cuts.start_mem d.val.1).2]⟩
  have he : endArc (D := D) d t = cuts.contact d.val := by
    change (D.route d.val.1).extend (endTime d.val.2 t) = cuts.contact d.val
    rw [DiskCuts.contact]
    congr 1
    cases he : d.val.2 <;> simp only [endTime, t, he, Bool.false_eq_true, ↓reduceIte] <;> ring
  refine ⟨t, he, ?_, ?_⟩
  · rw [he]
    simpa only [d.property] using Metric.mem_sphere.mp (cuts.contact_mem_sphere d.val)
  · intro u hu
    have hlt : (t : ℝ) < (u : ℝ) := hu
    have hin : endTime d.val.2 u ∈ Ioo (cuts.start d.val.1) (cuts.finish d.val.1) := by
      cases he : d.val.2 <;> simp only [endTime, t, he, Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;>
        constructor <;> linarith [u.property.2, (cuts.start_mem d.val.1).2,
          (cuts.finish_mem d.val.1).1]
    exact lt_of_not_ge fun hle => cuts.outside d.val.1 _ hin v hv (mem_closedBall.mpr hle)

private theorem IsEmbedding.exists_stable_disk_contact_order (h : D.IsEmbedding)
    {a b c : G.Dart} (ha : a.vertex ∈ G.vertices)
    (hab : a.vertex = b.vertex) (hac : a.vertex = c.vertex)
    (hnab : a ≠ b) (hnac : a ≠ c) (hnbc : b ≠ c) :
    ∃ δ > (0 : ℝ), ∀ (P Q : D.DiskCuts), P.radius a.vertex < δ → Q.radius a.vertex < δ →
      (sbtw ((P.contact a - D.vertex a.vertex).arg : Real.Angle)
          ((P.contact b - D.vertex a.vertex).arg : Real.Angle)
          ((P.contact c - D.vertex a.vertex).arg : Real.Angle) ↔
        sbtw ((Q.contact a - D.vertex a.vertex).arg : Real.Angle)
          ((Q.contact b - D.vertex a.vertex).arg : Real.Angle)
          ((Q.contact c - D.vertex a.vertex).arg : Real.Angle)) := by
  let d : Fin 3 → {x : G.Dart // x.vertex = a.vertex} := ![⟨a, rfl⟩, ⟨b, hab.symm⟩, ⟨c, hac.symm⟩]
  have hd : Function.Injective d := injective_triple (fun he => hnab (congrArg Subtype.val he))
    (fun he => hnac (congrArg Subtype.val he)) (fun he => hnbc (congrArg Subtype.val he))
  have hcenter (i : Fin 3) (t : unitInterval) (ht : t ≠ 0) :
      endArc (D := D) (d i) t ≠ D.vertex a.vertex :=
    fun he => ht (endArc_injective h ha (d i) (he.trans (endArc (d i)).source.symm))
  obtain ⟨δ, hδ, hstable⟩ := exists_stable_path_contact_order
    (fun i => endArc (D := D) (d i)) hcenter
    (fun i j hij s t hs _ he => hcenter i s hs (endArc_meet h (d i) (d j) (hd.ne hij) s t he))
  have hdata (P : D.DiskCuts) (i : Fin 3) := P.exists_endArc_last_contact ha (d i)
  choose time hpoint hnorm hpost using hdata
  refine ⟨δ, hδ, fun P Q hp hq => ?_⟩
  have he := hstable (P.radius_pos _ ha) hp (Q.radius_pos _ ha) hq
    (time P) (time Q) (hnorm P) (hpost P) (hnorm Q) (hpost Q)
  have hda : (d 0).val = a := rfl
  have hdb : (d 1).val = b := rfl
  have hdc : (d 2).val = c := rfl
  simpa only [hpoint, hda, hdb, hdc] using he

/-- The rotation read from the last contacts of an embedded drawing is fixed for
all sufficiently small choices of vertex disks. Such cuts exist, and their
common rotation has numerical genus zero. -/
theorem IsEmbedding.exists_stable_diskCuts_rotation (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ (ε : ℝ) (r : RotationSystem G), 0 < ε ∧ r.NumericalGenusZero ∧
      (∃ P : D.DiskCuts, ∀ v ∈ G.vertices, P.radius v < ε) ∧
      ∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < ε) → Q.ClockwiseOrder r := by
  let T := {p : G.Dart × G.Dart × G.Dart //
    p.1.vertex = p.2.1.vertex ∧ p.1.vertex = p.2.2.vertex ∧
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
  have htriple (t : T) := h.exists_stable_disk_contact_order (vertex_mem hG t.val.1)
    t.property.1 t.property.2.1 t.property.2.2.1 t.property.2.2.2.1 t.property.2.2.2.2
  choose radius hpos hstable using htriple
  obtain ⟨ε, hε₀, hbound⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hpos
  let U (v : ℕ) := ball (D.vertex v) ε
  obtain ⟨P, hP, _, _⟩ := h.exists_diskCuts_within_vertex_neighborhoods hG U
    (fun _ => isOpen_ball) (fun v _ => mem_ball_self hε₀)
  have hsmall (v : ℕ) (hv : v ∈ G.vertices) : P.radius v < ε :=
    radius_lt_of_closedBall_subset_ball hε₀.le (hP v hv)
  obtain ⟨r, hr, hPr⟩ := P.exists_rotation h hG
  refine ⟨ε, r, hε₀, hr, ⟨P, hsmall⟩, fun Q hQ a b c hab hbc hneab hnebc hneac => ?_⟩
  let t : T := ⟨(c, b, a), hbc.symm, (hab.trans hbc).symm, hnebc.symm,
    hneac.symm, hneab.symm⟩
  have hδ : ε < radius t := by simpa only [zero_add] using hbound t
  have hv := vertex_mem hG c
  have horder := hstable t P Q ((hsmall _ hv).trans hδ) ((hQ _ hv).trans hδ)
  have heq : sbtw (P.direction c) (P.direction b) (P.direction a) ↔
      sbtw (Q.direction c) (Q.direction b) (Q.direction a) := by
    simpa only [DiskCuts.direction, hab, hbc] using horder
  exact heq.symm.trans (hPr a b c hab hbc hneab hnebc hneac)

private theorem IsEmbedding.exists_vertex_stars_avoiding (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (hKvertex : ∀ v ∈ G.vertices, D.vertex v ∉ K) :
    ∃ radius : ℕ → ℝ, (∀ v ∈ G.vertices, 0 < radius v) ∧
      (∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
        Disjoint (closedBall (D.vertex v) (radius v)) (closedBall (D.vertex w) (radius w))) ∧
      (∀ v ∈ G.vertices, Disjoint (closedBall (D.vertex v) (radius v)) K) ∧
      ∀ v ∈ G.vertices, ∃ A : Set ℂ, IsCompact A ∧ ContractibleSpace ↥A ∧
        A ⊆ D.support ∧ D.support ∩ closedBall (D.vertex v) (radius v) ⊆ A := by
  obtain ⟨radius, hpos, hdisj, hclear, hlocal⟩ :=
    h.exists_vertex_disks_avoiding_other_arcs hG hK hKvertex
  refine ⟨radius, hpos, hdisj, hclear, fun v hv => ?_⟩
  let A := insert (D.vertex v) (⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := D) d))
  refine ⟨A, (isCompact_iUnion fun d => isCompact_range (endArc (D := D) d).continuous).insert _,
    contractibleSpace_insert_iUnion_range_of_paths endArc (endArc_injective h hv) (endArc_meet h),
    ?_, ?_⟩
  · rintro z (rfl | hz)
    · exact Or.inl ⟨v, hv, rfl⟩
    · obtain ⟨d, t, rfl⟩ := mem_iUnion.mp hz
      exact endArc_mem_support d t
  · rintro z ⟨hz, hball⟩
    rcases hz with ⟨w, hw, rfl⟩ | he
    · have hwv : w = v := by
        by_contra hn
        exact Set.disjoint_left.mp (hdisj w hw v hv hn) (mem_closedBall_self (hpos w hw).le) hball
      subst w
      exact mem_insert _ _
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp he
      apply mem_insert_of_mem
      rcases hlocal v hv e t ht hball with ⟨he, htime⟩ | ⟨he, htime⟩
      · let d : {d : G.Dart // d.vertex = v} := ⟨(e, false), he⟩
        let u : unitInterval := ⟨3 * t, by constructor <;> linarith [ht.1]⟩
        refine mem_iUnion.mpr ⟨d, u, ?_⟩
        change (D.route e).extend (3 * t / 3) = _
        congr 1
        ring
      · let d : {d : G.Dart // d.vertex = v} := ⟨(e, true), he⟩
        let u : unitInterval := ⟨3 * (1 - t), by constructor <;> linarith [ht.2]⟩
        refine mem_iUnion.mpr ⟨d, u, ?_⟩
        change (D.route e).extend (1 - 3 * (1 - t) / 3) = _
        congr 1
        ring

/-- Radial cuts of radius below any positive bound can be chosen so that the
original and cut supports and the frontiers of matched complementary components
agree near a prescribed closed set missing the vertices. A cut-complement point
in a deformation disk can reach its boundary within that closed disk. The boundary
point lies in the corresponding original component. The same cuts preserve joins
inside balls whose spheres are protected, for complementary points in the common
neighborhood. -/
theorem IsEmbedding.exists_diskCuts_preserving_frontiers (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {ε : ℝ} (hε : 0 < ε)
    {K : Set ℂ} (hK : IsClosed K) (hKvertex : ∀ v ∈ G.vertices, D.vertex v ∉ K) :
    ∃ (cuts : D.DiskCuts)
      (e : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} ≃
        {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C})
      (W : Set ℂ) (ρ : ℕ → ℝ),
      (∀ v ∈ G.vertices, cuts.radius v < ρ v ∧ ρ v ≤ ε) ∧
      IsOpen W ∧ K ⊆ W ∧ D.support ∩ W = cuts.support ∩ W ∧
      (∀ C, C.val ∩ W = (e C).val ∩ W) ∧
      (∀ C, frontier C.val ∩ W = frontier (e C).val ∩ W) ∧
      (∀ C, ∃ z ∉ D.support, z ∉ cuts.support ∧
        connectedComponentIn D.supportᶜ z = C.val ∧
        connectedComponentIn cuts.supportᶜ z = (e C).val) ∧
      (∀ (c : ℂ) (R : ℝ), sphere c R ⊆ K →
        ∀ x ∈ W ∩ ball c R, x ∉ D.support → ∀ y ∈ W ∩ ball c R, y ∉ D.support →
          (JoinedIn (ball c R \ D.support) x y ↔ JoinedIn (ball c R \ cuts.support) x y)) ∧
      ∀ v ∈ G.vertices, ∀ x ∈ closedBall (D.vertex v) (ρ v), x ∉ cuts.support →
        ∃ y ∈ sphere (D.vertex v) (ρ v), ∃ hy : y ∉ D.support,
          JoinedIn (cuts.supportᶜ ∩ closedBall (D.vertex v) (ρ v)) x y ∧
          (e ⟨_, y, hy, rfl⟩).val = connectedComponentIn cuts.supportᶜ x := by
  obtain ⟨radius, hpos, hdisj, hclear, hstar⟩ := h.exists_vertex_stars_avoiding hG hK hKvertex
  let ρ (v : ℕ) := min (radius v) ε
  have hρ (v : ℕ) (hv : v ∈ G.vertices) : 0 < ρ v := lt_min (hpos v hv) hε
  have hsub (v : ℕ) : closedBall (D.vertex v) (ρ v) ⊆ closedBall (D.vertex v) (radius v) :=
    closedBall_subset_closedBall (min_le_left _ _)
  let U (v : ℕ) := ball (D.vertex v) (ρ v)
  obtain ⟨cuts, F, E, hcuts, h0, h1, hloc⟩ := h.exists_diskCuts_with_local_supportHomotopy hG U
    (fun _ => isOpen_ball) (fun _ => convex_ball _ _) (fun v hv => mem_ball_self (hρ v hv))
  have hsmall (v : ℕ) (hv : v ∈ G.vertices) : cuts.radius v < ρ v ∧ ρ v ≤ ε :=
    ⟨radius_lt_of_closedBall_subset_ball (hρ v hv).le (hcuts v hv), min_le_right _ _⟩
  have hdisj' (v : ℕ) (hv : v ∈ G.vertices) (w : ℕ) (hw : w ∈ G.vertices) (hne : v ≠ w) :
      Disjoint (closedBall (D.vertex v) (ρ v)) (closedBall (D.vertex w) (ρ w)) :=
    (hdisj v hv w hw hne).mono (hsub v) (hsub w)
  let exterior (z : ℂ) := ∀ v ∈ G.vertices, z ∉ U v
  have hterminal (z : ↥cuts.support) : F (1, E.symm z) = z :=
    (h1 (E.symm z)).trans (congrArg Subtype.val (E.apply_symm_apply z))
  have houtside {z : ℂ} (hz : exterior z) {s : unitInterval} {w : ↥D.support}
      (he : F (s, w) = z) : w.val = z := by
    rcases hloc s w with hf | ⟨v, hv, _, hw⟩
    · exact hf.symm.trans he
    · exact (hz v hv (he ▸ hw)).elim
  have hshared {z : ℂ} (hz : exterior z) : z ∈ D.support ↔ z ∈ cuts.support := by
    constructor
    · intro hm
      let w : ↥D.support := ⟨z, hm⟩
      have he : F (1, w) = z := by
        rcases hloc 1 w with hf | ⟨v, hv, hw, _⟩
        · exact hf
        · exact (hz v hv hw).elim
      exact ((h1 w).symm.trans he) ▸ (E w).property
    · intro hm
      exact (houtside hz (hterminal ⟨z, hm⟩)) ▸ (E.symm ⟨z, hm⟩).property
  have hcutStar (v : ℕ) (hv : v ∈ G.vertices) :
      ∃ B : Set ℂ, IsBounded B ∧ IsPathConnected Bᶜ ∧ B ⊆ cuts.support ∧
        cuts.support ∩ closedBall (D.vertex v) (ρ v) ⊆ B := by
    obtain ⟨A, hA, hcontract, hs, hcover⟩ := hstar v hv
    let f (a : ↥A) : ℂ := (E ⟨a.val, hs a.property⟩).val
    have hf : Continuous f :=
      continuous_subtypeVal.comp (E.continuous.comp (continuous_subtypeVal.subtype_mk _))
    have hinj : Function.Injective f := by
      intro a b hab
      have heq : (⟨a.val, hs a.property⟩ : ↥D.support) = ⟨b.val, hs b.property⟩ :=
        E.injective (Subtype.ext hab)
      exact Subtype.ext (congrArg (fun z : ↥D.support => z.val) heq)
    have : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA
    have : ContractibleSpace ↥(range f) :=
      (hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.symm.contractibleSpace
    have hcompact := isCompact_range hf
    refine ⟨range f, hcompact.isBounded,
      isPathConnected_compl_of_compact_contractible hcompact, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact (E ⟨a.val, hs a.property⟩).property
    · rintro z ⟨hz, hzv⟩
      let w := E.symm ⟨z, hz⟩
      have he : F (1, w) = z := hterminal ⟨z, hz⟩
      have hwv : w.val ∈ closedBall (D.vertex v) (ρ v) := by
        rcases hloc 1 w with hf' | ⟨u, hu, hw, hnew⟩
        · exact (he.symm.trans hf') ▸ hzv
        · by_cases huv : u = v
          · subst u
            exact ball_subset_closedBall hw
          · exact (Set.disjoint_left.mp (hdisj' u hu v hv huv)
              (ball_subset_closedBall (he ▸ hnew)) hzv).elim
      let a : ↥A := ⟨w.val, hcover ⟨w.property, hsub v hwv⟩⟩
      exact ⟨a, congrArg Subtype.val (E.apply_symm_apply ⟨z, hz⟩)⟩
  let V := {v // v ∈ G.vertices}
  have hpair : Pairwise fun v w : V =>
      Disjoint (closedBall (D.vertex v) (ρ v)) (closedBall (D.vertex w) (ρ w)) :=
    fun v w hne => hdisj' v v.property w w.property (fun he => hne (Subtype.ext he))
  let S := {z | z ∉ D.support ∧ exterior z}
  have hsD : S ⊆ D.supportᶜ := fun z hz => hz.1
  have hsC : S ⊆ cuts.supportᶜ := fun z hz hm => hz.1 ((hshared hz.2).mpr hm)
  have hrepD (x : ℂ) (hx : x ∉ D.support) : ∃ y ∈ S, JoinedIn D.supportᶜ x y := by
    obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
      (fun v : V => D.vertex v) (fun v => ρ v) hpair
      (fun v => by
        obtain ⟨A, hA, hcontract, hs, hcover⟩ := hstar v v.property
        exact ⟨A, hA.isBounded, isPathConnected_compl_of_compact_contractible hA, hs,
          fun _ hz => hcover ⟨hz.1, hsub v hz.2⟩⟩) hx
    exact ⟨y, ⟨hj.target_mem, fun v hv => hy ⟨v, hv⟩⟩, hj⟩
  have hrepC (x : ℂ) (hx : x ∉ cuts.support) : ∃ y ∈ S, JoinedIn cuts.supportᶜ x y := by
    obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
      (fun v : V => D.vertex v) (fun v => ρ v) hpair
      (fun v => hcutStar v v.property) hx
    have hy' : exterior y := fun v hv => hy ⟨v, hv⟩
    exact ⟨y, ⟨fun hm => hj.target_mem ((hshared hy').mp hm), hy'⟩, hj⟩
  have hav {z : ℂ} (hz : z ∈ S) (p : unitInterval × ↥D.support) : F p ≠ z :=
    fun he => hz.1 ((houtside hz.2 he) ▸ p.2.property)
  have hj (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ S) :
      JoinedIn D.supportᶜ x y ↔ JoinedIn cuts.supportᶜ x y :=
    joinedIn_compl_iff_of_homotopy_homeomorph
      D.isCompact_support E F h0 h1 (hav hx) (hav hy)
  obtain ⟨e, he, hmatch⟩ := IsOpen.exists_componentEquiv_of_shared_points
    D.isCompact_support.isClosed.isOpen_compl cuts.isCompact_support.isClosed.isOpen_compl
    hsD hsC hrepD hrepC hj
  have : Finite V := G.vertices.finite_toSet
  let W := (⋃ v : V, closedBall (D.vertex v) (ρ v))ᶜ
  have hopenW : IsOpen W := (isClosed_iUnion_of_finite fun _ => isClosed_closedBall).isOpen_compl
  have hKW : K ⊆ W := fun z hz hm => by
    obtain ⟨v, hv⟩ := mem_iUnion.mp hm
    exact Set.disjoint_left.mp (hclear v v.property) (hsub v hv) hz
  have hWext {z : ℂ} (hz : z ∈ W) : exterior z :=
    fun v hv hball => hz (mem_iUnion.mpr ⟨⟨v, hv⟩, ball_subset_closedBall hball⟩)
  have hsupport : D.support ∩ W = cuts.support ∩ W := by
    ext z
    exact ⟨fun hz => ⟨(hshared (hWext hz.2)).mp hz.1, hz.2⟩,
      fun hz => ⟨(hshared (hWext hz.2)).mpr hz.1, hz.2⟩⟩
  have component_subset {A C : Set ℂ} (hC : ∃ z ∈ A, connectedComponentIn A z = C) :
      C ⊆ A := by
    obtain ⟨z, _, rfl⟩ := hC
    exact connectedComponentIn_subset A z
  have hcomponents (C : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}) :
      C.val ∩ W = (e C).val ∩ W := by
    ext z
    constructor
    · rintro ⟨hzC, hzW⟩
      have hzD : z ∉ D.support := component_subset (A := D.supportᶜ) C.property hzC
      exact ⟨(hmatch C z ⟨hzD, hWext hzW⟩).mp hzC, hzW⟩
    · rintro ⟨hzC, hzW⟩
      have hzD : z ∉ D.support := fun hm =>
        component_subset (A := cuts.supportᶜ) (e C).property hzC ((hshared (hWext hzW)).mp hm)
      exact ⟨(hmatch C z ⟨hzD, hWext hzW⟩).mpr hzC, hzW⟩
  refine ⟨cuts, e, W, ρ, hsmall, hopenW, hKW, hsupport, hcomponents, ?_, fun C => ?_, ?_, ?_⟩
  · intro C
    rw [← frontier_inter_open_inter (s := C.val) hopenW,
      ← frontier_inter_open_inter (s := (e C).val) hopenW, hcomponents C]
  · obtain ⟨z, hz, hD, hC⟩ := he C
    exact ⟨z, hsD hz, hsC hz, hD, hC⟩
  · intro c R hsphere x hx hxD y hy hyD
    have havoid (v : ℕ) (hv : v ∈ G.vertices) {z : ℂ} (hz : z ∈ U v) : z ∉ sphere c R :=
      fun hm => Set.disjoint_left.mp (hclear v hv) (hsub v (ball_subset_closedBall hz)) (hsphere hm)
    have hfixed (t : unitInterval) (z : ↥D.support) :
        F (t, z) = z ∨ z.val ∉ sphere c R ∧ F (t, z) ∉ sphere c R := by
      rcases hloc t z with he | ⟨v, hv, hz, hto⟩
      · exact Or.inl he
      · exact Or.inr ⟨havoid v hv hz, havoid v hv hto⟩
    exact joinedIn_ball_sdiff_iff_of_homotopy_homeomorph D.isCompact_support
      E F h0 h1 hfixed hx.2 hy.2
      (hav ⟨hxD, hWext hx.1⟩) (hav ⟨hyD, hWext hy.1⟩)
  · intro v hv x hx hxcut
    obtain ⟨B, hB, hBconn, hBsub, hcover⟩ := hcutStar v hv
    obtain ⟨y, hy, hpath⟩ := exists_joinedIn_sphere_of_local_cover
      hB hBconn hBsub hcover hxcut (mem_closedBall.mp hx)
    have hyext : exterior y := by
      intro w hw hyw
      by_cases heq : v = w
      · subst w
        exact (mem_ball.mp hyw).ne (mem_sphere.mp hy)
      · exact Set.disjoint_left.mp (hdisj' v hv w hw heq)
          (sphere_subset_closedBall hy) (ball_subset_closedBall hyw)
    have hj := hpath.mono inter_subset_left
    have hyD : y ∉ D.support := fun hm => hj.target_mem ((hshared hyext).mp hm)
    let C := (⟨_, y, hyD, rfl⟩ : {C : Set ℂ | ∃ z ∉ D.support,
      connectedComponentIn D.supportᶜ z = C})
    have hyC : y ∈ (e C).val := (hmatch C y ⟨hyD, hyext⟩).mp (mem_connectedComponentIn hyD)
    obtain ⟨z, _, hz⟩ := (e C).property
    have heq : (e C).val = connectedComponentIn cuts.supportᶜ y :=
      hz.symm.trans (connectedComponentIn_eq (hz.symm ▸ hyC))
    exact ⟨y, hy, hyD, hpath, heq.trans hj.connectedComponentIn_eq.symm⟩

end Cslib.Complexity.Graph.ContinuousDrawing
