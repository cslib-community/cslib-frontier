/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Subdivision
import CslibFrontier.Foundations.Topology.ClosedBallSeparation

/-!
# Compatible cuts before and after edge subdivision

Disjoint vertex neighborhoods contain both the cut disks and the replaced end
arcs. Forgetting a marked vertex keeps the removed arcs near that vertex away
from all the original disks.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Metric Set

variable {G H : Graph} {D : ContinuousDrawing G} {P : ContinuousDrawing H}

/-- Disk cuts of an embedded subdivision give compatible cuts of the original drawing.
At each original vertex the disks agree, and each original dart has the same
contact point as the corresponding outer dart. Both families can be arbitrarily small. -/
theorem IsEmbedding.exists_compatible_subdivision_cuts (h : P.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (m : Fin G.edges.length → unitInterval) (hm : ∀ e, m e ∈ Ioo 0 1)
    (vertex : ({v // v ∈ G.vertices} ⊕ Fin G.edges.length) ↪ ℕ)
    (edge : (Fin G.edges.length × Bool) ≃ Fin H.edges.length)
    (hverts : range vertex = {v | v ∈ H.vertices})
    (hends : ∀ (e : Fin G.edges.length) (b c : Bool),
      H.edgeEndpoint (edge (e, b)) c =
        vertex (if b = c then .inl ⟨G.edgeEndpoint e c,
          RotationSystem.vertex_mem hG (e, c)⟩ else .inr e))
    (hpoint : ∀ v : {v // v ∈ G.vertices}, P.vertex (vertex (.inl v)) = D.vertex v.val)
    (hroute : ∀ e (b : Bool) (t : unitInterval), P.route (edge (e, b)) t =
      D.route e (Icc.convexComb (if b then m e else 0) (if b then 1 else m e) t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : D.DiskCuts) (R : P.DiskCuts),
      (∀ v : {v // v ∈ G.vertices}, Q.radius v.val = R.radius (vertex (.inl v))) ∧
      (∀ v ∈ H.vertices, R.radius v < ε) ∧
      ∀ d : G.Dart, Q.contact d = R.contact (edge (d.1, d.2), d.2) := by
  classical
  let declared := {v : ℕ | v ∈ H.vertices}
  let U₀ (v : ℕ) := ball (P.vertex v) ε
  obtain ⟨r, hr, hsep, hsub⟩ := Metric.exists_pairwiseDisjoint_closedBall
    (s := declared) H.vertices.finite_toSet h.vertices_injective
    (U := U₀) (fun v _ => isOpen_ball.mem_nhds (mem_ball_self hε))
  let U (v : ℕ) := ball (P.vertex v) (r v)
  obtain ⟨R, hR, hbegin, hend⟩ := h.exists_diskCuts_within_vertex_neighborhoods hH U
    (fun _ => isOpen_ball) (fun v hv => mem_ball_self (hr v hv))
  have hsmall (v : ℕ) (hv : v ∈ H.vertices) : R.radius v < ε :=
    radius_lt_of_closedBall_subset_ball hε.le
      ((hR v hv).trans (ball_subset_closedBall.trans (hsub v hv)))
  have hdecl (a : {v // v ∈ G.vertices} ⊕ Fin G.edges.length) : vertex a ∈ H.vertices := by
    have ha := mem_range_self (f := vertex) a
    rwa [hverts] at ha
  let old (v : {v // v ∈ G.vertices}) := vertex (.inl v)
  let middle (e : Fin G.edges.length) := vertex (.inr e)
  have hmid_ne (e : Fin G.edges.length) (v : {v // v ∈ G.vertices}) : middle e ≠ old v :=
    fun he => Sum.inr_ne_inl (vertex.injective he)
  let radius (v : ℕ) := if hv : v ∈ G.vertices then R.radius (old ⟨v, hv⟩) else 0
  have hrad (v : {v // v ∈ G.vertices}) : radius v.val = R.radius (old v) :=
    dite_eq_left v.property
  let L (e : Fin G.edges.length) (t : ℝ) := (m e : ℝ) * t
  let T (e : Fin G.edges.length) (t : ℝ) := (m e : ℝ) + (1 - (m e : ℝ)) * t
  have hL (e : Fin G.edges.length) : StrictMono (L e) :=
    fun _ _ hst => mul_lt_mul_of_pos_left hst (hm e).1
  have hT (e : Fin G.edges.length) : StrictMono (T e) :=
    fun _ _ hst => (add_lt_add_iff_left _).mpr
      (mul_lt_mul_of_pos_left hst (sub_pos.mpr (hm e).2))
  have hleft (e : Fin G.edges.length) {s : ℝ} (hs : s ∈ Icc 0 1) :
      (P.route (edge (e, false))).extend s = (D.route e).extend (L e s) := by
    have he : (Icc.convexComb 0 (m e) ⟨s, hs⟩ : ℝ) = L e s := by
      rw [Icc.coe_convexComb]
      change (1 - s) * 0 + s * (m e : ℝ) = (m e : ℝ) * s
      ring
    rw [Path.extend_apply _ hs, hroute, ← he]
    exact (Path.extend_apply _ (Icc.convexComb 0 (m e) ⟨s, hs⟩).property).symm
  have hright (e : Fin G.edges.length) {s : ℝ} (hs : s ∈ Icc 0 1) :
      (P.route (edge (e, true))).extend s = (D.route e).extend (T e s) := by
    have he : (Icc.convexComb (m e) 1 ⟨s, hs⟩ : ℝ) = T e s := by
      rw [Icc.coe_convexComb]
      change (1 - s) * (m e : ℝ) + s * 1 = (m e : ℝ) + (1 - (m e : ℝ)) * s
      ring
    rw [Path.extend_apply _ hs, hroute, ← he]
    exact (Path.extend_apply _ (Icc.convexComb (m e) 1 ⟨s, hs⟩).property).symm
  let start (e : Fin G.edges.length) := L e (R.start (edge (e, false)))
  let finish (e : Fin G.edges.length) := T e (R.finish (edge (e, true)))
  have hsMem (e : Fin G.edges.length) : start e ∈ Ioo 0 (1 / 3) := by
    have hs := R.start_mem (edge (e, false))
    exact ⟨mul_pos (hm e).1 hs.1, (mul_le_of_le_one_left hs.1.le (m e).property.2).trans_lt hs.2⟩
  have hfMem (e : Fin G.edges.length) : finish e ∈ Ioo (2 / 3) 1 := by
    have hf := R.finish_mem (edge (e, true))
    have hm₀ : 0 < (m e : ℝ) := (hm e).1
    have hm₁ : (m e : ℝ) < 1 := (hm e).2
    have hq : 0 ≤ (m e : ℝ) * (1 - R.finish (edge (e, true))) :=
      mul_nonneg hm₀.le (sub_nonneg.mpr hf.2.le)
    refine ⟨hf.1.trans_le ?_, (hT e hf.2).trans_eq (by simp [T])⟩
    dsimp [finish, T]
    linarith only [hq]
  have hstartContact (e : Fin G.edges.length) :
      (D.route e).extend (start e) =
        (P.route (edge (e, false))).extend (R.start (edge (e, false))) :=
    (hleft e ⟨(R.start_mem _).1.le, (R.start_mem _).2.le.trans (by norm_num)⟩).symm
  have hfinishContact (e : Fin G.edges.length) :
      (D.route e).extend (finish e) =
        (P.route (edge (e, true))).extend (R.finish (edge (e, true))) :=
    (hright e (Ioo_subset_Icc_self ⟨(by norm_num : (0 : ℝ) < 2 / 3).trans
      (R.finish_mem _).1, (R.finish_mem _).2⟩)).symm
  have houter (e : Fin G.edges.length) (b : Bool) :
      H.edgeEndpoint (edge (e, b)) b = old ⟨_, RotationSystem.vertex_mem hG (e, b)⟩ := by
    rw [hends, ite_eq_left rfl]
    rfl
  have hleftEnd (e : Fin G.edges.length) : H.edgeEndpoint (edge (e, false)) true = middle e := by
    rw [hends, ite_eq_right Bool.false_ne_true]
  have hrightStart (e : Fin G.edges.length) :
      H.edgeEndpoint (edge (e, true)) false = middle e := by
    rw [hends, ite_eq_right Bool.false_ne_true.symm]
  have havoid (e : Fin G.edges.length) (v : {v // v ∈ G.vertices}) {z : ℂ}
      (hz : z ∈ U (middle e)) : z ∉ closedBall (P.vertex (old v)) (R.radius (old v)) :=
    fun hm => Set.disjoint_left.mp (hsep (hdecl (.inr e)) (hdecl (.inl v)) (hmid_ne e v))
      (ball_subset_closedBall hz) (ball_subset_closedBall (hR _ (hdecl (.inl v)) hm))
  have htrim (e : Fin G.edges.length) (t : ℝ) (ht : t ∈ Ioo (start e) (finish e))
      (v : {v // v ∈ G.vertices}) :
      (D.route e).extend t ∉ closedBall (P.vertex (old v)) (R.radius (old v)) := by
    have hm₀ : 0 < (m e : ℝ) := (hm e).1
    have hm₁ : (m e : ℝ) < 1 := (hm e).2
    by_cases hlt : t ≤ (m e : ℝ)
    · let s := t / (m e : ℝ)
      have hs : s ∈ Icc 0 1 :=
        ⟨div_nonneg ((hsMem e).1.trans ht.1).le hm₀.le, (div_le_one hm₀).mpr hlt⟩
      have he : L e s = t := mul_div_cancel₀ t hm₀.ne'
      rw [← he, ← hleft e hs]
      have hst : R.start (edge (e, false)) < s := (hL e).lt_iff_lt.mp (he.symm ▸ ht.1)
      rcases lt_or_ge s (R.finish (edge (e, false))) with hsf | hsf
      · exact R.outside _ s ⟨hst, hsf⟩ _ (hdecl (.inl v))
      · apply havoid e v
        simpa only [hleftEnd] using hend (edge (e, false)) s ⟨hsf, hs.2⟩
    · let s := (t - (m e : ℝ)) / (1 - (m e : ℝ))
      have hm : 0 < 1 - (m e : ℝ) := sub_pos.mpr hm₁
      have hs : s ∈ Icc 0 1 :=
        ⟨div_nonneg (sub_nonneg.mpr (le_of_not_ge hlt)) hm.le,
          (div_le_one hm).mpr (sub_le_sub_right (ht.2.trans (hfMem e).2).le _)⟩
      have he : T e s = t := by
        dsimp only [T, s]
        rw [mul_div_cancel₀ _ hm.ne']
        ring
      rw [← he, ← hright e hs]
      have hsf : s < R.finish (edge (e, true)) := (hT e).lt_iff_lt.mp (he.symm ▸ ht.2)
      rcases lt_or_ge (R.start (edge (e, true))) s with hst | hst
      · exact R.outside _ s ⟨hst, hsf⟩ _ (hdecl (.inl v))
      · apply havoid e v
        simpa only [hrightStart] using hbegin (edge (e, true)) s ⟨hs.1, hst⟩
  let Q : D.DiskCuts :=
    { radius := radius
      start := start
      finish := finish
      radius_pos := fun v hv => by
        rw [hrad ⟨v, hv⟩]
        exact R.radius_pos _ (hdecl (.inl ⟨v, hv⟩))
      disks_disjoint := fun v hv w hw hne => by
        have he : old ⟨v, hv⟩ ≠ old ⟨w, hw⟩ := fun he =>
          hne (congrArg Subtype.val (Sum.inl.inj (vertex.injective he)))
        rw [hrad ⟨v, hv⟩, hrad ⟨w, hw⟩, ← hpoint ⟨v, hv⟩, ← hpoint ⟨w, hw⟩]
        exact R.disks_disjoint _ (hdecl (.inl ⟨v, hv⟩)) _ (hdecl (.inl ⟨w, hw⟩)) he
      start_mem := hsMem
      finish_mem := hfMem
      start_sphere := fun e => by
        let v : {v // v ∈ G.vertices} :=
          ⟨G.edgeEndpoint e false, RotationSystem.vertex_mem hG (e, false)⟩
        change (D.route e).extend (start e) ∈ sphere (D.vertex v.val) (radius v.val)
        rw [hstartContact, hrad v, ← hpoint v]
        have hs := R.start_sphere (edge (e, false))
        change _ ∈ sphere (P.vertex (H.edgeEndpoint (edge (e, false)) false))
          (R.radius (H.edgeEndpoint (edge (e, false)) false)) at hs
        exact congrArg (fun w => sphere (P.vertex w) (R.radius w)) (houter e false) ▸ hs
      finish_sphere := fun e => by
        let v : {v // v ∈ G.vertices} :=
          ⟨G.edgeEndpoint e true, RotationSystem.vertex_mem hG (e, true)⟩
        change (D.route e).extend (finish e) ∈ sphere (D.vertex v.val) (radius v.val)
        rw [hfinishContact, hrad v, ← hpoint v]
        have hs := R.finish_sphere (edge (e, true))
        change _ ∈ sphere (P.vertex (H.edgeEndpoint (edge (e, true)) true))
          (R.radius (H.edgeEndpoint (edge (e, true)) true)) at hs
        exact congrArg (fun w => sphere (P.vertex w) (R.radius w)) (houter e true) ▸ hs
      outside := fun e t ht v hv => by
        rw [hrad ⟨v, hv⟩, ← hpoint ⟨v, hv⟩]
        exact htrim e t ht ⟨v, hv⟩ }
  refine ⟨Q, R, hrad, hsmall, ?_⟩
  rintro ⟨e, b⟩
  cases b
  · exact hstartContact e
  · exact hfinishContact e

end Cslib.Complexity.Graph.ContinuousDrawing
