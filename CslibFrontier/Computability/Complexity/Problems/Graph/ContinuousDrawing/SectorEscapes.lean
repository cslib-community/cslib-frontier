/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SectorSamples
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexStars
import CslibFrontier.Foundations.Geometry.Polygonal.AnnularPaths
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Topology.FirstContact
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Subpath

/-!
# Order-preserving escapes from cut sectors

An escape from the cut complement to a larger circle can be chosen with the
same position relative to the two incident arms bounding the sector. The
arms run along the radial cuts near the vertex and meet the larger circle at
their endpoints. A finite family of sufficiently small circles then has an exit
in each sector of the original drawing. Exits in the same sector join inside
each requested ball containing both.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Cslib.Polygonal Metric RotationSystem Set

variable {G : Graph} {D : ContinuousDrawing G}

private theorem DiskCuts.radial_access_avoids_support (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices)
    {z : ℂ} (hz : z ∈ closedBall (D.vertex v) (cuts.radius v)) (hfree : z ∉ cuts.support)
    {w : ℂ} (hw : w ∈ segment ℝ (D.vertex v) z) (hwv : w ≠ D.vertex v) :
    w ∉ cuts.support := by
  intro hm
  have hwBall := (convex_closedBall (D.vertex v) (cuts.radius v)).segment_subset
    (mem_closedBall_self (cuts.radius_pos v hv).le) hz hw
  rcases (cuts.mem_support_iff_in_disk hG hv hwBall).mp hm with he | ⟨d, hd, hray⟩
  · exact hwv he
  have hseg : w ∈ segment ℝ (D.vertex v) (cuts.contact d) := by
    simpa only [DiskCuts.radialSegment, hd] using hray
  have hang := (arg_sub_eq_of_mem_segment_left hseg hwv).symm.trans
    (arg_sub_eq_of_mem_segment_left hw hwv)
  let s := dist z (D.vertex v) / cuts.radius v
  have hs : s ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg dist_nonneg (cuts.radius_pos v hv).le,
      (div_le_one (cuts.radius_pos v hv)).mpr (mem_closedBall.mp hz)⟩
  let a := AffineMap.lineMap (D.vertex v) (cuts.contact d) s
  have ha : a ∈ segment ℝ (D.vertex v) (cuts.contact d) := lineMap_mem_segment ℝ _ _ hs
  have hdist : dist a (D.vertex v) = dist z (D.vertex v) := by
    have hc := mem_sphere.mp (cuts.contact_mem_sphere d)
    rw [hd] at hc
    change dist (AffineMap.lineMap (D.vertex v) (cuts.contact d) s) (D.vertex v) = _
    rw [dist_lineMap_left, Real.norm_of_nonneg hs.1, dist_comm (D.vertex v), hc]
    exact div_mul_cancel₀ _ (cuts.radius_pos v hv).ne'
  have hzv : z ≠ D.vertex v := fun he => hfree (Or.inl (Or.inl ⟨v, hv, he.symm⟩))
  have hav : a ≠ D.vertex v := fun he => (dist_pos.mpr hzv).ne'
    (by simpa only [he, dist_self] using hdist.symm)
  have heq : a = z := sub_left_injective (Complex.ext_norm_arg
    (by simpa only [dist_eq_norm] using hdist) ((arg_sub_eq_of_mem_segment_left ha hav).trans hang))
  apply hfree
  exact Or.inr (mem_iUnion.mpr ⟨d, by simpa only [DiskCuts.radialSegment, hd, heq] using ha⟩)

private theorem exists_proper_radial_access {S : Set ℂ} {c z y : ℂ} {r : ℝ}
    (hc : c ∈ S) (hz : z ∈ ball c r) (hy : y ∈ sphere c r)
    (hseg : ∀ w ∈ segment ℝ c z, w ≠ c → w ∉ S) (hj : JoinedIn Sᶜ z y) :
    ∃ w ∈ sphere c r, JoinedIn (Sᶜ ∩ closedBall c r) z w ∧ ∃ p : Path c w,
      (∀ t : unitInterval, t ≠ 0 → p t ∉ S) ∧
      (∀ t : unitInterval, t ≠ 1 → p t ∈ ball c r) ∧
      ∃ ρ > (0 : ℝ), ∀ t : unitInterval, dist (p t) c ≤ ρ → p t ∈ segment ℝ c z := by
  let q := hj.somePath
  obtain ⟨t, ht, hdist, hpre⟩ := q.exists_first_sphere_contact
    (mem_ball.mp hz) (mem_sphere.mp hy).ge
  let s := Path.segment c z
  let tail := (q.subpath 0 t).cast q.source.symm rfl
  let p := s.trans tail
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hz)
  have htime : StrictMono (Icc.convexComb (0 : unitInterval) t) :=
    Icc.strictMono_convexComb (bot_lt_iff_ne_bot.mpr ht)
  have htail (u : unitInterval) : tail u ∉ S :=
    hj.somePath_mem (Icc.convexComb 0 t u)
  have htailBall (u : unitInterval) (hu : u ≠ 1) : tail u ∈ ball c r := by
    apply mem_ball.mpr
    apply hpre
    have hu' : u < 1 := u.property.2.lt_of_ne (fun h => hu (Subtype.ext h))
    simpa only [Icc.convexComb_one] using htime hu'
  have hf : Continuous (fun u => dist (tail u) c) := tail.continuous.dist continuous_const
  obtain ⟨u, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨0, mem_univ _⟩ hf.continuousOn
  have hpos : 0 < dist (tail u) c :=
    dist_pos.mpr (fun he => htail u (he.symm ▸ hc))
  have hs (u : unitInterval) : s u ∈ segment ℝ c z := by
    rw [← Path.range_segment]
    exact mem_range_self u
  refine ⟨q t, mem_sphere.mpr hdist, ?_, p, ?_, ?_, dist (tail u) c / 2, half_pos hpos, ?_⟩
  · refine ⟨tail, fun a => ⟨htail a, ?_⟩⟩
    by_cases ha : a = 1
    · rw [ha, tail.target]
      exact mem_closedBall.mpr hdist.le
    · exact ball_subset_closedBall (htailBall a ha)
  · intro a ha
    change (s.trans tail) a ∉ S
    rw [Path.trans_apply]
    split
    · refine hseg _ (hs _) (fun he => ha (Subtype.ext ?_))
      have hn : c ≠ z := fun he => hj.source_mem (he ▸ hc)
      have he' := (Path.segment_injective_of_ne hn) (he.trans s.source.symm)
      have he'' := congrArg Subtype.val he'
      change 2 * (a : ℝ) = 0 at he''
      change (a : ℝ) = 0
      linarith only [he'']
    · exact htail _
  · intro a ha
    change (s.trans tail) a ∈ ball c r
    rw [Path.trans_apply]
    split
    · exact (convex_ball c r).segment_subset (mem_ball_self hr) hz (hs _)
    · apply htailBall
      intro he
      have he' := congrArg Subtype.val he
      change 2 * (a : ℝ) - 1 = 1 at he'
      apply ha
      apply Subtype.ext
      change (a : ℝ) = 1
      linarith only [he']
  · intro a hclose
    have hmem : p a ∈ range s ∪ range tail := Path.trans_range s tail ▸ mem_range_self a
    rcases hmem with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact hj ▸ hs j
    · have hcj : dist (tail j) c ≤ dist (tail u) c / 2 := by rwa [hj]
      exact (((hmin (mem_univ j)).trans hcj).not_gt (half_lt_self hpos)).elim

private theorem sbtw_arg_radial_germs_iff_ends {c : ℂ} {a b : Fin 3 → ℂ} {r ρ : ℝ}
    (p : ∀ i, Path c (b i)) (hr : 0 < r) (hρ : 0 < ρ)
    (hend : ∀ i, b i ∈ sphere c r)
    (hinside : ∀ i (t : unitInterval), t ≠ 1 → p i t ∈ ball c r)
    (hradial : ∀ i (t : unitInterval), dist (p i t) c ≤ ρ → p i t ∈ segment ℝ c (a i))
    (hdisj : ∀ i j, i ≠ j → ∀ (s t : unitInterval), s ≠ 0 → t ≠ 0 → p i s ≠ p j t) :
    sbtw ((a 0 - c).arg : Real.Angle) ((a 1 - c).arg : Real.Angle)
      ((a 2 - c).arg : Real.Angle) ↔
    sbtw ((b 0 - c).arg : Real.Angle) ((b 1 - c).arg : Real.Angle)
      ((b 2 - c).arg : Real.Angle) := by
  let ρ' := min ρ (r / 2)
  have hρ' : 0 < ρ' := lt_min hρ (half_pos hr)
  have hρr : ρ' < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hcontact (i : Fin 3) : ∃ t : unitInterval, t < 1 ∧ dist (p i t) c = ρ' ∧
      ∀ u : unitInterval, t < u → ρ' < dist (p i u) c := by
    let f (u : ℝ) := dist ((p i).extend u) c
    have hf : Continuous f := (p i).continuous_extend.dist continuous_const
    obtain ⟨t, ht, he, hpost⟩ := hf.exists_last_level_before zero_le_one
      (by simpa only [f, Path.extend_zero, dist_self] using hρ'.le)
      (by simpa only [f, Path.extend_one, mem_sphere.mp (hend i)] using hρr)
    let s : unitInterval := ⟨t, ht.1, ht.2.le⟩
    refine ⟨s, ht.2, ?_, fun u hu => ?_⟩
    · change dist ((p i).extend (s : ℝ)) c = ρ' at he
      rwa [(p i).extend_apply s.property] at he
    · simpa only [f, (p i).extend_apply u.property] using hpost u ⟨hu, u.property.2⟩
  choose t ht hdist hpost using hcontact
  have harg (i : Fin 3) : (p i (t i) - c).arg = (a i - c).arg := by
    apply arg_sub_eq_of_mem_segment_left
      (hradial i (t i) ((hdist i).trans_le (min_le_left _ _)))
    exact dist_pos.mp (hρ'.trans_eq (hdist i).symm)
  have ho := sbtw_arg_last_contacts_iff_first_contacts p hρ' hρr t (fun _ => 1) ht hdist
    (fun i => by simpa only [Path.target] using mem_sphere.mp (hend i)) hpost
    (fun i u hu => mem_ball.mp (hinside i u hu.ne)) hdisj
  simpa only [Path.target, harg] using ho

/-- A complement point inside a cut disk can follow its bounded escape to the
outer circle without changing its sector relative to any pair of incident arms.
The arms reach the outer circle for the first time at their given endpoints. -/
theorem DiskCuts.exists_escape_preserving_contact_order (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices)
    {r : ℝ} (hr : cuts.radius v < r) {x : {d : G.Dart // d.vertex = v} → ℂ}
    (q : ∀ d, Path (D.vertex v) (x d))
    (hx : ∀ d, x d ∈ sphere (D.vertex v) r)
    (hq : ∀ d, Function.Injective (q d))
    (hmeet : ∀ d e, d ≠ e → ∀ t u, q d t = q e u → q d t = D.vertex v)
    (hsupport : ∀ d, range (q d) ⊆ cuts.support)
    (hfirst : ∀ d (t : unitInterval), t ≠ 1 → q d t ∈ ball (D.vertex v) r)
    (hradial : ∀ d, range (q d) ∩ closedBall (D.vertex v) (cuts.radius v) ⊆
      cuts.radialSegment d.val)
    {z y : ℂ} (hz : z ∈ closedBall (D.vertex v) (cuts.radius v))
    (hy : y ∈ sphere (D.vertex v) r) (hjoin : JoinedIn cuts.supportᶜ z y) :
    ∃ w ∈ sphere (D.vertex v) r, JoinedIn (cuts.supportᶜ ∩ closedBall (D.vertex v) r) z w ∧
      ∀ a b, a ≠ b →
        (sbtw (cuts.direction a.val) ((z - D.vertex v).arg : Real.Angle)
          (cuts.direction b.val) ↔
          sbtw ((x a - D.vertex v).arg : Real.Angle) ((w - D.vertex v).arg : Real.Angle)
            ((x b - D.vertex v).arg : Real.Angle)) := by
  let c := D.vertex v
  have hc : c ∈ cuts.support := Or.inl (Or.inl ⟨v, hv, rfl⟩)
  have hz' : z ∈ ball c r := mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hr)
  obtain ⟨w, hw, hj, p, hfree, hp, ρ, hρ, hray⟩ := exists_proper_radial_access hc hz' hy
    (fun u hu huc =>
      cuts.radial_access_avoids_support hG hv hz hjoin.source_mem hu huc) hjoin
  refine ⟨w, hw, hj, fun a b hab => ?_⟩
  · let ends : Fin 3 → ℂ := Fin.cases (x a) (Fin.cases w (fun _ => x b))
    let rays : Fin 3 → ℂ :=
      Fin.cases (cuts.contact a.val) (Fin.cases z (fun _ => cuts.contact b.val))
    let paths : ∀ i, Path c (ends i) := Fin.cases (q a) (Fin.cases p (fun _ => q b))
    have hdisj (i j : Fin 3) (hij : i ≠ j) (s t : unitInterval) (hs : s ≠ 0) (ht : t ≠ 0)
        (he : paths i s = paths j t) : False := by
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hfree t ht (he ▸ hsupport a (mem_range_self s))
      · exact hs (hq a ((hmeet a b hab s t he).trans (q a).source.symm))
      · exact hfree s hs (he.symm ▸ hsupport a (mem_range_self t))
      · exact hij rfl
      · exact hfree s hs (he.symm ▸ hsupport b (mem_range_self t))
      · exact hs (hq b ((hmeet b a hab.symm s t he).trans (q b).source.symm))
      · exact hfree t ht (he ▸ hsupport b (mem_range_self s))
      · exact hij rfl
    have hray' (d : {d : G.Dart // d.vertex = v}) (t : unitInterval)
        (ht : dist (q d t) c ≤ min (cuts.radius v) ρ) :
        q d t ∈ segment ℝ c (cuts.contact d.val) := by
      simpa only [c, DiskCuts.radialSegment, d.property] using hradial d
        ⟨mem_range_self t, mem_closedBall.mpr (ht.trans (min_le_left _ _))⟩
    have ho := sbtw_arg_radial_germs_iff_ends (a := rays) paths
      ((cuts.radius_pos v hv).trans hr) (lt_min (cuts.radius_pos v hv) hρ)
      (fun i => by fin_cases i; exacts [hx a, hw, hx b])
      (fun i t ht => by fin_cases i; exacts [hfirst a t ht, hp t ht, hfirst b t ht])
      (fun i t ht => by
        fin_cases i
        · exact hray' a t ht
        · exact hray t (ht.trans (min_le_right _ _))
        · exact hray' b t ht)
      hdisj
    change (sbtw ((cuts.contact a.val - c).arg : Real.Angle) ((z - c).arg : Real.Angle)
      ((cuts.contact b.val - c).arg : Real.Angle) ↔
      sbtw ((x a - c).arg : Real.Angle) ((w - c).arg : Real.Angle)
        ((x b - c).arg : Real.Angle)) at ho
    simpa only [DiskCuts.direction, a.property, b.property, c] using ho

private theorem IsEmbedding.exists_joined_vertex_circle_exits (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ R₀ > (0 : ℝ),
      ∃ x : Ioc (0 : ℝ) R₀ → {d : G.Dart // d.vertex = v} → ℂ,
        (∀ r d, x r d ∈ sphere (D.vertex v) r.val ∩ D.support) ∧
        ∀ {ι : Type*} [Finite ι] (r : ι → Ioc (0 : ℝ) R₀) (ε : ℝ), 0 < ε →
          ∃ cuts : D.DiskCuts,
            (∀ w ∈ G.vertices, cuts.radius w < ε) ∧
            ∀ z ∈ closedBall (D.vertex v) (cuts.radius v), z ∉ cuts.support →
              ∃ y : ι → ℂ,
                (∀ i, y i ∈ sphere (D.vertex v) (r i).val \ D.support) ∧
                (∀ i j k, (r i).val < (r k).val → (r j).val < (r k).val →
                  JoinedIn (ball (D.vertex v) (r k).val \ D.support) (y i) (y j)) ∧
                ∀ i a b, a ≠ b →
                  (sbtw (cuts.direction a.val) ((z - D.vertex v).arg : Real.Angle)
                    (cuts.direction b.val) ↔
                    sbtw ((x (r i) a - D.vertex v).arg : Real.Angle)
                      ((y i - D.vertex v).arg : Real.Angle)
                      ((x (r i) b - D.vertex v).arg : Real.Angle)) := by
  obtain ⟨limit, hlimit, hstar⟩ := h.exists_cut_paths_to_sphere hG hv
  obtain ⟨escape, hescape, hesc⟩ := h.exists_cut_complement_escape_radius hG
  obtain ⟨radius, hpos, hdisj, _, _⟩ :=
    h.exists_vertex_disks_avoiding_other_arcs hG isClosed_empty (fun _ _ => notMem_empty _)
  let R₀ := min limit (min escape (radius v))
  have hlim : R₀ ≤ limit := min_le_left _ _
  have hescLim : R₀ ≤ escape := (min_le_right _ _).trans (min_le_left _ _)
  have hradLim : R₀ ≤ radius v := (min_le_right _ _).trans (min_le_right _ _)
  let Small := Ioc (0 : ℝ) R₀
  have hstars (r : Small) := hstar r.val ⟨r.property.1, r.property.2.trans hlim⟩
  choose x hsphere δ hδ hδr hcompare using hstars
  have hclear (r : Small) (w : ℕ) (hw : w ∈ G.vertices) :
      D.vertex w ∉ sphere (D.vertex v) r.val := by
    intro hmem
    by_cases he : w = v
    · subst w
      exact r.property.1.ne (by simpa only [dist_self] using mem_sphere.mp hmem)
    · exact Set.disjoint_left.mp (hdisj w hw v hv he) (mem_closedBall_self (hpos w hw).le)
        (closedBall_subset_closedBall (r.property.2.trans hradLim) (sphere_subset_closedBall hmem))
  refine ⟨R₀, lt_min hlimit (lt_min hescape (hpos v hv)), x,
    hsphere, ?_⟩
  intro ι _ r ε hε
  obtain ⟨bound, hbound, hle⟩ :=
    Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) (fun i => hδ (r i))
  simp only [zero_add] at hle
  let ε' := min ε (min bound escape)
  let K := ⋃ i, sphere (D.vertex v) (r i).val
  have hK : IsClosed K := isClosed_iUnion_of_finite fun _ => isClosed_sphere
  have hKv (w : ℕ) (hw : w ∈ G.vertices) : D.vertex w ∉ K := by
    intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    exact hclear (r i) w hw hi
  obtain ⟨cuts, _, W, _, hsmall, _, hKW, hsupport, _, _, _, htransport, _⟩ :=
    h.exists_diskCuts_preserving_frontiers hG (lt_min hε (lt_min hbound hescape)) hK hKv
  have hcut (w : ℕ) (hw : w ∈ G.vertices) : cuts.radius w < ε' :=
    (hsmall w hw).1.trans_le (hsmall w hw).2
  have hcutEsc (w : ℕ) (hw : w ∈ G.vertices) : cuts.radius w ≤ escape :=
    (hcut w hw).le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨cuts, fun w hw => (hcut w hw).trans_le (min_le_left _ _), ?_⟩
  intro z hz hfree
  have exits (i : ι) : ∃ y ∈ sphere (D.vertex v) (r i).val,
      JoinedIn (cuts.supportᶜ ∩ closedBall (D.vertex v) (r i).val) z y ∧
      ∀ a b, a ≠ b →
        (sbtw (cuts.direction a.val) ((z - D.vertex v).arg : Real.Angle) (cuts.direction b.val) ↔
          sbtw ((x (r i) a - D.vertex v).arg : Real.Angle) ((y - D.vertex v).arg : Real.Angle)
            ((x (r i) b - D.vertex v).arg : Real.Angle)) := by
    have hlt : cuts.radius v < δ (r i) :=
      (hcut v hv).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (hle i).le))
    have hlt' := hlt.trans (hδr (r i))
    obtain ⟨y, hy, hj⟩ := hesc cuts hcutEsc v hv (r i).val
      ((r i).property.2.trans hescLim) z (closedBall_subset_closedBall hlt'.le hz) hfree
    obtain ⟨q, hq, hmeet, hqs, hfirst, hradial⟩ := hcompare (r i) cuts hlt
    exact cuts.exists_escape_preserving_contact_order hG hv hlt' q (fun d => (hsphere (r i) d).1)
      hq hmeet hqs hfirst hradial hz hy (hj.mono inter_subset_left)
  choose y hy hjoin horder using exits
  have hyW (i : ι) : y i ∈ W := hKW (mem_iUnion.mpr ⟨i, hy i⟩)
  have hyD (i : ι) : y i ∉ D.support := by
    intro hm
    have hmem : y i ∈ D.support ∩ W := ⟨hm, hyW i⟩
    rw [hsupport] at hmem
    exact (hjoin i).target_mem.1 hmem.1
  refine ⟨y, fun i => ⟨hy i, hyD i⟩, fun i j k hi hj => ?_, horder⟩
  have hjoin' (s : ι) (hs : (r s).val < (r k).val) :
      JoinedIn (ball (D.vertex v) (r k).val \ cuts.support) z (y s) :=
    (hjoin s).mono fun _ hm => ⟨mem_ball.mpr ((mem_closedBall.mp hm.2).trans_lt hs), hm.1⟩
  have hKk : sphere (D.vertex v) (r k).val ⊆ K :=
    subset_iUnion (fun s => sphere (D.vertex v) (r s).val) k
  have hball (s : ι) (hs : (r s).val < (r k).val) : y s ∈ W ∩ ball (D.vertex v) (r k).val :=
    ⟨hyW s, mem_ball.mpr ((mem_sphere.mp (hy s)).trans_lt hs)⟩
  exact (htransport _ _ hKk _ (hball i hi) (hyD i) _ (hball j hj) (hyD j)).mpr
    ((hjoin' i hi).symm.trans (hjoin' j hj))

/-- A single genus-zero rotation labels exits for every sector on any finite
family of sufficiently small circles about a vertex. For each labelled sector,
its exits join inside every ball in the family strictly containing both exits. -/
theorem IsEmbedding.exists_joined_vertex_sector_exits (h : D.IsEmbedding)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ η : RotationSystem G, η.NumericalGenusZero ∧ ∃ R > (0 : ℝ),
      ∃ x : Ioc (0 : ℝ) R → {d : G.Dart // d.vertex = v} → ℂ,
        (∀ r d, x r d ∈ Metric.sphere (D.vertex v) r.val ∩ D.support) ∧
        ∀ {ι : Type*} [Finite ι] (r : ι → Ioc (0 : ℝ) R),
          ∃ y : {d : G.Dart // d.vertex = v} → ι → ℂ,
            (∀ d i, y d i ∈ Metric.sphere (D.vertex v) (r i).val \ D.support) ∧
            (∀ d i j k, (r i).val < (r k).val → (r j).val < (r k).val →
              JoinedIn (Metric.ball (D.vertex v) (r k).val \ D.support) (y d i) (y d j)) ∧
            ∀ d i,
              let a : {d : G.Dart // d.vertex = v} :=
                ⟨η.rotate d.val, (η.vertex_rotate d.val).trans d.property⟩
              if η.rotate d.val = d.val then
                ((y d i - D.vertex v).arg : Real.Angle) ≠ (x (r i) d - D.vertex v).arg
              else sbtw ((x (r i) a - D.vertex v).arg : Real.Angle)
                ((y d i - D.vertex v).arg : Real.Angle)
                ((x (r i) d - D.vertex v).arg : Real.Angle) := by
  obtain ⟨ε, η, hε, hgenus, _, hrotation⟩ := h.exists_stable_diskCuts_rotation hG
  obtain ⟨R, hR, x, hx, hexits⟩ := h.exists_joined_vertex_circle_exits hG hv
  refine ⟨η, hgenus, R, hR, x, hx, ?_⟩
  intro ι _ r
  obtain ⟨cuts, hsmall, hcuts⟩ := hexits r ε hε
  have hpos (d : G.Dart) := cuts.radius_pos _ (vertex_mem hG d)
  choose sample hsample hangle _ using fun d =>
    cuts.exists_vertex_sector_sample h hG (hrotation cuts hsmall) d
      (R := cuts.radius d.vertex / 4) (by linarith [hpos d]) (by linarith [hpos d])
  let DartAt := {d : G.Dart // d.vertex = v}
  let prev (d : DartAt) : DartAt := ⟨η.rotate d.val, (η.vertex_rotate d.val).trans d.property⟩
  have hexit (d : DartAt) : ∃ y : ι → ℂ,
      (∀ i, y i ∈ Metric.sphere (D.vertex v) (r i).val \ D.support) ∧
      (∀ i j k, (r i).val < (r k).val → (r j).val < (r k).val →
        JoinedIn (Metric.ball (D.vertex v) (r k).val \ D.support) (y i) (y j)) ∧
      ∀ i, if η.rotate d.val = d.val then
        ((y i - D.vertex v).arg : Real.Angle) ≠ (x (r i) d - D.vertex v).arg
      else sbtw ((x (r i) (prev d) - D.vertex v).arg : Real.Angle)
        ((y i - D.vertex v).arg : Real.Angle) ((x (r i) d - D.vertex v).arg : Real.Angle) := by
    have hz : sample d.val ∈ Metric.ball (D.vertex v) (cuts.radius v / 4) \ cuts.support := by
      simpa only [d.property] using hsample d.val
    have hclosed : sample d.val ∈ Metric.closedBall (D.vertex v) (cuts.radius v) :=
      Metric.closedBall_subset_closedBall (by linarith [cuts.radius_pos v hv])
        (Metric.ball_subset_closedBall hz.1)
    obtain ⟨y, hy, hj, ho⟩ := hcuts _ hclosed hz.2
    refine ⟨y, hy, hj, fun i => ?_⟩
    by_cases hfix : η.rotate d.val = d.val
    · rw [ite_eq_left hfix]
      intro he
      have hnorm : ‖y i - D.vertex v‖ = ‖x (r i) d - D.vertex v‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, Metric.mem_sphere.mp (hy i).1,
          Metric.mem_sphere.mp (hx (r i) d).1]
      have harg := congrArg Real.Angle.toReal he
      have heq : y i = x (r i) d := sub_left_injective (Complex.ext_norm_arg hnorm
        (by simpa only [Complex.arg_coe_angle_toReal_eq_arg] using harg))
      exact (hy i).2 (heq.symm ▸ (hx (r i) d).2)
    · rw [ite_eq_right hfix]
      have hs := hangle d.val
      rw [DiskCuts.InVertexSector, ite_eq_right hfix, d.property] at hs
      exact (ho i (prev d) d (fun he => hfix (congrArg Subtype.val he))).mp hs
  choose y hy hj hsector using hexit
  exact ⟨y, hy, hj, hsector⟩

end Cslib.Complexity.Graph.ContinuousDrawing
