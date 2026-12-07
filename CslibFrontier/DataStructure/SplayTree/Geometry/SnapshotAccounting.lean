/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid

/-!
# Snapshot point counting and unit-width families

This module accounts for all points in a weakly visible history `G` over `X` by decomposing
nonoriginal points into first positive contacts, tied marks, and strictly visible points
(`tiedMarks`, `card_grid_le_twice_length_add_representatives`), and bounds all strictly visible
points by `X.length + twoDirectionProfile X 1 G`
(`card_representatives_le_length_add_twoDirectionProfile_one`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.tiedMarks`: nonoriginal points with a positive previous
  date that fail `IsStrictlyVisible`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.mem_tiedMarks`: membership characterization of
  `tiedMarks`.
* `card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks`,
  `Cslib.DataStructure.SplayTree.Geometry.card_grid_le_twice_length_add_representatives`:
  grid-size accounting bounds separating strictly visible points and tied marks.
* `card_representatives_le_length_add_twoDirectionProfile_one`:
  all strictly visible points are bounded by `X.length + twoDirectionProfile X 1 G`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-! ### Positive-row snapshot point counting -/

private def nonoriginalsWithoutSource {n : ℕ} (X : List (Fin n)) (G : History n) :
    Finset (Point n) :=
  G.filter fun p => p ∉ initialGrid X ∧ colHeightBelow G p.1 p.2 = 0

private theorem card_nonoriginalsWithoutSource_le_keyCount {n : ℕ} {X : List (Fin n)}
    {G : History n} (hG : WeaklyVisible X G) :
    (nonoriginalsWithoutSource X G).card ≤ n := by
  have hbefore (p q : Point n) (hp : p ∈ nonoriginalsWithoutSource X G)
      (hq : q ∈ nonoriginalsWithoutSource X G) (hkey : p.1 = q.1) (hrow : p.2 < q.2) : False := by
    have hpG := (Finset.mem_filter.mp hp).1
    have hq0 := (Finset.mem_filter.mp hq).2.2
    have hpos := (hG.row_bounds hpG).1
    have hmem : (q.1, p.2) ∈ G := by rw [← hkey]; exact hpG
    have hle : p.2 ≤ colHeightBelow G q.1 q.2 := le_colHeightBelow_of_mem hmem hrow
    omega
  have hinj : Set.InjOn Prod.fst (↑(nonoriginalsWithoutSource X G) : Set (Point n)) := by
    intro p hp q hq hkey
    rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
    · exact (hbefore p q hp hq hkey hlt).elim
    · exact Prod.ext hkey heq
    · exact (hbefore q p hq hp hkey.symm hgt).elim
  calc
    _ = ((nonoriginalsWithoutSource X G).image Prod.fst).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ n := by
      simpa only [Fintype.card_fin] using
        Finset.card_le_univ ((nonoriginalsWithoutSource X G).image Prod.fst)

open scoped Classical in
/-- Nonoriginal points of `G` with a positive previous date that fail `IsStrictlyVisible X G`. -/
noncomputable def tiedMarks {n : ℕ} (X : List (Fin n)) (G : History n) : Finset (Point n) :=
  G.filter fun p =>
    p ∉ initialGrid X ∧ 0 < colHeightBelow G p.1 p.2 ∧ ¬ IsStrictlyVisible X G p

@[simp] theorem mem_tiedMarks {n : ℕ} {X : List (Fin n)} {G : History n} {p : Point n} :
    p ∈ tiedMarks X G ↔
      p ∈ G ∧ p ∉ initialGrid X ∧ 0 < colHeightBelow G p.1 p.2 ∧ ¬ IsStrictlyVisible X G p := by
  classical
  exact Finset.mem_filter

/-- Count strictly visible and tied marks separately after allowing each key its first nonoriginal
mark. -/
theorem card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks {n : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) :
    G.card ≤ X.length + n + (strictlyVisible X G).card + (tiedMarks X G).card := by
  classical
  have hsub : G ⊆ initialGrid X ∪ nonoriginalsWithoutSource X G ∪
      strictlyVisible X G ∪ tiedMarks X G := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, nonoriginalsWithoutSource,
      mem_strictlyVisible, mem_tiedMarks]
    have hnonneg : 0 ≤ colHeightBelow G p.1 p.2 := colHeightBelow_nonneg _ _ _
    by_cases hi : p ∈ initialGrid X
    · exact Or.inl (Or.inl (Or.inl hi))
    by_cases hrep : IsStrictlyVisible X G p
    · exact Or.inl (Or.inr ⟨hp, hrep⟩)
    by_cases hpos : 0 < colHeightBelow G p.1 p.2
    · exact Or.inr ⟨hp, hi, hpos, hrep⟩
    · exact Or.inl (Or.inl (Or.inr ⟨hp, hi, by omega⟩))
  have ha := Finset.card_union_le (initialGrid X) (nonoriginalsWithoutSource X G)
  have hb := Finset.card_union_le (initialGrid X ∪ nonoriginalsWithoutSource X G)
    (strictlyVisible X G)
  have hc := Finset.card_union_le
    (initialGrid X ∪ nonoriginalsWithoutSource X G ∪ strictlyVisible X G) (tiedMarks X G)
  rw [card_initialGrid] at ha
  have hd := card_nonoriginalsWithoutSource_le_keyCount hG
  exact (Finset.card_le_card hsub).trans (hc.trans (Nat.add_le_add_right
    (hb.trans (Nat.add_le_add_right (ha.trans (Nat.add_le_add_left hd _)) _)) _))

/-- The positive-grid cost pays for at most one original per request, at most one nonoriginal
without a positive predecessor per key, and the remaining strictly visible points. -/
private theorem card_grid_le_length_add_keyCount_add_representatives {n : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    (hstrict : ∀ p ∈ G, p ∉ initialGrid X → 0 < colHeightBelow G p.1 p.2 →
      IsStrictlyVisible X G p) :
    G.card ≤ X.length + n + (strictlyVisible X G).card := by
  have hempty : tiedMarks X G = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hg, hi, hpos, hnon⟩ := mem_tiedMarks.mp hp
    exact hnon (hstrict p hg hi hpos)
  simpa [hempty] using card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks hG

theorem card_grid_le_twice_length_add_representatives {n : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (hstrict : ∀ p ∈ G, p ∉ initialGrid X → 0 < colHeightBelow G p.1 p.2 →
      IsStrictlyVisible X G p) :
    G.card ≤ 2 * X.length + (strictlyVisible X G).card := by
  have h := card_grid_le_length_add_keyCount_add_representatives hG hstrict
  omega

/-! ### Initial unit-width representative families -/

open scoped Classical in
/-- Strictly visible points whose previous point in `G` is nonoriginal. -/
private noncomputable def nonoriginalSourceRepresentatives {n : ℕ} (X : List (Fin n))
    (G : History n) : Finset (Point n) :=
  (strictlyVisible X G).filter fun p => colPred G p ∉ initialGrid X

private theorem mem_nonoriginalSourceRepresentatives {n : ℕ} {X : List (Fin n)} {G : History n}
    {p : Point n} :
    p ∈ nonoriginalSourceRepresentatives X G ↔
      p ∈ strictlyVisible X G ∧ colPred G p ∉ initialGrid X := by
  classical
  simp [nonoriginalSourceRepresentatives]

private theorem strictlyVisible_row_pos {n : ℕ} {X : List (Fin n)} {G : History n}
    {p : Point n} (hp : p ∈ strictlyVisible X G) : 0 < p.2 := by
  obtain ⟨_, _, _, hrow, _⟩ := mem_strictlyVisible.mp hp
  omega

private theorem strictlyVisible_strictRecord {n : ℕ} {X : List (Fin n)} {G : History n}
    {p : Point n} (hp : p ∈ strictlyVisible X G) :
    StrictPreviousRecord G (accessColAt X p) p.1 p.2 := by
  obtain ⟨_, i, hi, hrow, hrec⟩ := mem_strictlyVisible.mp hp
  rwa [accessColAt_eq_getElem X hi hrow]

private theorem source_eq_of_unit_vertex_eq {n : ℕ} {X : List (Fin n)} {G : History n}
    {p q : Point n} (hp : p ∈ strictlyVisible X G) (hq : q ∈ strictlyVisible X G)
    (hv : sourceVertex X 1 G p = sourceVertex X 1 G q) :
    colHeightBelow G p.1 p.2 = colHeightBelow G q.1 q.2 := by
  have hp0 : 0 < colHeightBelow G p.1 p.2 := (strictlyVisible_strictRecord hp).2.1
  have hq0 : 0 < colHeightBelow G q.1 q.2 := (strictlyVisible_strictRecord hq).2.1
  have hband : uniformTimeBand 1 (colHeightBelow G p.1 p.2) =
      uniformTimeBand 1 (colHeightBelow G q.1 q.2) := congrArg Prod.fst hv
  simp only [uniformTimeBand, Nat.div_one] at hband
  omega

private theorem site_eq_of_unit_vertex_and_key_band_eq {n : ℕ} {X : List (Fin n)} {G : History n}
    {p q : Point n} (hp : p ∈ strictlyVisible X G) (hq : q ∈ strictlyVisible X G)
    (hv : sourceVertex X 1 G p = sourceVertex X 1 G q)
    (hk : uniformKeyBand 1 p.1 = uniformKeyBand 1 q.1) : p = q := by
  have hcol : p.1 = q.1 := Fin.ext (by simpa only [uniformKeyBand, Nat.div_one] using hk)
  exact colPred_injOn G
    ⟨(mem_strictlyVisible.mp hp).1, strictlyVisible_row_pos hp⟩
    ⟨(mem_strictlyVisible.mp hq).1, strictlyVisible_row_pos hq⟩
    (Prod.ext hcol (source_eq_of_unit_vertex_eq hp hq hv))

private theorem unit_rays_disjoint {n : ℕ} {X : List (Fin n)} {G : History n}
    {p q : Point n} (hp : p ∈ strictlyVisible X G) (hq : q ∈ strictlyVisible X G)
    (hpq : p ≠ q) (hv : sourceVertex X 1 G p = sourceVertex X 1 G q) :
    RightRaysDisjoint X p q := by
  have hsource := source_eq_of_unit_vertex_eq hp hq hv
  have hcolne : p.1 ≠ q.1 := fun hcol =>
    hpq (site_eq_of_unit_vertex_and_key_band_eq hp hq hv (congrArg (uniformKeyBand 1) hcol))
  have hpRec := strictlyVisible_strictRecord hp
  have hqRec := strictlyVisible_strictRecord hq
  have hpMem := colHeightBelow_mem_of_pos hpRec.2.1
  have hqMem := colHeightBelow_mem_of_pos hqRec.2.1
  have hpSource : (p.1, colHeightBelow G q.1 q.2) ∈ G := hsource ▸ hpMem.1
  have hqSource : (q.1, colHeightBelow G p.1 p.2) ∈ G := hsource.symm ▸ hqMem.1
  have hpLt : colHeightBelow G p.1 p.2 < p.2 :=
    colHeightBelow_lt_of_all_lt (strictlyVisible_row_pos hp)
  have hqLt : colHeightBelow G q.1 q.2 < q.2 :=
    colHeightBelow_lt_of_all_lt (strictlyVisible_row_pos hq)
  rcases lt_or_gt_of_ne hcolne with hpqcol | hqpcol
  · exact Or.inl (right_representatives_separated hpqcol hpSource hqLt rfl hqRec).le
  · exact Or.inr (right_representatives_separated hqpcol hqSource hpLt rfl hpRec).le

open scoped Classical in
/-- Strictly visible points with nonoriginal sources lying strictly right of their raw access. -/
private noncomputable def initialCoarseFamily {n : ℕ} (X : List (Fin n)) (G : History n) :
    Finset (Point n) :=
  (nonoriginalSourceRepresentatives X G).filter fun p => accessColAt X p < p.1

private theorem mem_initialCoarseFamily {n : ℕ} {X : List (Fin n)} {G : History n}
    {p : Point n} :
    p ∈ initialCoarseFamily X G ↔
      p ∈ nonoriginalSourceRepresentatives X G ∧ accessColAt X p < p.1 := by
  classical
  exact Finset.mem_filter

private theorem initialCoarseFamily_admissible {n : ℕ} (X : List (Fin n)) (G : History n) :
    IsCoarseRightwardFamily X 1 G (initialCoarseFamily X G) := by
  classical
  have hsite : ∀ p ∈ initialCoarseFamily X G, p ∈ strictlyVisible X G := fun p hp =>
    (mem_nonoriginalSourceRepresentatives.mp (mem_initialCoarseFamily.mp hp).1).1
  refine ⟨by decide, hsite, fun p hp => (mem_initialCoarseFamily.mp hp).2, ?_, ?_, ?_, ?_⟩
  · intro p hp hocc
    have hrep := hsite p hp
    have hnot := (mem_nonoriginalSourceRepresentatives.mp (mem_initialCoarseFamily.mp hp).1).2
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hocc
    unfold sourceCell at heq
    have hcol : q.1 = p.1 := Fin.ext
      (by simpa only [uniformKeyBand, Nat.div_one] using congrArg Prod.fst heq)
    have hqPos : 0 < q.2 := lt_of_lt_of_le zero_lt_one (row_bounds_of_mem_initialGrid hq).1
    have hpPos : 0 < colHeightBelow G p.1 p.2 := (strictlyVisible_strictRecord hrep).2.1
    have hband : uniformTimeBand 1 q.2 = uniformTimeBand 1 (colHeightBelow G p.1 p.2) :=
      congrArg Prod.snd heq
    simp only [uniformTimeBand, Nat.div_one] at hband
    have hrow : q.2 = colHeightBelow G p.1 p.2 := by omega
    exact hnot ((Prod.ext hcol hrow : q = colPred G p) ▸ hq)
  · intro p hp
    have hrep := hsite p hp
    have hspos : 0 < colHeightBelow G p.1 p.2 := (strictlyVisible_strictRecord hrep).2.1
    have hlt : colHeightBelow G p.1 p.2 < p.2 :=
      colHeightBelow_lt_of_all_lt (strictlyVisible_row_pos hrep)
    simp only [sourceBand, uniformTimeBand, Nat.div_one]
    omega
  · intro p hp q hq hpq hv
    exact unit_rays_disjoint (hsite p hp) (hsite q hq) hpq hv
  · intro p hp q hq hv hk
    exact site_eq_of_unit_vertex_and_key_band_eq (hsite p hp) (hsite q hq) hv hk

private theorem card_leftwardNonoriginal_eq_reflect {n : ℕ} (X : List (Fin n)) (G : History n) :
    ((nonoriginalSourceRepresentatives X G).filter fun p => p.1 < accessColAt X p).card =
      (initialCoarseFamily (X.map Fin.rev) (reflectHistory G)).card := by
  refine Finset.card_bij (fun p _ => reflectPoint p) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hvis, hnot⟩ := mem_nonoriginalSourceRepresentatives.mp hmem
    refine mem_initialCoarseFamily.mpr ⟨mem_nonoriginalSourceRepresentatives.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [strictlyVisible_reflectHistory]
      exact Finset.mem_image_of_mem _ hvis
    · intro hgrid
      rw [initialGrid_reflect] at hgrid
      apply hnot
      have heq : reflectPoint (colPred G p) = colPred (reflectHistory G) (reflectPoint p) :=
        Prod.ext rfl (colHeightBelow_reflectHistory G p.1 p.2).symm
      rw [← heq, mem_reflectHistory] at hgrid
      exact hgrid
    · rw [accessColAt_reflect, reflectPoint]
      exact Fin.rev_lt_rev.mpr hlt
  · intro p _ q _ heq
    exact reflectPoint_injective n heq
  · intro q hq
    obtain ⟨p, rfl⟩ := Function.Involutive.surjective reflectPoint_reflectPoint q
    obtain ⟨hmem, hlt⟩ := mem_initialCoarseFamily.mp hq
    obtain ⟨hvis, hnot⟩ := mem_nonoriginalSourceRepresentatives.mp hmem
    refine ⟨p, Finset.mem_filter.mpr ⟨mem_nonoriginalSourceRepresentatives.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · rw [strictlyVisible_reflectHistory, mem_reflectHistory] at hvis
      exact hvis
    · intro hgrid
      apply hnot
      rw [initialGrid_reflect]
      have heq : colPred (reflectHistory G) (reflectPoint p) = reflectPoint (colPred G p) :=
        Prod.ext rfl (colHeightBelow_reflectHistory G p.1 p.2)
      rw [heq, mem_reflectHistory]
      exact hgrid
    · rw [accessColAt_reflect, reflectPoint] at hlt
      exact Fin.rev_lt_rev.mp hlt

/-- The two width-one admissible families cover all strictly visible points with nonoriginal
sources. -/
private theorem card_nonoriginalSourceRepresentatives_le_twoDirectionProfile_one {n : ℕ}
    (X : List (Fin n)) (G : History n) :
    (nonoriginalSourceRepresentatives X G).card ≤ twoDirectionProfile X 1 G := by
  classical
  have hsplit : (nonoriginalSourceRepresentatives X G).card =
      (initialCoarseFamily X G).card +
        ((nonoriginalSourceRepresentatives X G).filter fun p => p.1 < accessColAt X p).card := by
    have hcompl : (nonoriginalSourceRepresentatives X G).filter (fun p => p.1 < accessColAt X p) =
        (nonoriginalSourceRepresentatives X G).filter fun p => ¬ accessColAt X p < p.1 := by
      ext p
      simp only [Finset.mem_filter]
      refine and_congr_right fun hp => ?_
      have hne : p.1 ≠ accessColAt X p :=
        (strictlyVisible_strictRecord (mem_nonoriginalSourceRepresentatives.mp hp).1).1
      omega
    rw [hcompl]
    exact (Finset.card_filter_add_card_filter_not _).symm
  have hright : (initialCoarseFamily X G).card ≤ rightwardProfile X 1 G :=
    Finset.le_sup (f := Finset.card)
      (mem_rightwardFamilies.mpr (initialCoarseFamily_admissible X G))
  have hleft : (initialCoarseFamily (X.map Fin.rev) (reflectHistory G)).card ≤
      rightwardProfile (X.map Fin.rev) 1 (reflectHistory G) :=
    Finset.le_sup (f := Finset.card)
      (mem_rightwardFamilies.mpr
        (initialCoarseFamily_admissible (X.map Fin.rev) (reflectHistory G)))
  rw [hsplit, card_leftwardNonoriginal_eq_reflect, twoDirectionProfile]
  exact Nat.add_le_add hright hleft

/-- Each original can be the exact source of at most one strictly visible point. -/
private theorem card_representatives_le_length_add_nonoriginalSourceRepresentatives {n : ℕ}
    (X : List (Fin n)) (G : History n) :
    (strictlyVisible X G).card ≤ X.length + (nonoriginalSourceRepresentatives X G).card := by
  classical
  let O := (strictlyVisible X G).filter fun p => colPred G p ∈ initialGrid X
  have hO : O.card ≤ (initialGrid X).card := by
    apply Finset.card_le_card_of_injOn (colPred G)
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp q hq heq
      have hp' := (Finset.mem_filter.mp hp).1
      have hq' := (Finset.mem_filter.mp hq).1
      exact colPred_injOn G ⟨(mem_strictlyVisible.mp hp').1, strictlyVisible_row_pos hp'⟩
        ⟨(mem_strictlyVisible.mp hq').1, strictlyVisible_row_pos hq'⟩ heq
  have hsplit : O.card + (nonoriginalSourceRepresentatives X G).card =
      (strictlyVisible X G).card :=
    Finset.card_filter_add_card_filter_not _
  rw [card_initialGrid] at hO
  omega

/-- All strictly visible points are bounded by `X.length + twoDirectionProfile X 1 G`. -/
theorem card_representatives_le_length_add_twoDirectionProfile_one {n : ℕ}
    (X : List (Fin n)) (G : History n) :
    (strictlyVisible X G).card ≤ X.length + twoDirectionProfile X 1 G :=
  (card_representatives_le_length_add_nonoriginalSourceRepresentatives X G).trans
    (Nat.add_le_add_left (card_nonoriginalSourceRepresentatives_le_twoDirectionProfile_one X G) _)

end Cslib.DataStructure.SplayTree.Geometry
