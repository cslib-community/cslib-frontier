/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.Foundations.Combinatorics.IntervalBundling
import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGridCounting

/-!
# Dated barriers, extended representative rays, and parent interval bundling

This module provides dated-barrier capture for weakly visible histories, ray separation and
empty-slab predicates, doubled-integer extended rightward rays, greedy interval bundlings at each
parent source vertex preserving `IsCoarseRightwardFamily` and child-time-band injectivity, and
dated-barrier contact charging for interior shared bundles.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.NoOriginalInSlab`: absence of any point of
  `initialGrid X` in `(lo, hi]` with key inside `keyBetween a e`.
* `Cslib.DataStructure.SplayTree.Geometry.extendedRepresentativeLeft`,
  `Cslib.DataStructure.SplayTree.Geometry.extendedRepresentativeRight`: doubled integer endpoints
  of a point's extended rightward ray.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.exists_touch_in_earlier_slab`: dated-barrier capture for
  weakly visible histories.
* `Cslib.DataStructure.SplayTree.Geometry.right_representatives_separated`,
  `Cslib.DataStructure.SplayTree.Geometry.raw_between_of_rightRaysDisjoint`: ray separation and
  containment lemmas.
* `Cslib.DataStructure.SplayTree.Geometry.sourceBand_mul`: coarsening division identity for
  `sourceBand`.
* `Cslib.DataStructure.SplayTree.Geometry.exists_parent_intervalBundling`: greedy interval
  bundling at a parent source vertex.
* `Cslib.DataStructure.SplayTree.Geometry.outgoing_strictlyVisible_eq_of_key_eq`,
  `Cslib.DataStructure.SplayTree.Geometry.exists_touch_of_interior_shared_bundle`: uniqueness of
  outgoing points across a slab and dated-barrier touch for interior shared bundles.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib

/-! ### Dated barriers and ray separation -/

private theorem raw_between_of_dated_barriers {n : ℕ} {G : History n}
    {a e x raw : Fin n} {lo ta te t : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ G) (he : (e, te) ∈ G)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hat : ta < t) (het : te < t)
    (habsent : ∀ v, lo ≤ v → v < t → (x, v) ∉ G)
    (hvisible : WeakPreviousRecord G raw x t) :
    a ≤ raw ∧ raw ≤ e := by
  have hheight : colHeightBelow G x t < lo := by
    by_contra h
    obtain ⟨hmem, hlt⟩ := colHeightBelow_mem_of_pos (by omega : 0 < colHeightBelow G x t)
    exact habsent _ (by omega) hlt hmem
  constructor
  · by_contra h
    have hra : raw < a := lt_of_not_ge h
    have hkey : keyBetween raw x a := by
      simp only [keyBetween, min_eq_left (le_of_lt (lt_trans hra hax)),
        max_eq_right (le_of_lt (lt_trans hra hax))]
      exact ⟨le_of_lt hra, le_of_lt hax⟩
    have hle := (le_colHeightBelow_of_mem ha hat).trans (hvisible a hkey)
    omega
  · by_contra h
    have her : e < raw := lt_of_not_ge h
    have hkey : keyBetween raw x e := by
      simp only [keyBetween, min_eq_right (le_of_lt (lt_trans hxe her)),
        max_eq_left (le_of_lt (lt_trans hxe her))]
      exact ⟨le_of_lt hxe, le_of_lt her⟩
    have hle := (le_colHeightBelow_of_mem he het).trans (hvisible e hkey)
    omega

private theorem not_mem_after_slab_of_dated_barriers {n : ℕ} {G : History n}
    (raw : ℤ → Fin n)
    (hvisible : ∀ p ∈ G, p.1 ≠ raw p.2 → WeakPreviousRecord G (raw p.2) p.1 p.2)
    {a e x : Fin n} {lo hi ta te t : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ G) (he : (e, te) ∈ G)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hahi : ta ≤ hi) (hehi : te ≤ hi)
    (habsent : ∀ v, lo ≤ v → v ≤ hi → (x, v) ∉ G)
    (hraw : ∀ v, hi < v → v ≤ t → ¬ (a ≤ raw v ∧ raw v ≤ e))
    (hht : hi < t) :
    (x, t) ∉ G := by
  classical
  intro hxt
  let V := (colRowsBelow G x (t + 1)).filter (lo ≤ ·)
  have hV : V.Nonempty := ⟨t, Finset.mem_filter.mpr
    ⟨mem_colRowsBelow.mpr ⟨hxt, by omega⟩, by omega⟩⟩
  let v := V.min' hV
  obtain ⟨hvrows, hlov⟩ := Finset.mem_filter.mp (Finset.min'_mem V hV)
  obtain ⟨hxv, hvt⟩ := mem_colRowsBelow.mp hvrows
  have hhiv : hi < v := by
    by_contra h
    exact habsent v hlov (by omega) hxv
  have hfirst : ∀ u, lo ≤ u → u < v → (x, u) ∉ G := by
    intro u hlou huv hxu
    have huV : u ∈ V := Finset.mem_filter.mpr ⟨mem_colRowsBelow.mpr ⟨hxu, by omega⟩, hlou⟩
    have := Finset.min'_le V _ huV
    omega
  have hxraw : x ≠ raw v := by
    intro heq
    apply hraw v hhiv (by omega)
    rw [← heq]
    exact ⟨le_of_lt hax, le_of_lt hxe⟩
  apply hraw v hhiv (by omega)
  exact raw_between_of_dated_barriers hlo hax hxe ha he hloa hloe
    (by omega) (by omega) hfirst (hvisible (x, v) hxv hxraw)

/-- Representatives with the same source date have separated rightward rays: a source point at `x`
blocks every raw at or left of `x` from strictly seeing a farther representative `y > x`. -/
theorem right_representatives_separated {n : ℕ} {G : History n}
    {raw x y : Fin n} {s t : ℤ}
    (hxy : x < y) (hsource : (x, s) ∈ G) (hst : s < t)
    (hydate : colHeightBelow G y t = s)
    (hyrecord : StrictPreviousRecord G raw y t) :
    x < raw := by
  by_contra h
  have hrawx : raw ≤ x := le_of_not_gt h
  have hrawy : raw < y := lt_of_le_of_lt hrawx hxy
  have hkey : keyBetween raw y x := by
    simpa only [keyBetween, min_eq_left (le_of_lt hrawy),
      max_eq_right (le_of_lt hrawy)] using And.intro hrawx (le_of_lt hxy)
  have hlt := hyrecord.2.2 x hkey (ne_of_lt hxy)
  have hle := le_colHeightBelow_of_mem hsource hst
  omega

/-- Two disjoint rightward rays ending at increasing keys force the raw of the farther ray between
the two target keys. -/
theorem raw_between_of_rightRaysDisjoint {n : ℕ} {X : List (Fin n)}
    {p q : Point n} (hp : accessColAt X p < p.1) (hq : accessColAt X q < q.1)
    (hpq : p.1 < q.1) (hdisj : RightRaysDisjoint X p q) :
    p.1 ≤ accessColAt X q ∧ accessColAt X q < q.1 := by
  refine ⟨?_, hq⟩
  rcases hdisj with h | h
  · exact h
  · exact (not_le_of_gt (lt_trans hp hpq) h).elim

/-- Absence of any original access in the half-open time slab `(lo, hi]` and closed key bracket
`keyBetween a e`. -/
@[expose] def NoOriginalInSlab {n : ℕ} (X : List (Fin n)) (lo hi : ℤ) (a e : Fin n) : Prop :=
  ∀ p ∈ initialGrid X, lo < p.2 → p.2 ≤ hi → ¬ keyBetween a e p.1

private theorem exists_accessRowIndex {n : ℕ} {X : List (Fin n)} {t : ℤ}
    (hlo : 1 ≤ t) (hhi : t ≤ X.length) :
    ∃ k : ℕ, k < X.length ∧ t = ((k + 1 : ℕ) : ℤ) :=
  ⟨(t - 1).toNat, by omega, by omega⟩

/-- Dated-barrier capture specialized to any weakly visible history `G`. -/
theorem exists_touch_in_earlier_slab {n : ℕ} {X : List (Fin n)} {G : History n}
    (hG : WeaklyVisible X G) {a e x : Fin n} {lo hi ta te u : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ G) (he : (e, te) ∈ G)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hahi : ta ≤ hi) (hehi : te ≤ hi)
    (hxu : (x, u) ∈ G) (hhiu : hi < u)
    (hempty : NoOriginalInSlab X hi u a e) :
    ∃ v, lo ≤ v ∧ v ≤ hi ∧ (x, v) ∈ G := by
  by_contra hnot
  have habsent : ∀ v, lo ≤ v → v ≤ hi → (x, v) ∉ G :=
    fun v hvlo hvhi hv => hnot ⟨v, hvlo, hvhi, hv⟩
  have hraw : ∀ v, hi < v → v ≤ u →
      ¬ (a ≤ accessColAt X (x, v) ∧ accessColAt X (x, v) ≤ e) := by
    intro v hhiv hvu hkey
    have hvlo : 1 ≤ v := by omega
    have hvhi := hvu.trans (hG.row_bounds hxu).2
    obtain ⟨k, hk, hrow⟩ := exists_accessRowIndex (X := X) hvlo hvhi
    have hmem : (accessColAt X (x, v), v) ∈ initialGrid X := by
      rw [accessColAt_eq_getElem X hk hrow, hrow]
      exact mem_initialGrid_iff.mpr ⟨k, hk, rfl⟩
    apply hempty _ hmem hhiv hvu
    simpa only [keyBetween, min_eq_left (le_of_lt (lt_trans hax hxe)),
      max_eq_right (le_of_lt (lt_trans hax hxe))] using hkey
  have hvisible : ∀ p ∈ G, p.1 ≠ accessColAt X (x, p.2) →
      WeakPreviousRecord G (accessColAt X (x, p.2)) p.1 p.2 := by
    intro p hp hne
    obtain ⟨k, hk, ht, hdom⟩ := hG p hp
    rw [accessColAt_eq_getElem X hk (p := (x, p.2)) ht] at hne ⊢
    exact hdom hne
  exact not_mem_after_slab_of_dated_barriers (fun v => accessColAt X (x, v))
    hvisible hlo hax hxe ha he hloa hloe hahi hehi habsent hraw hhiu hxu

/-! ### Extended representative rays -/

/-- Twice the ray's left endpoint, extended to half a key before its parent band's first key.
Integer coordinates avoid boundary exceptions at the first key band. -/
@[expose] def extendedRepresentativeLeft {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (p : Point n) : ℤ :=
  min (2 * (accessColAt X p).val)
    (2 * ((uniformKeyBand W p.1 * W : ℕ) : ℤ) - 1)

/-- Twice the ray's right endpoint. -/
@[expose] def extendedRepresentativeRight {n : ℕ} (p : Point n) : ℤ := 2 * p.1.val

theorem extendedRepresentative_proper {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (p : Point n) : extendedRepresentativeLeft X W p < extendedRepresentativeRight p := by
  have hband : ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ≤ p.1.val := by
    exact_mod_cast Nat.div_mul_le_self p.1.val W
  unfold extendedRepresentativeLeft extendedRepresentativeRight
  exact lt_of_le_of_lt (min_le_right _ _) (by omega)

private theorem extendedRepresentative_contains_first {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (p : Point n) :
    extendedRepresentativeLeft X W p < 2 * ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ∧
      2 * ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ≤ extendedRepresentativeRight p := by
  have hband : ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ≤ p.1.val := by
    exact_mod_cast Nat.div_mul_le_self p.1.val W
  unfold extendedRepresentativeLeft extendedRepresentativeRight
  exact ⟨lt_of_le_of_lt (min_le_right _ _) (by omega), by omega⟩

private theorem rightRaysDisjoint_of_extended {n : ℕ} {X : List (Fin n)} {W : ℕ}
    {p q : Point n}
    (h : extendedRepresentativeRight p ≤ extendedRepresentativeLeft X W q ∨
      extendedRepresentativeRight q ≤ extendedRepresentativeLeft X W p) :
    RightRaysDisjoint X p q := by
  rcases h with h | h
  · left
    have h' := h.trans (min_le_left _ _)
    change 2 * (p.1.val : ℤ) ≤ 2 * ((accessColAt X q).val : ℤ) at h'
    exact_mod_cast (by omega : (p.1.val : ℤ) ≤ (accessColAt X q).val)
  · right
    have h' := h.trans (min_le_left _ _)
    change 2 * (q.1.val : ℤ) ≤ 2 * ((accessColAt X p).val : ℤ) at h'
    exact_mod_cast (by omega : (q.1.val : ℤ) ≤ (accessColAt X p).val)

private theorem extendedRepresentative_disjoint {n : ℕ} {X : List (Fin n)}
    {W : ℕ} (hW : 0 < W) {p q : Point n}
    (hp : accessColAt X p < p.1) (hq : accessColAt X q < q.1)
    (hdisj : RightRaysDisjoint X p q)
    (hband : uniformKeyBand W p.1 ≠ uniformKeyBand W q.1) :
    extendedRepresentativeRight p ≤ extendedRepresentativeLeft X W q ∨
      extendedRepresentativeRight q ≤ extendedRepresentativeLeft X W p := by
  have hforward : ∀ a b : Point n, accessColAt X b < b.1 →
      a.1 ≤ accessColAt X b → uniformKeyBand W a.1 ≠ uniformKeyBand W b.1 →
      extendedRepresentativeRight a ≤ extendedRepresentativeLeft X W b := by
    intro a b hb hab hne
    have habkey : a.1 < b.1 := lt_of_le_of_lt hab hb
    have hdivlt : a.1.val / W < b.1.val / W :=
      lt_of_le_of_ne (uniformKeyBand_monotone W habkey.le) hne
    have hbefore' : (a.1.val : ℤ) < ((uniformKeyBand W b.1 * W : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul hW).mp hdivlt
    have hab' : (a.1.val : ℤ) ≤ (accessColAt X b).val := by exact_mod_cast hab
    unfold extendedRepresentativeLeft extendedRepresentativeRight
    exact le_min (by omega) (by omega)
  rcases hdisj with h | h
  · exact Or.inl (hforward p q hq h hband)
  · exact Or.inr (hforward q p hp h hband.symm)

/-! ### Parent interval bundling and dated-barrier charge -/

/-- Coarsening band width by factor `d` divides `sourceBand G D p` by `d`. -/
theorem sourceBand_mul {n : ℕ} (G : History n) (D d : ℕ) (p : Point n) :
    sourceBand G (D * d) p = sourceBand G D p / d := by
  simp only [sourceBand, uniformTimeBand_mul]

/-- In each fixed child time band, one empty parent gap has only one child source gap. Both empty
parent cells are explicit because a child empty cell may become occupied after coarsening. -/
theorem child_vertex_eq_of_parent_vertex_eq {n : ℕ} {X : List (Fin n)} {G : History n}
    {D d : ℕ} {p q : Point n}
    (hp : (uniformKeyBand (D * d) p.1, sourceBand G (D * d) p) ∉
      uniformOccupied X (D * d))
    (hq : (uniformKeyBand (D * d) q.1, sourceBand G (D * d) q) ∉
      uniformOccupied X (D * d))
    (hchild : sourceBand G D p = sourceBand G D q)
    (hparent : sourceVertex X (D * d) G p = sourceVertex X (D * d) G q) :
    sourceVertex X D G p = sourceVertex X D G q := by
  have hparentRow : sourceBand G (D * d) p = sourceBand G (D * d) q := congrArg Prod.fst hparent
  have hparentGap := congrArg Prod.snd hparent
  have hgap : SameEmptyGap (uniformOccupied X (D * d))
      (sourceBand G (D * d) p)
      (uniformKeyBand (D * d) p.1) (uniformKeyBand (D * d) q.1) := by
    refine ⟨hp, ?_, ?_⟩
    · simpa only [hparentRow] using hq
    · simpa only [sourceVertex, hparentRow] using hparentGap
  rw [uniformOccupied_mul, uniformKeyBand_mul, uniformKeyBand_mul, sourceBand_mul] at hgap
  have hchildGap := sameEmptyGap_of_image_refinement (uniformOccupied X D)
    (fun j : ℕ => j / d) (fun j : ℕ => j / d) (fun _ _ h => Nat.div_le_div_right h) hgap
  apply Prod.ext hchild
  simpa only [sourceVertex, hchild] using hchildGap.2.2

/-- Extended intervals in one parent vertex with the same child time band are disjoint after taking
one target per child vertex and parent key band. -/
theorem extendedRepresentative_disjoint_of_same_parent_child {n : ℕ} {X : List (Fin n)}
    {G : History n} {D d : ℕ} {E : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, sourceBand G (D * d) p) ∉
        uniformOccupied X (D * d))
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      sourceVertex X D G p = sourceVertex X D G q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q)
    {p q : Point n} (hp : p ∈ E) (hq : q ∈ E) (hpq : p ≠ q)
    (hparent : sourceVertex X (D * d) G p = sourceVertex X (D * d) G q)
    (hchild : sourceBand G D p = sourceBand G D q) :
    extendedRepresentativeRight p ≤ extendedRepresentativeLeft X (D * d) q ∨
      extendedRepresentativeRight q ≤ extendedRepresentativeLeft X (D * d) p := by
  have hv := child_vertex_eq_of_parent_vertex_eq (hempty p hp) (hempty q hq) hchild hparent
  exact extendedRepresentative_disjoint (Nat.mul_pos hE.width_pos hd)
    (hE.rightward p hp) (hE.rightward q hq) (hE.rays_disjoint p hp q hq hpq hv)
    (fun h => hpq (hbandInj p hp q hq hv h))

/-- At one parent source vertex, greedily bundle the actual extended rays. The selected actual
representatives satisfy both parent-family conditions, and each child time band contributes at
most one interval to each bundle. -/
theorem exists_parent_intervalBundling {n : ℕ} {X : List (Fin n)} {G : History n}
    {D d : ℕ} {E : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, sourceBand G (D * d) p) ∉
        uniformOccupied X (D * d))
    (hafter : ∀ p ∈ E, sourceBand G (D * d) p < uniformTimeBand (D * d) p.2)
    (hvertex : ∀ p ∈ E, ∀ q ∈ E,
      sourceVertex X (D * d) G p = sourceVertex X (D * d) G q)
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      sourceVertex X D G p = sourceVertex X D G q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q) :
    ∃ B : IntervalBundling E (extendedRepresentativeLeft X (D * d))
        extendedRepresentativeRight,
      IsCoarseRightwardFamily X (D * d) G B.representatives ∧
      ∀ c, Set.InjOn (sourceBand G D) (B.bundle c) := by
  classical
  obtain ⟨B⟩ := exists_intervalBundling E (extendedRepresentativeLeft X (D * d))
    extendedRepresentativeRight (fun p _ => extendedRepresentative_proper X (D * d) p)
  have hW : 0 < D * d := Nat.mul_pos hE.width_pos hd
  have hsameSourceDisjoint : ∀ p ∈ E, ∀ q ∈ E, p ≠ q →
      sourceBand G D p = sourceBand G D q →
      extendedRepresentativeRight p ≤ extendedRepresentativeLeft X (D * d) q ∨
        extendedRepresentativeRight q ≤ extendedRepresentativeLeft X (D * d) p :=
    fun p hp q hq hpq hsource => extendedRepresentative_disjoint_of_same_parent_child hE hd
      hempty hbandInj hp hq hpq (hvertex p hp q hq) hsource
  refine ⟨B, ?_, fun c => B.source_injOn_bundle _ hsameSourceDisjoint c⟩
  refine {
    width_pos := hW
    subset_strictlyVisible := Finset.Subset.trans B.representatives_subset hE.subset_strictlyVisible
    rightward := fun p hp => hE.rightward p (B.representatives_subset hp)
    source_empty := fun p hp => hempty p (B.representatives_subset hp)
    receipt_after := fun p hp => hafter p (B.representatives_subset hp)
    rays_disjoint := fun p hp q hq hpq _ =>
      rightRaysDisjoint_of_extended (B.representatives_disjoint p hp q hq hpq)
    key_band_inj := fun p hp q hq _ hband => B.band_injOn
      (fun p => uniformKeyBand (D * d) p.1) (fun K => 2 * ((K * (D * d) : ℕ) : ℤ))
      (fun p _ => extendedRepresentative_contains_first X (D * d) p) hp hq hband }

/-- An exact key has at most one outgoing point of `G` whose previous date is at or before the end
of a slab and whose receipt is after that slab. -/
theorem outgoing_strictlyVisible_eq_of_key_eq {n : ℕ} {G : History n} {p q : Point n}
    (hp : p ∈ G) (hq : q ∈ G) {hi : ℤ}
    (hps : colHeightBelow G p.1 p.2 ≤ hi) (hqs : colHeightBelow G q.1 q.2 ≤ hi)
    (hpt : hi < p.2) (hqt : hi < q.2) (hkey : p.1 = q.1) : p = q := by
  apply Prod.ext hkey
  rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
  · have hp' : (q.1, p.2) ∈ G := by simpa only [← hkey] using hp
    have hle := le_colHeightBelow_of_mem hp' hlt
    omega
  · exact heq
  · have hq' : (p.1, q.2) ∈ G := by simpa only [hkey] using hq
    have hle := le_colHeightBelow_of_mem hq' hgt
    omega

/-- Bracketing shared bundles force an actual contact in the earlier child source slab. -/
theorem exists_touch_of_interior_shared_bundle {n : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) {W : ℕ} {E : Finset (Point n)}
    (B : IntervalBundling E (extendedRepresentativeLeft X W) extendedRepresentativeRight)
    {κ : Type*} (source : Point n → κ)
    (hdisjoint : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → source p = source q →
      extendedRepresentativeRight p ≤ extendedRepresentativeLeft X W q ∨
        extendedRepresentativeRight q ≤ extendedRepresentativeLeft X W p)
    {c₀ c₁ c₂ p₀ p₁ p₂ q₁ q₂ : Point n}
    (hp₀ : p₀ ∈ B.bundle c₀) (hp₁ : p₁ ∈ B.bundle c₁)
    (hp₂ : p₂ ∈ B.bundle c₂) (hq₁ : q₁ ∈ B.bundle c₁) (hq₂ : q₂ ∈ B.bundle c₂)
    (hc₀₁ : extendedRepresentativeRight c₀ < extendedRepresentativeRight c₁)
    (hc₁₂ : extendedRepresentativeRight c₁ < extendedRepresentativeRight c₂)
    (hsource₀₁ : source p₀ = source p₁) (hsource₁₂ : source q₁ = source q₂)
    (hvis₀ : p₀ ∈ strictlyVisible X G) (hvis₂ : p₂ ∈ strictlyVisible X G)
    (hvisq : q₁ ∈ strictlyVisible X G)
    {lo hi : ℤ} (hlo : 0 < lo)
    (hp₀lo : lo ≤ colHeightBelow G p₀.1 p₀.2) (hp₂lo : lo ≤ colHeightBelow G p₂.1 p₂.2)
    (hp₀hi : colHeightBelow G p₀.1 p₀.2 ≤ hi) (hp₂hi : colHeightBelow G p₂.1 p₂.2 ≤ hi)
    (hqh : hi < colHeightBelow G q₁.1 q₁.2)
    (hempty : NoOriginalInSlab X hi (colHeightBelow G q₁.1 q₁.2) p₀.1 p₂.1) :
    ∃ v, lo ≤ v ∧ v ≤ hi ∧ (q₁.1, v) ∈ G := by
  obtain ⟨hleft, hright⟩ := B.shared_bundle_bracket source hdisjoint
    hp₀ hp₁ hp₂ hq₁ hq₂ hc₀₁ hc₁₂ hsource₀₁ hsource₁₂
  have hleft' : p₀.1 < q₁.1 := by
    change 2 * (p₀.1.val : ℤ) < 2 * (q₁.1.val : ℤ) at hleft
    exact_mod_cast (by omega : (p₀.1.val : ℤ) < (q₁.1.val : ℤ))
  have hright' : q₁.1 < p₂.1 := by
    change 2 * (q₁.1.val : ℤ) < 2 * (p₂.1.val : ℤ) at hright
    exact_mod_cast (by omega : (q₁.1.val : ℤ) < (p₂.1.val : ℤ))
  obtain ⟨_, _, _, _, hpos₀, _⟩ := (mem_strictlyVisible.mp hvis₀).2
  obtain ⟨_, _, _, _, hpos₂, _⟩ := (mem_strictlyVisible.mp hvis₂).2
  obtain ⟨_, _, _, _, hposq, _⟩ := (mem_strictlyVisible.mp hvisq).2
  exact exists_touch_in_earlier_slab hG hlo hleft' hright'
    (colHeightBelow_mem_of_pos hpos₀).1 (colHeightBelow_mem_of_pos hpos₂).1
    hp₀lo hp₂lo hp₀hi hp₂hi (colHeightBelow_mem_of_pos hposq).1 hqh hempty

end Cslib.DataStructure.SplayTree.Geometry
