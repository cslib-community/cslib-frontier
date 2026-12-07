/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic

/-!
# Representative snapshots, dated barriers, and horizontal reflection

This module formalizes strict and weak previous-date records on a finite point grid, the
dated-barrier argument showing that a weakly visible grid cannot remain silent across a slab
without an intervening access, ray separation and disjointness predicates for nonraw points, and
the `RepresentativeSnapshot` abstraction along with its horizontal-reflection symmetry and
permutation-avoidance invariance.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.StrictPreviousRecord`,
  `Cslib.DataStructure.SplayTree.Geometry.WeakPreviousRecord`: strict and weak previous-date
  dominance predicates across `keyBetween a x`.
* `Cslib.DataStructure.SplayTree.Geometry.RightRaysDisjoint`,
  `Cslib.DataStructure.SplayTree.Geometry.NoOriginalInSlab`: disjoint rightward-ray and empty-slab
  predicates for conflict counting.
* `Cslib.DataStructure.SplayTree.Geometry.RepresentativeSnapshot`: finite weakly visible grid on
  the valid 1-indexed access rows of `X`.
* `Cslib.DataStructure.SplayTree.Geometry.RepresentativeSnapshot.reflect`, `previousDate`,
  `IsRepresentative`, `representatives`: reflected snapshot, previous contact date, and strict
  representatives.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.raw_between_of_dated_barriers`,
  `Cslib.DataStructure.SplayTree.Geometry.not_mem_after_slab_of_dated_barriers`: dated-barrier
  capture for weakly visible grids.
* `Cslib.DataStructure.SplayTree.Geometry.right_representatives_separated`: same-date strict
  rightward representatives have separated access columns.
* `Cslib.DataStructure.SplayTree.Geometry.avoidsPermutation_reflectHistory_iff`: horizontal
  reflection complements the column ranks of an avoided permutation pattern.
* `Cslib.DataStructure.SplayTree.Geometry.RepresentativeSnapshot.exists_touch_in_earlier_slab`:
  dated-barrier capture specialized to `RepresentativeSnapshot`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### Previous-date records and dated barriers -/

/-- A nonraw key `x ≠ a` has a positive previous date in `G` strictly above every intervening
key in `keyBetween a x`, including `a`. -/
@[expose] def StrictPreviousRecord {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) : Prop :=
  x ≠ a ∧ 0 < colHeightBelow G x t ∧
    ∀ y, keyBetween a x y → y ≠ x → colHeightBelow G y t < colHeightBelow G x t

/-- Weak previous-date visibility compares previous dates across `keyBetween a x` without
breaking ties. -/
@[expose] def WeakPreviousRecord {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) : Prop :=
  ∀ y, keyBetween a x y → colHeightBelow G y t ≤ colHeightBelow G x t

/-- One step of the dated-barrier argument: if both endpoints `a < x < e` were touched since `lo`
and `x` has not been touched in `[lo, t)`, then any weak previous-date record at `(x, t)` must
have its raw access `raw` inside `[a, e]`. -/
theorem raw_between_of_dated_barriers {n : ℕ} {G : History n}
    {a e x raw : Fin n} {lo ta te t : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ G) (he : (e, te) ∈ G)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hat : ta < t) (het : te < t)
    (habsent : ∀ v, lo ≤ v → v < t → (x, v) ∉ G)
    (hvisible : WeakPreviousRecord G raw x t) :
    a ≤ raw ∧ raw ≤ e := by
  have hheight : colHeightBelow G x t < lo := by
    by_contra h
    have hpos : 0 < colHeightBelow G x t := by omega
    obtain ⟨hmem, hlt⟩ := colHeightBelow_mem_of_pos hpos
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

/-- Full dated-barrier capture for a weakly visible grid: if `x` is absent throughout `[lo, hi]`
while endpoints `a < x < e` were touched in `[lo, hi]`, then `x` remains absent until a raw access
enters `[a, e]`. -/
theorem not_mem_after_slab_of_dated_barriers {n : ℕ} {G : History n}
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
    have huV : u ∈ V := Finset.mem_filter.mpr
      ⟨mem_colRowsBelow.mpr ⟨hxu, by omega⟩, hlou⟩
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

/-! ### Ray disjointness and empty slabs -/

/-- Disjoint rightward rays `(raw(p), p.1]` and `(raw(q), q.1]` when both points lie right of their
accessed columns. -/
@[expose] def RightRaysDisjoint {n : ℕ} (X : List (Fin n)) (p q : Point n) : Prop :=
  p.1 ≤ accessColAt X q ∨ q.1 ≤ accessColAt X p

/-- Two disjoint rightward rays ending at increasing keys force the raw of the farther ray
between the two target keys. -/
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
  ∀ p ∈ initialGrid X, lo < p.2 → p.2 ≤ hi → keyBetween a e p.1 → False

/-! ### Horizontal reflection of access grids and pattern avoidance -/

/-- Horizontal reflection of an access list reflects `initialGrid`. -/
theorem initialGrid_reflect {n : ℕ} (X : List (Fin n)) :
    initialGrid (X.map Fin.rev) = reflectHistory (initialGrid X) := by
  ext p
  obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
  rw [mem_reflectHistory, mem_initialGrid_iff, mem_initialGrid_iff]
  simp only [List.length_map, List.getElem_map]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, reflectPoint_injective n h⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

private theorem containsPermutation_reflect {n k : ℕ} {G : History n}
    {π : Equiv.Perm (Fin k)} (h : ContainsPermutation π G) :
    ContainsPermutation (π.trans Fin.revPerm) (reflectHistory G) := by
  obtain ⟨r, c, hr, hc, hmem⟩ := h
  refine ⟨r, fun i => (c i.rev).rev, hr, ?_, ?_⟩
  · intro i j hij
    exact Fin.rev_lt_rev.mpr (hc (Fin.rev_lt_rev.mpr hij))
  · intro i
    simpa only [reflectPoint, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] using
      (mem_reflectHistory.mpr (hmem i) : reflectPoint (c (π i), r i) ∈ reflectHistory G)

/-- Reversing the key axis complements the avoided permutation's column ranks. -/
theorem avoidsPermutation_reflectHistory_iff {n k : ℕ} (G : History n)
    (π : Equiv.Perm (Fin k)) :
    AvoidsPermutation (π.trans Fin.revPerm) (reflectHistory G) ↔ AvoidsPermutation π G := by
  constructor
  · intro h hp
    exact h (containsPermutation_reflect hp)
  · intro h hp
    have hπ : (π.trans Fin.revPerm).trans Fin.revPerm = π := by
      ext i
      simp
    exact h (by simpa only [hπ, reflectHistory_reflectHistory] using containsPermutation_reflect hp)

theorem strictPreviousRecord_reflect_iff {n : ℕ} (G : History n)
    (a x : Fin n) (t : ℤ) :
    StrictPreviousRecord (reflectHistory G) a.rev x.rev t ↔ StrictPreviousRecord G a x t := by
  simp only [StrictPreviousRecord, colHeightBelow_reflectHistory]
  refine and_congr Fin.rev_injective.ne_iff (and_congr Iff.rfl ?_)
  constructor
  · intro h y hy hne
    simpa only [Fin.rev_rev, colHeightBelow_reflectHistory] using
      h y.rev ((keyBetween_rev a x y).mpr hy) (by simpa only [ne_eq, Fin.rev_inj] using hne)
  · intro h y hy hne
    obtain ⟨z, rfl⟩ := Fin.rev_surjective y
    simpa only [Fin.rev_rev, colHeightBelow_reflectHistory] using
      h z ((keyBetween_rev a x z).mp hy) (by simpa only [ne_eq, Fin.rev_inj] using hne)

theorem weakPreviousRecord_reflect_iff {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) :
    WeakPreviousRecord (reflectHistory G) a.rev x.rev t ↔ WeakPreviousRecord G a x t := by
  unfold WeakPreviousRecord
  constructor
  · intro h y hy
    simpa only [colHeightBelow_reflectHistory] using h y.rev ((keyBetween_rev a x y).mpr hy)
  · intro h y hy
    obtain ⟨z, rfl⟩ := Fin.rev_surjective y
    simpa only [colHeightBelow_reflectHistory] using h z ((keyBetween_rev a x z).mp hy)

/-! ### Representative snapshots -/

/-- A finite grid on the 1-indexed access rows of `X` satisfying weak previous-date visibility
from each row's raw request. -/
structure RepresentativeSnapshot {n : ℕ} (X : List (Fin n)) where
  /-- Underlying finite point set. -/
  grid : History n
  /-- Every point lies on a 1-indexed row of `X`. -/
  row_bounds : ∀ p ∈ grid, 1 ≤ p.2 ∧ p.2 ≤ X.length
  /-- Every nonraw point weakly dominates previous dates across the interval to
  `accessColAt X p`. -/
  weak_visibility : ∀ p ∈ grid, p.1 ≠ accessColAt X p →
    WeakPreviousRecord grid (accessColAt X p) p.1 p.2

namespace RepresentativeSnapshot

private theorem exists_accessRowIndex {n : ℕ} {X : List (Fin n)} {t : ℤ}
    (hlo : 1 ≤ t) (hhi : t ≤ X.length) :
    ∃ k : ℕ, k < X.length ∧ t = ((k + 1 : ℕ) : ℤ) := by
  refine ⟨(t - 1).toNat, ?_, ?_⟩ <;> omega

/-- Horizontally reflect a `RepresentativeSnapshot` to obtain a snapshot for `X.map Fin.rev`. -/
@[expose] def reflect {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) :
    RepresentativeSnapshot (X.map Fin.rev) where
  grid := reflectHistory S.grid
  row_bounds := by
    intro p hp
    obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    simpa only [reflectPoint, List.length_map] using S.row_bounds q (mem_reflectHistory.mp hp)
  weak_visibility := by
    intro p hp hne
    obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    rw [accessColAt_reflect] at hne ⊢
    exact (weakPreviousRecord_reflect_iff S.grid (accessColAt X q) q.1 q.2).mpr
      (S.weak_visibility q (mem_reflectHistory.mp hp) (fun heq => hne (congrArg Fin.rev heq)))

/-- Clamped previous contact row in `S.grid` below `p`. -/
@[expose] def previousDate {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (p : Point n) :
    ℤ :=
  colHeightBelow S.grid p.1 p.2

/-- A point of `S.grid` not in `initialGrid X` whose previous date strictly dominates all other
columns between `accessColAt X p` and `p.1`. -/
@[expose] def IsRepresentative {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (p : Point n) : Prop :=
  p ∈ S.grid ∧ p ∉ initialGrid X ∧ StrictPreviousRecord S.grid (accessColAt X p) p.1 p.2

open scoped Classical in
/-- Finite set of all strict representatives in `S`. -/
noncomputable def representatives {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) :
    Finset (Point n) :=
  S.grid.filter S.IsRepresentative

@[simp] theorem mem_representatives {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {p : Point n} : p ∈ S.representatives ↔ S.IsRepresentative p := by
  classical
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨h.1, h⟩⟩

@[simp] theorem previousDate_reflect {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (p : Point n) : S.reflect.previousDate (reflectPoint p) = S.previousDate p :=
  colHeightBelow_reflectHistory S.grid p.1 p.2

@[simp] theorem isRepresentative_reflect_iff {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) (p : Point n) :
    S.reflect.IsRepresentative (reflectPoint p) ↔ S.IsRepresentative p := by
  unfold IsRepresentative
  rw [initialGrid_reflect, accessColAt_reflect]
  exact and_congr mem_reflectHistory (and_congr mem_reflectHistory.not
    (strictPreviousRecord_reflect_iff S.grid (accessColAt X p) p.1 p.2))

@[simp] theorem representatives_reflect {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) :
    S.reflect.representatives = reflectHistory S.representatives := by
  ext p
  obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
  simp only [mem_reflectHistory, mem_representatives, isRepresentative_reflect_iff]

theorem IsRepresentative.source_mem {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {p : Point n} (hp : S.IsRepresentative p) :
    (p.1, S.previousDate p) ∈ S.grid :=
  (colHeightBelow_mem_of_pos hp.2.2.2.1).1

theorem IsRepresentative.source_lt_receipt {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {p : Point n} (hp : S.IsRepresentative p) :
    S.previousDate p < p.2 :=
  (colHeightBelow_mem_of_pos hp.2.2.2.1).2

/-- A later contact on the same column cannot precede the receipt. -/
theorem receipt_le_later_contact {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {p : Point n} {t : ℤ} (ht : (p.1, t) ∈ S.grid) (hprev : S.previousDate p < t) :
    p.2 ≤ t := by
  by_contra h
  have hle : t ≤ S.previousDate p := le_colHeightBelow_of_mem ht (lt_of_not_ge h)
  exact (not_le_of_gt hprev) hle

theorem originalAt_mem_initialGrid {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {p : Point n} (hp : p ∈ S.grid) :
    (accessColAt X p, p.2) ∈ initialGrid X := by
  obtain ⟨hlo, hhi⟩ := S.row_bounds p hp
  obtain ⟨k, hk, hrow⟩ := exists_accessRowIndex (X := X) hlo hhi
  rw [accessColAt_eq_getElem X hk hrow, hrow]
  exact mem_initialGrid_iff.mpr ⟨k, hk, rfl⟩

/-- Dated-barrier capture for either orientation of a `RepresentativeSnapshot`. -/
theorem exists_touch_in_earlier_slab {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {a e x : Fin n} {lo hi ta te u : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ S.grid) (he : (e, te) ∈ S.grid)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hahi : ta ≤ hi) (hehi : te ≤ hi)
    (hxu : (x, u) ∈ S.grid) (hhiu : hi < u)
    (hempty : NoOriginalInSlab X hi u a e) :
    ∃ v, lo ≤ v ∧ v ≤ hi ∧ (x, v) ∈ S.grid := by
  by_contra hnot
  have habsent : ∀ v, lo ≤ v → v ≤ hi → (x, v) ∉ S.grid :=
    fun v hvlo hvhi hv => hnot ⟨v, hvlo, hvhi, hv⟩
  have hraw : ∀ v, hi < v → v ≤ u →
      ¬ (a ≤ accessColAt X (x, v) ∧ accessColAt X (x, v) ≤ e) := by
    intro v hhiv hvu hkey
    have hvlo : 1 ≤ v := by omega
    have hvhi := hvu.trans (S.row_bounds (x, u) hxu).2
    obtain ⟨k, hk, hrow⟩ := exists_accessRowIndex (X := X) hvlo hvhi
    have hmem : (accessColAt X (x, v), v) ∈ initialGrid X := by
      rw [accessColAt_eq_getElem X hk hrow, hrow]
      exact mem_initialGrid_iff.mpr ⟨k, hk, rfl⟩
    apply hempty _ hmem hhiv hvu
    simpa only [keyBetween, min_eq_left (le_of_lt (lt_trans hax hxe)),
      max_eq_right (le_of_lt (lt_trans hax hxe))] using hkey
  have hvisible : ∀ p ∈ S.grid, p.1 ≠ accessColAt X (x, p.2) →
      WeakPreviousRecord S.grid (accessColAt X (x, p.2)) p.1 p.2 := by
    intro p hp hne
    obtain ⟨hl, hh⟩ := S.row_bounds p hp
    obtain ⟨k, hk, ht⟩ := exists_accessRowIndex (X := X) hl hh
    have hrawEq : accessColAt X p = accessColAt X (x, p.2) :=
      (accessColAt_eq_getElem X hk ht).trans
        (accessColAt_eq_getElem X hk (p := (x, p.2)) ht).symm
    rw [← hrawEq] at hne ⊢
    exact S.weak_visibility p hp hne
  exact not_mem_after_slab_of_dated_barriers (fun v => accessColAt X (x, v))
    hvisible hlo hax hxe ha he hloa hloe hahi hehi habsent hraw hhiu hxu

end RepresentativeSnapshot

end Cslib.DataStructure.SplayTree.Geometry
