/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.ColumnPattern
public import Mathlib.Data.Fin.VecNotation

/-!
# Seven-column marker pattern and exact-key brackets

This module defines `sevenColumnPattern`, the seven-column two-row marker configuration
`![0, 0, 1, 1, 1, 0, 0]`, proves that both target-band and raw-band labelings yield the exact-key
inner bracket `A < B < F < E` and outer band containment under same-row ray disjointness, and
introduces the label-rule selectors (`MarkerLabelRule`, `localChildBand`, `markerPieceConstant`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.sevenColumnPattern`: seven-column, two-row marker pattern.
* `Cslib.DataStructure.SplayTree.Geometry.MarkerLabelRule`, `markerLabelKey`: target vs. raw
  (same-band or crossing) key-labeling rule.
* `Cslib.DataStructure.SplayTree.Geometry.localChildBand`: clipped monotone child-band index within
  a parent band `K`.
* `Cslib.DataStructure.SplayTree.Geometry.markerPieceConstant`: marker piece coefficient for an
  avoided permutation of size `s`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.seven_marker_bracket_of_labels`,
  `Cslib.DataStructure.SplayTree.Geometry.seven_marker_bracket_band_contains`: exact-key bracket
  and band containment for either target or raw labelings.
* `Cslib.DataStructure.SplayTree.Geometry.childBand_eq_of_localChildBand_eq`,
  `Cslib.DataStructure.SplayTree.Geometry.rawBand_inj_of_crossing`: child-band recovery and
  raw-band injectivity for crossing rays.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-- Seven-column, two-row marker configuration ordered left to right. -/
@[expose] def sevenColumnPattern : Fin 7 → Fin 2 := ![0, 0, 1, 1, 1, 0, 0]

private theorem lt_of_monotone_band_lt {n d : ℕ} {band : Fin n → Fin d}
    (hband : Monotone band) {x y : Fin n} (hxy : band x < band y) : x < y :=
  by_contra fun h => (not_le_of_gt hxy) (hband (le_of_not_gt h))

private theorem target_le_raw_of_ordered_raws {n : ℕ} {X : List (Fin n)} {p q : Point n}
    (hq : accessColAt X q < q.1)
    (hraw : accessColAt X p < accessColAt X q) (hdisj : RightRaysDisjoint X p q) :
    p.1 ≤ accessColAt X q := by
  rcases hdisj with h | h
  · exact h
  · exact ((not_le_of_gt (lt_trans hraw hq)) h).elim

private theorem seven_target_labels_bracket {n d : ℕ} (p : Fin 7 → Point n)
    {band : Fin n → Fin d} (hband : Monotone band) (labels : Fin 7 → Fin d)
    (hlabels : StrictMono labels) (hlabel : ∀ i, labels i = band (p i).1) :
    (p 0).1 < (p 2).1 ∧ (p 2).1 < (p 3).1 ∧ (p 3).1 < (p 5).1 ∧
      labels 0 ≤ band (p 0).1 ∧ band (p 5).1 ≤ labels 6 := by
  have hkeys : StrictMono (fun i => (p i).1) := by
    intro i j hij
    apply lt_of_monotone_band_lt hband
    rw [← hlabel i, ← hlabel j]
    exact hlabels hij
  refine ⟨hkeys (by decide), hkeys (by decide), hkeys (by decide), ?_, ?_⟩
  · exact (hlabel 0).le
  · rw [← hlabel 5]
    exact (hlabels (by decide : (5 : Fin 7) < 6)).le

private theorem seven_raw_labels_bracket {n d : ℕ} (X : List (Fin n)) (p : Fin 7 → Point n)
    {band : Fin n → Fin d} (hband : Monotone band) (labels : Fin 7 → Fin d)
    (hlabels : StrictMono labels) (hlabel : ∀ i, labels i = band (accessColAt X (p i)))
    (hright : ∀ i, accessColAt X (p i) < (p i).1)
    (h01 : RightRaysDisjoint X (p 0) (p 1))
    (h23 : RightRaysDisjoint X (p 2) (p 3))
    (h34 : RightRaysDisjoint X (p 3) (p 4))
    (h56 : RightRaysDisjoint X (p 5) (p 6)) :
    (p 0).1 < (p 2).1 ∧ (p 2).1 < (p 3).1 ∧ (p 3).1 < (p 5).1 ∧
      labels 0 ≤ band (p 0).1 ∧ band (p 5).1 ≤ labels 6 := by
  have hraws : StrictMono (fun i => accessColAt X (p i)) := by
    intro i j hij
    apply lt_of_monotone_band_lt hband
    rw [← hlabel i, ← hlabel j]
    exact hlabels hij
  have hA := target_le_raw_of_ordered_raws (hright 1) (hraws (by decide)) h01
  have hB := target_le_raw_of_ordered_raws (hright 3) (hraws (by decide)) h23
  have hF := target_le_raw_of_ordered_raws (hright 4) (hraws (by decide)) h34
  have hE := target_le_raw_of_ordered_raws (hright 6) (hraws (by decide)) h56
  refine ⟨lt_of_le_of_lt hA (lt_trans (hraws (by decide)) (hright 2)),
    lt_of_le_of_lt hB (hright 3),
    lt_of_le_of_lt hF (lt_trans (hraws (by decide)) (hright 5)), ?_, ?_⟩
  · rw [hlabel 0]
    exact hband (hright 0).le
  · rw [hlabel 6]
    exact hband hE

/-- A uniform labeling rule for a seven-column occurrence yields the strict bracket
`A < B < F < E`. -/
theorem seven_marker_bracket_of_labels {n d : ℕ} (X : List (Fin n))
    (p : Fin 7 → Point n) {band : Fin n → Fin d} (hband : Monotone band)
    (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = band (p i).1) ∨
      (∀ i, labels i = band (accessColAt X (p i))))
    (hright : ∀ i, accessColAt X (p i) < (p i).1)
    (hdisj : ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j)) :
    (p 0).1 < (p 2).1 ∧ (p 2).1 < (p 3).1 ∧ (p 3).1 < (p 5).1 ∧
      labels 0 ≤ band (p 0).1 ∧ band (p 5).1 ≤ labels 6 := by
  rcases hlabel with hlabel | hlabel
  · exact seven_target_labels_bracket p hband labels hlabels hlabel
  · exact seven_raw_labels_bracket X p hband labels hlabels hlabel hright
      (hdisj 0 1 (by decide) (by decide)) (hdisj 2 3 (by decide) (by decide))
      (hdisj 3 4 (by decide) (by decide)) (hdisj 5 6 (by decide) (by decide))

/-- Every exact key in the outer bracket stays inside the seven label bands, for either labeling
rule. -/
theorem seven_marker_bracket_band_contains {n d : ℕ} (X : List (Fin n))
    (p : Fin 7 → Point n) {band : Fin n → Fin d} (hband : Monotone band)
    (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = band (p i).1) ∨
      (∀ i, labels i = band (accessColAt X (p i))))
    (hright : ∀ i, accessColAt X (p i) < (p i).1)
    (hdisj : ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j)) {z : Fin n}
    (hz : keyBetween (p 0).1 (p 5).1 z) :
    labels 0 ≤ band z ∧ band z ≤ labels 6 := by
  obtain ⟨hAB, hBF, hFE, hlow, hhigh⟩ :=
    seven_marker_bracket_of_labels X p hband labels hlabels hlabel hright hdisj
  have hAE : (p 0).1 ≤ (p 5).1 := (lt_trans hAB (lt_trans hBF hFE)).le
  have hz' : (p 0).1 ≤ z ∧ z ≤ (p 5).1 := by
    simpa only [keyBetween, min_eq_left hAE, max_eq_right hAE] using hz
  exact ⟨hlow.trans (hband hz'.1), (hband hz'.2).trans hhigh⟩

/-- The raw-band rule separates rays that cross a child key boundary from rays wholly inside a
child key band. -/
inductive MarkerLabelRule where
  /-- Label by the target key. -/
  | target
  /-- Label by the raw key for rays inside a child band. -/
  | rawSame
  /-- Label by the raw key for rays crossing a child band boundary. -/
  | rawCross
  deriving DecidableEq

/-- Exact key used to label a marker under `rule`. -/
@[expose] def markerLabelKey {n : ℕ} (X : List (Fin n)) (rule : MarkerLabelRule)
    (p : Point n) : Fin n :=
  match rule with
  | .target => p.1
  | .rawSame | .rawCross => accessColAt X p

/-- On parent band `K` this is the child band relative to its first child band. Clipping gives a
monotone map on the entire fine key order. -/
@[expose] def localChildBand {n : ℕ} (D d K : ℕ) (hd : 0 < d) (x : Fin n) : Fin d :=
  ⟨min (d - 1) (uniformKeyBand D x - K * d), lt_of_le_of_lt (min_le_left ..) (by omega)⟩

theorem localChildBand_monotone {n : ℕ} (D d K : ℕ) (hd : 0 < d) :
    Monotone (@localChildBand n D d K hd) :=
  fun _ _ hxy => min_le_min_left _ (Nat.sub_le_sub_right (Nat.div_le_div_right hxy) _)

private theorem localChildBand_val {n : ℕ} {D d K : ℕ} (hd : 0 < d) {x : Fin n}
    (hx : uniformKeyBand (D * d) x = K) :
    (localChildBand D d K hd x).val = uniformKeyBand D x - K * d := by
  unfold uniformKeyBand at hx
  rw [← Nat.div_div_eq_div_mul] at hx
  obtain ⟨hlo, hhi⟩ := (Nat.div_eq_iff hd).mp hx
  change min (d - 1) (x.val / D - K * d) = _
  apply min_eq_right
  omega

theorem childBand_eq_of_localChildBand_eq {n : ℕ} {D d K : ℕ} (hd : 0 < d)
    {x y : Fin n} (hx : uniformKeyBand (D * d) x = K)
    (hy : uniformKeyBand (D * d) y = K)
    (h : localChildBand D d K hd x = localChildBand D d K hd y) :
    uniformKeyBand D x = uniformKeyBand D y := by
  have heq := congrArg Fin.val h
  rw [localChildBand_val hd hx, localChildBand_val hd hy] at heq
  unfold uniformKeyBand at hx hy
  rw [← Nat.div_div_eq_div_mul] at hx hy
  have hlo := ((Nat.div_eq_iff hd).mp hx).1
  have hlo' := ((Nat.div_eq_iff hd).mp hy).1
  unfold uniformKeyBand at heq ⊢
  omega

theorem rawBand_inj_of_crossing {n : ℕ} {X : List (Fin n)} {D : ℕ}
    {p q : Point n} (hp : uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1)
    (hq : uniformKeyBand D (accessColAt X q) < uniformKeyBand D q.1)
    (hdisj : RightRaysDisjoint X p q)
    (heq : uniformKeyBand D (accessColAt X p) = uniformKeyBand D (accessColAt X q)) :
    False := by
  rcases hdisj with h | h
  · exact (not_le_of_gt (heq ▸ hp)) (Nat.div_le_div_right h)
  · exact (not_le_of_gt (heq.symm ▸ hq)) (Nat.div_le_div_right h)

/-- The marker piece coefficient depends only on the forbidden permutation's size. -/
@[expose] def markerPieceConstant (s : ℕ) : ℕ :=
  columnPatternRectangularConstant (s * 2) (s * 7) + 1

end Cslib.DataStructure.SplayTree.Geometry
