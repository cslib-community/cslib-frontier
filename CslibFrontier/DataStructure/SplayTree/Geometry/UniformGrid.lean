/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
public import CslibFrontier.DataStructure.SplayTree.Geometry.OrderedChunks
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Uniform space-time bands and coarse occupancy

This module partitions keys `Fin n` and positive rows `ℤ` into uniform bands of width `D`.
Coarsening by a positive integer factor `d` maps original occupancy in `uniformOccupied X D`
directly to `uniformOccupied X (D * d)` by coordinate division, and empty-gap regions
`markerGapRegion` within convex key regions preserve convexity and box uniqueness.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.uniformKeyBand`: coarse key-band coordinate `x.val / D`.
* `Cslib.DataStructure.SplayTree.Geometry.uniformTimeBand`: coarse time-band coordinate
  `(t - 1).toNat / D`.
* `Cslib.DataStructure.SplayTree.Geometry.uniformOccupied`: occupied `(keyBand, timeBand)` cells
  of `initialGrid X`.
* `Cslib.DataStructure.SplayTree.Geometry.MarkerVirtualRowId`, `markerRowTime`, `markerRowGap`,
  `markerRowChunk`: lexicographic virtual row identifiers `(timeBand, gapIndex, chunkIndex)`.
* `Cslib.DataStructure.SplayTree.Geometry.uniformBandFirst`, `uniformBandLast`: first and last
  positive integer row of time band `u`.
* `Cslib.DataStructure.SplayTree.Geometry.markerGapRegion`, `uniformKeyRegion`: keys inside a
  region sharing an empty gap, and keys inside a single uniform key band.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.uniformOccupied_mul`: coarsening by factor `d` acts as
  coordinate division on `uniformOccupied`.
* `Cslib.DataStructure.SplayTree.Geometry.markerGapRegion_convex`: empty-gap refinement preserves
  key-interval convexity.
* `Cslib.DataStructure.SplayTree.Geometry.markerGapBox_vertex_unique`: space-time boxes for
  distinct source vertices `(u, g)` are disjoint.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-- Coarse uniform key-band index `x.val / D`. -/
@[expose] def uniformKeyBand {n : ℕ} (D : ℕ) (x : Fin n) : ℕ := x.val / D

/-- Coarse uniform time-band index `(t - 1).toNat / D`. -/
@[expose] def uniformTimeBand (D : ℕ) (t : ℤ) : ℕ := (t - 1).toNat / D

/-- Coarse `(keyBand, timeBand)` cells occupied by the initial access grid `initialGrid X`. -/
@[expose] def uniformOccupied {n : ℕ} (X : List (Fin n)) (D : ℕ) : Finset (ℕ × ℕ) :=
  (initialGrid X).image fun p => (uniformKeyBand D p.1, uniformTimeBand D p.2)

theorem uniformKeyBand_monotone {n : ℕ} (D : ℕ) : Monotone (@uniformKeyBand n D) :=
  fun _ _ hxy => Nat.div_le_div_right hxy

theorem uniformTimeBand_monotone (D : ℕ) : Monotone (uniformTimeBand D) :=
  fun s t hst => Nat.div_le_div_right (Int.toNat_le_toNat (by omega : s - 1 ≤ t - 1))

theorem uniformKeyBand_mul {n : ℕ} (D d : ℕ) (x : Fin n) :
    uniformKeyBand (D * d) x = uniformKeyBand D x / d := by
  simp only [uniformKeyBand, Nat.div_div_eq_div_mul]

theorem uniformTimeBand_mul (D d : ℕ) (t : ℤ) :
    uniformTimeBand (D * d) t = uniformTimeBand D t / d := by
  simp only [uniformTimeBand, Nat.div_div_eq_div_mul]

/-- Coarsening band width by factor `d` maps `uniformOccupied X D` to `uniformOccupied X (D * d)`
by coordinatewise integer division. -/
theorem uniformOccupied_mul {n : ℕ} (X : List (Fin n)) (D d : ℕ) :
    uniformOccupied X (D * d) =
      (uniformOccupied X D).image fun q => (q.1 / d, q.2 / d) := by
  simp only [uniformOccupied, Finset.image_image]
  congr 1
  funext p
  exact Prod.ext (uniformKeyBand_mul D d p.1) (uniformTimeBand_mul D d p.2)

/-- Lexicographic identifier `(timeBand, gapIndex, chunkIndex)` for a virtual marker row. -/
abbrev MarkerVirtualRowId := ℕ ×ₗ (ℕ ×ₗ ℕ)

/-- Time-band component of a `MarkerVirtualRowId`. -/
@[expose] def markerRowTime (r : MarkerVirtualRowId) : ℕ := (ofLex r).1

/-- Empty-gap index component of a `MarkerVirtualRowId`. -/
@[expose] def markerRowGap (r : MarkerVirtualRowId) : ℕ := (ofLex (ofLex r).2).1

/-- Ordered-chunk component of a `MarkerVirtualRowId`. -/
@[expose] def markerRowChunk (r : MarkerVirtualRowId) : ℕ := (ofLex (ofLex r).2).2

/-- First positive integer row `u * D + 1` belonging to time band `u`. -/
@[expose] def uniformBandFirst (D u : ℕ) : ℤ := (u * D + 1 : ℕ)

/-- Last positive integer row `(u + 1) * D` belonging to time band `u`. -/
@[expose] def uniformBandLast (D u : ℕ) : ℤ := ((u + 1) * D : ℕ)

/-- Keys in `region` whose band `(uniformKeyBand D x, u)` is empty and has gap index `g`. -/
@[expose] def markerGapRegion {n : ℕ} (X : List (Fin n)) (D : ℕ)
    (region : Finset (Fin n)) (u g : ℕ) : Finset (Fin n) :=
  region.filter fun x => (uniformKeyBand D x, u) ∉ uniformOccupied X D ∧
    gapIndex (uniformOccupied X D) u (uniformKeyBand D x) = g

theorem uniformTimeBand_bounds {D u : ℕ} (hD : 0 < D) {t : ℤ} (ht : 0 < t)
    (hu : uniformTimeBand D t = u) : uniformBandFirst D u ≤ t ∧ t ≤ uniformBandLast D u := by
  have hdiv := (Nat.div_eq_iff hD).mp hu
  dsimp [uniformBandFirst, uniformBandLast]
  have hsum : 1 ≤ u * D + D := by omega
  zify [hsum] at hdiv
  have htNat : ((t - 1).toNat : ℤ) = t - 1 := by omega
  constructor <;> nlinarith

theorem uniformBandLast_lt_first {D u v : ℕ} (huv : u < v) :
    uniformBandLast D u < uniformBandFirst D v := by
  have hmul : (u + 1) * D ≤ v * D := Nat.mul_le_mul_right D huv
  dsimp [uniformBandLast, uniformBandFirst]
  exact_mod_cast Nat.lt_succ_of_le hmul

/-- If `region` is key-interval convex, then every `markerGapRegion` inside it is convex. -/
theorem markerGapRegion_convex {n : ℕ} (X : List (Fin n)) (D : ℕ)
    {region : Finset (Fin n)}
    (hregion : ∀ a ∈ region, ∀ e ∈ region, ∀ x, keyBetween a e x → x ∈ region)
    (u g : ℕ) :
    ∀ a ∈ markerGapRegion X D region u g, ∀ e ∈ markerGapRegion X D region u g,
      ∀ x, keyBetween a e x → x ∈ markerGapRegion X D region u g := by
  intro a ha e he x hax
  obtain ⟨haR, haempty, hag⟩ := Finset.mem_filter.mp ha
  obtain ⟨heR, heempty, heg⟩ := Finset.mem_filter.mp he
  have hgap : SameEmptyGap (uniformOccupied X D) u (uniformKeyBand D a) (uniformKeyBand D e) :=
    ⟨haempty, heempty, hag.trans heg.symm⟩
  have hbetween : min (uniformKeyBand D a) (uniformKeyBand D e) ≤ uniformKeyBand D x ∧
      uniformKeyBand D x ≤ max (uniformKeyBand D a) (uniformKeyBand D e) := by
    have hlo := hax.1
    have hhi := hax.2
    simp only [min_le_iff, le_max_iff] at hlo hhi ⊢
    exact ⟨hlo.imp (fun h => Nat.div_le_div_right h) (fun h => Nat.div_le_div_right h),
      hhi.imp (fun h => Nat.div_le_div_right h) (fun h => Nat.div_le_div_right h)⟩
  have hxgap := hgap.of_between hbetween
  exact Finset.mem_filter.mpr ⟨hregion a haR e heR x hax, hxgap.2.1, hxgap.2.2.symm.trans hag⟩

/-- The positive row interval `[uniformBandFirst D u, uniformBandLast D u]` is exactly time
band `u`. -/
theorem uniformTimeBand_eq_of_bounds {D u : ℕ} (hD : 0 < D) {t : ℤ}
    (hlo : uniformBandFirst D u ≤ t) (hhi : t ≤ uniformBandLast D u) :
    uniformTimeBand D t = u := by
  have hfirst : 0 < uniformBandFirst D u := by dsimp [uniformBandFirst]; positivity
  have ht : 0 < t := lt_of_lt_of_le hfirst hlo
  have htNat : ((t - 1).toNat : ℤ) = t - 1 := by omega
  unfold uniformTimeBand
  apply (Nat.div_eq_iff hD).mpr
  have hsum : 1 ≤ u * D + D := by omega
  dsimp [uniformBandFirst, uniformBandLast] at hlo hhi
  zify [hsum]
  constructor <;> nlinarith

/-- Space-time boxes for different source vertices `(u, g)` are disjoint. -/
theorem markerGapBox_vertex_unique {n : ℕ} {X : List (Fin n)} {D : ℕ}
    (hD : 0 < D) {region region' : Finset (Fin n)} {u g v h : ℕ} {x : Fin n} {t : ℤ}
    (hxu : x ∈ markerGapRegion X D region u g)
    (hxv : x ∈ markerGapRegion X D region' v h)
    (hulo : uniformBandFirst D u ≤ t) (huhi : t ≤ uniformBandLast D u)
    (hvlo : uniformBandFirst D v ≤ t) (hvhi : t ≤ uniformBandLast D v) :
    (u, g) = (v, h) := by
  have huv := (uniformTimeBand_eq_of_bounds hD hulo huhi).symm.trans
    (uniformTimeBand_eq_of_bounds hD hvlo hvhi)
  have hug := (Finset.mem_filter.mp hxu).2.2
  have hvg := (Finset.mem_filter.mp hxv).2.2
  exact Prod.ext huv (hug.symm.trans (huv ▸ hvg))

/-- Keys lying in uniform key band `K`. -/
@[expose] def uniformKeyRegion (n D K : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => uniformKeyBand D x = K

/-- Keys lying in one uniform key band form a convex region. -/
theorem uniformKeyRegion_convex (n D K : ℕ) :
    ∀ a ∈ uniformKeyRegion n D K, ∀ e ∈ uniformKeyRegion n D K,
      ∀ x, keyBetween a e x → x ∈ uniformKeyRegion n D K := by
  intro a ha e he x hx
  have haK := (Finset.mem_filter.mp ha).2
  have heK := (Finset.mem_filter.mp he).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have hlo : K ≤ uniformKeyBand D x := by
    rcases min_le_iff.mp hx.1 with hax | hex
    · exact haK ▸ Nat.div_le_div_right hax
    · exact heK ▸ Nat.div_le_div_right hex
  have hhi : uniformKeyBand D x ≤ K := by
    rcases le_max_iff.mp hx.2 with hxa | hxe
    · exact haK ▸ Nat.div_le_div_right hxa
    · exact heK ▸ Nat.div_le_div_right hxe
  omega

end Cslib.DataStructure.SplayTree.Geometry
