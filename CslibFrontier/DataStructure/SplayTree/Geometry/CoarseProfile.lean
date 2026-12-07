/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
public import CslibFrontier.DataStructure.SplayTree.Geometry.MultiscaleSchedule
public import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGrid
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coarse rightward profiles and conditional linear point bound

This module defines coarse rightward families `IsCoarseRightwardFamily X D G E` over the
strictly visible points `strictlyVisible X G`, the extremal profile `rightwardProfile X D G`, the
paired two-direction profile `twoDirectionProfile X D G`, and the end-to-end conditional theorem
`exists_card_le_mul_length_of_rightward_grid_step` reducing a linear point bound on any weakly
visible history `G` to a single-direction `RightwardGridStep` contraction inequality.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.RightRaysDisjoint`: disjointness of rightward rays
  `(accessColAt X p, p.1]` and `(accessColAt X q, q.1]`.
* `Cslib.DataStructure.SplayTree.Geometry.sourceBand`,
  `Cslib.DataStructure.SplayTree.Geometry.sourceCell`,
  `Cslib.DataStructure.SplayTree.Geometry.sourceVertex`: coarse previous-date band,
  `(keyBand, sourceBand)` cell, and `(timeBand, gapIndex)` source vertex.
* `Cslib.DataStructure.SplayTree.Geometry.IsCoarseRightwardFamily`, `rightwardFamilies`,
  `rightwardProfile`, `twoDirectionProfile`: admissible coarse rightward families and their
  extremal profiles.
* `Cslib.DataStructure.SplayTree.Geometry.RightwardGridStep`: single-direction coarse contraction
  step hypothesis for `(X, G)`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.right_representatives_separated`,
  `Cslib.DataStructure.SplayTree.Geometry.raw_between_of_rightRaysDisjoint`: ray separation and
  containment lemmas.
* `Cslib.DataStructure.SplayTree.Geometry.sourceBand_mul`: coarsening division identity for
  `sourceBand`.
* `Cslib.DataStructure.SplayTree.Geometry.IsCoarseRightwardFamily.mono`: monotonicity under
  subsetting.
* `Cslib.DataStructure.SplayTree.Geometry.mem_rightwardFamilies`: membership characterization for
  the opaque `rightwardFamilies` finset.
* `Cslib.DataStructure.SplayTree.Geometry.exists_card_le_mul_length_of_rightward_grid_step`:
  conditional linear point bound from `RightwardGridStep` and a unit-width profile budget.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-- Disjoint rightward rays `(accessColAt X p, p.1]` and `(accessColAt X q, q.1]` for points
lying strictly right of their accessed columns. -/
@[expose] def RightRaysDisjoint {n : ℕ} (X : List (Fin n)) (p q : Point n) : Prop :=
  p.1 ≤ accessColAt X q ∨ q.1 ≤ accessColAt X p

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
    p.1 ≤ accessColAt X q ∧ accessColAt X q < q.1 :=
  ⟨hdisj.resolve_right (not_le_of_gt (lt_trans hp hpq)), hq⟩

/-- Time band of the previous contact date `colHeightBelow G p.1 p.2`. -/
@[expose] def sourceBand {n : ℕ} (G : History n) (D : ℕ) (p : Point n) : ℕ :=
  uniformTimeBand D (colHeightBelow G p.1 p.2)

/-- Coarsening band width by factor `d` divides `sourceBand G D p` by `d`. -/
theorem sourceBand_mul {n : ℕ} (G : History n) (D d : ℕ) (p : Point n) :
    sourceBand G (D * d) p = sourceBand G D p / d := by
  simp only [sourceBand, uniformTimeBand_mul]

/-- The coarse `(keyBand, sourceBand)` cell of a point in history `G`. -/
@[expose] def sourceCell {n : ℕ} (G : History n) (D : ℕ) (p : Point n) : ℕ × ℕ :=
  (uniformKeyBand D p.1, sourceBand G D p)

/-- Coarse `(timeBand, gapIndex)` source vertex of `p` in `G` relative to `X` at width `D`. -/
@[expose] def sourceVertex {n : ℕ} (X : List (Fin n)) (D : ℕ) (G : History n) (p : Point n) :
    ℕ × ℕ :=
  (sourceBand G D p, gapIndex (uniformOccupied X D) (sourceBand G D p) (uniformKeyBand D p.1))

/-- An admissible coarse rightward family of strictly visible points at band width `D`. -/
structure IsCoarseRightwardFamily {n : ℕ} (X : List (Fin n)) (D : ℕ) (G : History n)
    (E : Finset (Point n)) : Prop where
  /-- Band width `D` is positive. -/
  width_pos : 0 < D
  /-- Every member is strictly visible in `G` with respect to `X`. -/
  subset_strictlyVisible : E ⊆ strictlyVisible X G
  /-- Every member lies strictly right of its accessed column. -/
  rightward : ∀ p ∈ E, accessColAt X p < p.1
  /-- Every member's coarse source cell is unoccupied in `uniformOccupied X D`. -/
  source_empty : ∀ p ∈ E, sourceCell G D p ∉ uniformOccupied X D
  /-- Every member's receipt time band strictly exceeds its source time band. -/
  receipt_after : ∀ p ∈ E, sourceBand G D p < uniformTimeBand D p.2
  /-- Distinct members sharing a `sourceVertex` have disjoint rightward rays. -/
  rays_disjoint : ∀ p ∈ E, ∀ q ∈ E, p ≠ q →
    sourceVertex X D G p = sourceVertex X D G q → RightRaysDisjoint X p q
  /-- Within a `sourceVertex`, members occupy distinct coarse key bands. -/
  key_band_inj : ∀ p ∈ E, ∀ q ∈ E,
    sourceVertex X D G p = sourceVertex X D G q →
    uniformKeyBand D p.1 = uniformKeyBand D q.1 → p = q

/-- Any subset of an admissible coarse rightward family remains admissible. -/
theorem IsCoarseRightwardFamily.mono {n : ℕ} {X : List (Fin n)} {D : ℕ}
    {G : History n} {E E' : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) (hsub : E' ⊆ E) :
    IsCoarseRightwardFamily X D G E' where
  width_pos := hE.width_pos
  subset_strictlyVisible := hsub.trans hE.subset_strictlyVisible
  rightward := fun p hp => hE.rightward p (hsub hp)
  source_empty := fun p hp => hE.source_empty p (hsub hp)
  receipt_after := fun p hp => hE.receipt_after p (hsub hp)
  rays_disjoint := fun p hp q hq => hE.rays_disjoint p (hsub hp) q (hsub hq)
  key_band_inj := fun p hp q hq => hE.key_band_inj p (hsub hp) q (hsub hq)

private theorem empty_coarseRightwardFamily {n : ℕ} (X : List (Fin n)) {D : ℕ}
    (hD : 0 < D) (G : History n) : IsCoarseRightwardFamily X D G ∅ where
  width_pos := hD
  subset_strictlyVisible := Finset.empty_subset _
  rightward := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  source_empty := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  receipt_after := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  rays_disjoint := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  key_band_inj := fun _ hp => False.elim (Finset.notMem_empty _ hp)

open scoped Classical in
/-- Finite set of all admissible coarse rightward families of width `D` in `G`. -/
noncomputable def rightwardFamilies {n : ℕ} (X : List (Fin n)) (D : ℕ) (G : History n) :
    Finset (Finset (Point n)) :=
  (strictlyVisible X G).powerset.filter (IsCoarseRightwardFamily X D G)

/-- Membership characterization for `rightwardFamilies`. -/
theorem mem_rightwardFamilies {n : ℕ} {X : List (Fin n)} {D : ℕ} {G : History n}
    {E : Finset (Point n)} :
    E ∈ rightwardFamilies X D G ↔ IsCoarseRightwardFamily X D G E := by
  classical
  exact Finset.mem_filter.trans
    ⟨And.right, fun h => ⟨Finset.mem_powerset.mpr h.subset_strictlyVisible, h⟩⟩

/-- Maximum cardinality of an admissible coarse rightward family of width `D` in `G`. -/
@[expose] noncomputable def rightwardProfile {n : ℕ} (X : List (Fin n)) (D : ℕ)
    (G : History n) : ℕ :=
  (rightwardFamilies X D G).sup Finset.card

/-- Paired profile summing the rightward profile of `(X, G)` and of its horizontal reflection. -/
@[expose] noncomputable def twoDirectionProfile {n : ℕ} (X : List (Fin n)) (D : ℕ)
    (G : History n) : ℕ :=
  rightwardProfile X D G + rightwardProfile (X.map Fin.rev) D (reflectHistory G)

private theorem eq_empty_of_length_le {n : ℕ} {X : List (Fin n)} {D : ℕ} {G : History n}
    {E : Finset (Point n)} (hweak : WeaklyVisible X G) (hE : IsCoarseRightwardFamily X D G E)
    (hD : X.length ≤ D) : E = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hpG : p ∈ G := strictlyVisible_subset X G (hE.subset_strictlyVisible hp)
  obtain ⟨hlo, hhi⟩ := hweak.row_bounds hpG
  have hidx : (p.2 - 1).toNat < D := by omega
  have hafter := hE.receipt_after p hp
  rw [uniformTimeBand, Nat.div_eq_of_lt hidx] at hafter
  omega

private theorem rightwardProfile_eq_zero_of_length_le {n : ℕ} {X : List (Fin n)}
    {G : History n} (hweak : WeaklyVisible X G) {D : ℕ} (hD : X.length ≤ D) :
    rightwardProfile X D G = 0 := by
  rw [rightwardProfile]
  exact Nat.eq_zero_of_le_zero <| Finset.sup_le fun E hE => by
    rw [eq_empty_of_length_le hweak (mem_rightwardFamilies.mp hE) hD, Finset.card_empty]

private theorem twoDirectionProfile_eq_zero_of_length_le {n : ℕ} {X : List (Fin n)}
    {G : History n} (hweak : WeaklyVisible X G) {D : ℕ} (hD : X.length ≤ D) :
    twoDirectionProfile X D G = 0 := by
  rw [twoDirectionProfile, rightwardProfile_eq_zero_of_length_le hweak hD,
    rightwardProfile_eq_zero_of_length_le (weaklyVisible_reflectHistory hweak)
      (by simpa only [List.length_map] using hD)]

/-- Single-direction coarse-family contraction step hypothesis for `(X, G)`. -/
@[expose] def RightwardGridStep {n : ℕ} (X : List (Fin n)) (G : History n) (C a : ℕ) : Prop :=
  ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ X.length ⌈/⌉ D → 2 ≤ k →
    ∀ E, IsCoarseRightwardFamily X D G E →
      ∃ E' ⊆ E, IsCoarseRightwardFamily X (D * d) G E' ∧
        (E.card : ℝ) ≤ (C : ℝ) *
          ((k : ℝ) * E'.card + (G.card : ℝ) / k +
            ((X.length ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor a d +
            ((X.length ⌈/⌉ D : ℕ) : ℝ) * d / k)

private theorem rightwardProfile_le_step {n C a : ℕ}
    {X : List (Fin n)} {G : History n} (hgrid : RightwardGridStep X G C a)
    {D d k : ℕ} (hD : 0 < D) (hd : 2 ≤ d) (hfactor : d ≤ X.length ⌈/⌉ D) (hk : 2 ≤ k) :
    (rightwardProfile X D G : ℝ) ≤ (C : ℝ) *
      ((k : ℝ) * rightwardProfile X (D * d) G + (G.card : ℝ) / k +
        ((X.length ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor a d +
        ((X.length ⌈/⌉ D : ℕ) : ℝ) * d / k) := by
  have hne : (rightwardFamilies X D G).Nonempty :=
    ⟨∅, mem_rightwardFamilies.mpr (empty_coarseRightwardFamily X hD G)⟩
  obtain ⟨E, hEmem, hmax⟩ := Finset.exists_mem_eq_sup (rightwardFamilies X D G) hne Finset.card
  obtain ⟨E', _, hE', hcard⟩ :=
    hgrid D d k hD hd hfactor hk E (mem_rightwardFamilies.mp hEmem)
  rw [rightwardProfile, hmax]
  refine hcard.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg C))
  have hle : (E'.card : ℝ) ≤ rightwardProfile X (D * d) G := by
    exact_mod_cast Finset.le_sup (f := Finset.card) (mem_rightwardFamilies.mpr hE')
  have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)
  exact add_le_add (add_le_add (add_le_add hmul le_rfl) le_rfl) le_rfl

private theorem twoDirectionProfile_le_step {n C a : ℕ}
    {X : List (Fin n)} {G : History n}
    (hgrid : RightwardGridStep X G C a)
    (hreflect : RightwardGridStep (X.map Fin.rev) (reflectHistory G) C a)
    {D d k : ℕ} (hD : 0 < D) (hd : 2 ≤ d) (hfactor : d ≤ X.length ⌈/⌉ D) (hk : 2 ≤ k) :
    (twoDirectionProfile X D G : ℝ) ≤ ((2 * C : ℕ) : ℝ) *
      ((k : ℝ) * twoDirectionProfile X (D * d) G + (G.card : ℝ) / k +
        ((X.length ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor a d +
        ((X.length ⌈/⌉ D : ℕ) : ℝ) * d / k) := by
  have hs := rightwardProfile_le_step hgrid hD hd hfactor hk
  have hr := rightwardProfile_le_step hreflect hD hd
    (by simpa only [List.length_map] using hfactor) hk
  rw [List.length_map, card_reflectHistory] at hr
  let U : ℝ := (G.card : ℝ) / k +
    ((X.length ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor a d +
      ((X.length ⌈/⌉ D : ℕ) : ℝ) * d / k
  let K := (k : ℝ) * twoDirectionProfile X (D * d) G
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hs' : (rightwardProfile X D G : ℝ) ≤ (C : ℝ) *
      ((k : ℝ) * rightwardProfile X (D * d) G + U) := by
    convert hs using 1; simp only [U]; ring
  have hr' : (rightwardProfile (X.map Fin.rev) D (reflectHistory G) : ℝ) ≤ (C : ℝ) *
      ((k : ℝ) * rightwardProfile (X.map Fin.rev) (D * d) (reflectHistory G) + U) := by
    convert hr using 1; simp only [U]; ring
  calc
    (twoDirectionProfile X D G : ℝ)
      = (rightwardProfile X D G : ℝ) +
          (rightwardProfile (X.map Fin.rev) D (reflectHistory G) : ℝ) := by
        simp only [twoDirectionProfile, Nat.cast_add]
    _ ≤ _ := add_le_add hs' hr'
    _ = (C : ℝ) * (K + 2 * U) := by
        simp only [K, twoDirectionProfile, Nat.cast_add]; ring
    _ ≤ (C : ℝ) * (2 * (K + U)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hK]) (Nat.cast_nonneg C)
    _ = _ := by push_cast; simp only [K, U]; ring

/-- End-to-end conditional linear point bound: any `s`-pattern-avoiding weakly visible history
satisfying a single-direction `RightwardGridStep` bound and a unit-width profile budget has at
most `A * X.length` points for a constant `A` depending only on `(s, B, C, a)`. -/
theorem exists_card_le_mul_length_of_rightward_grid_step (s B C a : ℕ)
    (hstep : ∀ {n : ℕ} {Y : List (Fin n)} {H : History n} {σ : Equiv.Perm (Fin s)},
      2 ≤ s → Y.length = n → WeaklyVisible Y H →
      AvoidsPermutation σ (initialGrid Y) → RightwardGridStep Y H C a) :
    ∃ A : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (X : List (Fin n)) (G : History n),
      X.length = n →
      WeaklyVisible X G →
      AvoidsPermutation π (initialGrid X) →
      G.card ≤ B * (X.length + twoDirectionProfile X 1 G) →
      G.card ≤ A * X.length := by
  by_cases hs : 2 ≤ s
  · obtain ⟨A₀, hA₀⟩ := Multiscale.exists_linear_constant_of_grid_step (2 * C) a B
    obtain ⟨A, hA⟩ := exists_nat_ge A₀
    refine ⟨A, fun π n X G hlen hweak havoid hunit => ?_⟩
    have hcoeff : ((2 * C : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * C) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 2 * C)).le
    have hreflect : AvoidsPermutation (π.trans Fin.revPerm) (initialGrid (X.map Fin.rev)) := by
      rw [initialGrid_reflect]
      exact (avoidsPermutation_rev_col_iff π (initialGrid X)).mpr havoid
    have hunitR : (G.card : ℝ) ≤ (B : ℝ) * (X.length + (twoDirectionProfile X 1 G : ℝ)) := by
      exact_mod_cast hunit
    have hbound := hA₀ X.length (G.card : ℝ) (twoDirectionProfile X 1 G : ℝ)
      (fun D => (twoDirectionProfile X D G : ℝ)) hunitR (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (fun _ hD => by simp [twoDirectionProfile_eq_zero_of_length_le hweak hD])
      (fun D d k hD hd hfactor hk =>
        (twoDirectionProfile_le_step (hstep hs hlen hweak havoid)
          (hstep hs (by simpa only [List.length_map] using hlen)
            (weaklyVisible_reflectHistory hweak) hreflect) hD hd hfactor hk).trans
          (mul_le_mul_of_nonneg_right hcoeff
            (by unfold Multiscale.logFactor; positivity)))
    exact_mod_cast hbound.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  · refine ⟨0, fun π n X G _ hweak havoid _ => ?_⟩
    have hempty : initialGrid X = ∅ := eq_empty_of_avoidsPermutation_of_le_one (by omega) havoid
    have hzero : X.length = 0 := by
      simpa only [hempty, Finset.card_empty] using (card_initialGrid X).symm
    have hGempty : G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      have ⟨hlo, hhi⟩ := hweak.row_bounds hp
      omega
    simp [hGempty]

end Cslib.DataStructure.SplayTree.Geometry
