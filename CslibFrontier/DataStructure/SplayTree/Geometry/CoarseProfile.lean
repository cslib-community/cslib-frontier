/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.MultiscaleSchedule
public import CslibFrontier.DataStructure.SplayTree.Geometry.RepresentativeSnapshot
public import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGrid
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.MarcusTardos
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarse representative profiles and two-direction grid-step reduction

This module defines the side and ray-disjointness predicates for coarse representative families,
bounds the number of occupied uniform cells via the Marcus–Tardos theorem, defines the rightward
and two-direction representative profiles `rightwardProfile` and `twoDirectionProfile` on a
`RepresentativeSnapshot`, proves unit-width reflection symmetry (`reflect_unit_leftward`), and
reduces the two-direction profile step to `SnapshotRightwardGridStep`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.representativeSide`,
  `Cslib.DataStructure.SplayTree.Geometry.RepresentativeRaysDisjoint`: left/right side selector
  and orientation-aware ray disjointness.
* `Cslib.DataStructure.SplayTree.Geometry.RepresentativeSnapshot.sourceBand`, `sourceVertex`:
  coarse previous-date band and `(timeBand, gapIndex)` source vertex.
* `Cslib.DataStructure.SplayTree.Geometry.RepresentativeSnapshot.IsCoarseRepresentativeFamily`,
  `rightwardFamilies`, `rightwardProfile`, `twoDirectionProfile`: admissible coarse
  representative families and their extremal profiles.
* `Cslib.DataStructure.SplayTree.Geometry.SnapshotRightwardGridStep`: single-direction coarse
  contraction step hypothesis for a snapshot.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.card_uniformOccupied_le`: Marcus–Tardos linear bound on
  `uniformOccupied X D` for any `k : ℕ`.
* `Cslib.DataStructure.SplayTree.Geometry.RepresentativeSnapshot.reflect_unit_leftward`:
  leftward unit-width families reflect to rightward unit-width families.
* `RepresentativeSnapshot.twoDirectionProfile_le_step_of_snapshot`:
  combining original and reflected grid-step bounds yields the two-direction profile step.
* `Cslib.DataStructure.SplayTree.Geometry.length_eq_zero_of_avoidsPermutation_of_size_le_one`:
  avoiding a permutation of size at most `1` forces an empty access list.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### Side, ray-disjointness, and Marcus–Tardos uniform-occupancy bound -/

/-- `true` selects representatives strictly left of their access column; `false` selects the
rightward side. -/
@[expose] def representativeSide {n : ℕ} (X : List (Fin n)) (p : Point n) : Bool :=
  decide (p.1 < accessColAt X p)

/-- Orientation-aware ray disjointness: for `leftward = true`, disjoint leftward rays; for
`leftward = false`, disjoint rightward rays. -/
@[expose] def RepresentativeRaysDisjoint {n : ℕ} (X : List (Fin n)) (leftward : Bool)
    (p q : Point n) : Prop :=
  if leftward then accessColAt X p ≤ q.1 ∨ accessColAt X q ≤ p.1
  else RightRaysDisjoint X p q

theorem uniformTimeBand_one_inj {s t : ℤ} (hs : 0 < s) (ht : 0 < t)
    (h : uniformTimeBand 1 s = uniformTimeBand 1 t) : s = t := by
  simp only [uniformTimeBand, Nat.div_one] at h
  omega

theorem uniformOccupied_avoids {n k : ℕ} {X : List (Fin n)} {π : Equiv.Perm (Fin k)}
    (D : ℕ) (havoid : AvoidsPermutation π (initialGrid X)) :
    AvoidsPermutation π (uniformOccupied X D) :=
  avoidsPermutation_image_monotone
    (uniformKeyBand_monotone D) (uniformTimeBand_monotone D) havoid

theorem uniformOccupied_coordinates_lt_bandCount {n : ℕ} {X : List (Fin n)}
    (hlen : X.length = n) {D : ℕ} (hD : 0 < D) {q : ℕ × ℕ}
    (hq : q ∈ uniformOccupied X D) :
    q.1 < Multiscale.bandCount X.length D ∧ q.2 < Multiscale.bandCount X.length D := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  have hcover : X.length ≤ Multiscale.bandCount X.length D * D := by
    simpa only [Nat.mul_comm] using Multiscale.bandCount_covers X.length D hD
  have hdiv : ∀ j, j < X.length → j / D < Multiscale.bandCount X.length D := fun j hj =>
    (Nat.div_lt_iff_lt_mul hD).mpr (lt_of_lt_of_le hj hcover)
  have hkey : p.1.val < X.length := by have := p.1.isLt; omega
  obtain ⟨hlo, hhi⟩ := row_bounds_of_mem_initialGrid hp
  exact ⟨hdiv _ hkey, hdiv _ (by omega)⟩

/-- Marcus–Tardos linear bound on the number of occupied `D × D` cells of `initialGrid X`. -/
theorem card_uniformOccupied_le {n k : ℕ} {X : List (Fin n)}
    {π : Equiv.Perm (Fin k)} (hlen : X.length = n)
    {D : ℕ} (hD : 0 < D) (havoid : AvoidsPermutation π (initialGrid X)) :
    (uniformOccupied X D).card ≤
      permutationLinearConstant k * Multiscale.bandCount X.length D := by
  classical
  let O := uniformOccupied X D
  let B := Multiscale.bandCount X.length D
  have hcoords : ∀ q ∈ O, q.1 < B ∧ q.2 < B :=
    fun q hq => uniformOccupied_coordinates_lt_bandCount hlen hD hq
  have hproj : ∀ proj : ℕ × ℕ → ℕ, (∀ q ∈ O, proj q < B) → (O.image proj).card ≤ B :=
    fun proj hlt => (Finset.card_le_card fun j hj => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (hlt q hq)).trans_eq (Finset.card_range B)
  exact card_le_permutationLinearConstant_mul_of_card_le B
    (hproj Prod.fst fun q hq => (hcoords q hq).1)
    (hproj Prod.snd fun q hq => (hcoords q hq).2)
    (uniformOccupied_avoids D havoid)

/-! ### Coarse representative families and profiles -/

namespace RepresentativeSnapshot

/-- Time band of the previous contact date `S.previousDate p`. -/
@[expose] def sourceBand {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) (p : Point n) : ℕ :=
  uniformTimeBand D (S.previousDate p)

theorem sourceBand_mul {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D d : ℕ) (p : Point n) : S.sourceBand (D * d) p = S.sourceBand D p / d := by
  simp only [sourceBand, uniformTimeBand, Nat.div_div_eq_div_mul]

@[simp] theorem sourceBand_reflect {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) (p : Point n) : S.reflect.sourceBand D (reflectPoint p) = S.sourceBand D p := by
  simp only [sourceBand, previousDate_reflect]

/-- Coarse `(timeBand, gapIndex)` source vertex of representative `p` at width `D`. -/
@[expose] def sourceVertex {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) (p : Point n) : ℕ × ℕ :=
  (S.sourceBand D p, gapIndex (uniformOccupied X D) (S.sourceBand D p) (uniformKeyBand D p.1))

/-- An admissible coarse representative family at width `D` and orientation `leftward`. -/
structure IsCoarseRepresentativeFamily {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) (leftward : Bool) (E : Finset (Point n)) : Prop where
  /-- Band width `D` is positive. -/
  width_pos : 0 < D
  /-- Every member is a strict representative of `S`. -/
  subset_representatives : E ⊆ S.representatives
  /-- Every member lies on the chosen orientation side `leftward`. -/
  side : ∀ p ∈ E, representativeSide X p = leftward
  /-- Every member's coarse source cell is unoccupied in `uniformOccupied X D`. -/
  source_empty : ∀ p ∈ E,
    (uniformKeyBand D p.1, S.sourceBand D p) ∉ uniformOccupied X D
  /-- Every member's receipt time band strictly exceeds its source time band. -/
  receipt_after : ∀ p ∈ E, S.sourceBand D p < uniformTimeBand D p.2
  /-- Distinct members sharing a `sourceVertex` have disjoint rays. -/
  rays_disjoint : ∀ p ∈ E, ∀ q ∈ E, p ≠ q →
    S.sourceVertex D p = S.sourceVertex D q → RepresentativeRaysDisjoint X leftward p q
  /-- Within a `sourceVertex`, members occupy distinct coarse key bands. -/
  key_band_inj : ∀ p ∈ E, ∀ q ∈ E, S.sourceVertex D p = S.sourceVertex D q →
    uniformKeyBand D p.1 = uniformKeyBand D q.1 → p = q

theorem IsCoarseRepresentativeFamily.mono {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {D : ℕ} {leftward : Bool} {E E' : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily D leftward E) (hsub : E' ⊆ E) :
    S.IsCoarseRepresentativeFamily D leftward E' where
  width_pos := hE.width_pos
  subset_representatives := hsub.trans hE.subset_representatives
  side := fun p hp => hE.side p (hsub hp)
  source_empty := fun p hp => hE.source_empty p (hsub hp)
  receipt_after := fun p hp => hE.receipt_after p (hsub hp)
  rays_disjoint := fun p hp q hq => hE.rays_disjoint p (hsub hp) q (hsub hq)
  key_band_inj := fun p hp q hq => hE.key_band_inj p (hsub hp) q (hsub hq)

theorem empty_coarseRepresentativeFamily {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    {D : ℕ} (hD : 0 < D) (leftward : Bool) : S.IsCoarseRepresentativeFamily D leftward ∅ where
  width_pos := hD
  subset_representatives := Finset.empty_subset _
  side := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  source_empty := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  receipt_after := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  rays_disjoint := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  key_band_inj := fun _ hp => False.elim (Finset.notMem_empty _ hp)

theorem IsCoarseRepresentativeFamily.rightward {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {D : ℕ} {E : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily D false E) {p : Point n} (hp : p ∈ E) :
    accessColAt X p < p.1 := by
  have hne := (mem_representatives.mp (hE.subset_representatives hp)).2.2.1
  have hnot : ¬ p.1 < accessColAt X p := by
    simpa only [representativeSide, decide_eq_false_iff_not] using hE.side p hp
  exact lt_of_le_of_ne (le_of_not_gt hnot) hne.symm

open scoped Classical in
/-- Finite set of all admissible rightward coarse representative families of width `D`. -/
noncomputable def rightwardFamilies {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) : Finset (Finset (Point n)) :=
  S.representatives.powerset.filter (S.IsCoarseRepresentativeFamily D false)

theorem mem_rightwardFamilies {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {D : ℕ} {E : Finset (Point n)} :
    E ∈ S.rightwardFamilies D ↔ S.IsCoarseRepresentativeFamily D false E := by
  classical
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.mem_powerset.mpr
    h.subset_representatives, h⟩⟩

/-- Maximum cardinality of an admissible rightward coarse representative family of width `D`. -/
noncomputable def rightwardProfile {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) : ℝ :=
  (S.rightwardFamilies D).fold max 0 (fun E => (E.card : ℝ))

theorem rightwardProfile_nonneg {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) : 0 ≤ S.rightwardProfile D := by
  rw [rightwardProfile, Finset.le_fold_max]
  exact Or.inl le_rfl

theorem card_family_le_rightwardProfile {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {D : ℕ} {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D false E) :
    (E.card : ℝ) ≤ S.rightwardProfile D := by
  rw [rightwardProfile, Finset.le_fold_max]
  exact Or.inr ⟨E, mem_rightwardFamilies.mpr hE, le_rfl⟩

theorem rightwardProfile_le_of_bound {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {D : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ E, S.IsCoarseRepresentativeFamily D false E → (E.card : ℝ) ≤ A) :
    S.rightwardProfile D ≤ A := by
  rw [rightwardProfile, Finset.fold_max_le]
  exact ⟨hA, fun E hE => hbound E (mem_rightwardFamilies.mp hE)⟩

theorem exists_rightwardProfile_max {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    {D : ℕ} (hD : 0 < D) :
    ∃ E, S.IsCoarseRepresentativeFamily D false E ∧ (E.card : ℝ) = S.rightwardProfile D := by
  classical
  have hnonempty : (S.rightwardFamilies D).Nonempty :=
    ⟨∅, mem_rightwardFamilies.mpr (S.empty_coarseRepresentativeFamily hD false)⟩
  obtain ⟨E, hE, hmax⟩ := Finset.exists_max_image (S.rightwardFamilies D)
    (fun E => (E.card : ℝ)) hnonempty
  have hfamily := mem_rightwardFamilies.mp hE
  exact ⟨E, hfamily, le_antisymm (card_family_le_rightwardProfile hfamily)
    (rightwardProfile_le_of_bound (Nat.cast_nonneg _) (fun F hF =>
      hmax F (mem_rightwardFamilies.mpr hF)))⟩

theorem IsCoarseRepresentativeFamily.eq_empty_of_length_le {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {D : ℕ} {leftward : Bool} {E : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily D leftward E) (hD : X.length ≤ D) : E = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hrep := mem_representatives.mp (hE.subset_representatives hp)
  obtain ⟨hlo, hhi⟩ := S.row_bounds p hrep.1
  have hidx : (p.2 - 1).toNat < D := by omega
  have hafter := hE.receipt_after p hp
  rw [uniformTimeBand, Nat.div_eq_of_lt hidx] at hafter
  omega

theorem rightwardProfile_eq_zero_of_length_le {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) {D : ℕ} (hD : X.length ≤ D) : S.rightwardProfile D = 0 := by
  apply le_antisymm _ (S.rightwardProfile_nonneg D)
  exact rightwardProfile_le_of_bound le_rfl fun E hE => by
    rw [hE.eq_empty_of_length_le hD, Finset.card_empty, Nat.cast_zero]

/-! ### Reflection of unit-width families and two-direction profile -/

private theorem keyBetween_iff_unitBands {n : ℕ} (a b z : Fin n) :
    keyBetween a b z ↔
      min (uniformKeyBand 1 a) (uniformKeyBand 1 b) ≤ uniformKeyBand 1 z ∧
        uniformKeyBand 1 z ≤ max (uniformKeyBand 1 a) (uniformKeyBand 1 b) := by
  simp only [keyBetween, min_le_iff, le_max_iff, uniformKeyBand, Nat.div_one, Fin.le_def]

private theorem sameEmptyGap_one_iff {n : ℕ} (X : List (Fin n)) (D : ℕ) (a b : Fin n) :
    SameEmptyGap (uniformOccupied X 1) D (uniformKeyBand 1 a) (uniformKeyBand 1 b) ↔
      ∀ p ∈ initialGrid X, uniformTimeBand 1 p.2 = D → ¬ keyBetween a b p.1 := by
  rw [sameEmptyGap_iff_no_occupied_between]
  constructor
  · intro h p hp htime hkey
    exact h (uniformKeyBand 1 p.1) ((keyBetween_iff_unitBands a b p.1).mp hkey)
      (Finset.mem_image.mpr ⟨p, hp, Prod.ext rfl htime⟩)
  · intro h z hz hocc
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hocc
    have hzkey : uniformKeyBand 1 p.1 = z := congrArg Prod.fst heq
    rw [← hzkey] at hz
    exact h p hp (congrArg Prod.snd heq) ((keyBetween_iff_unitBands a b p.1).mpr hz)

/-- Reflection preserves the empty interval between two keys at unit width. -/
theorem sameEmptyGap_one_reflect_iff {n : ℕ} (X : List (Fin n)) (D : ℕ)
    (a b : Fin n) :
    SameEmptyGap (uniformOccupied (X.map Fin.rev) 1) D (uniformKeyBand 1 a.rev)
        (uniformKeyBand 1 b.rev) ↔
      SameEmptyGap (uniformOccupied X 1) D (uniformKeyBand 1 a) (uniformKeyBand 1 b) := by
  rw [sameEmptyGap_one_iff, sameEmptyGap_one_iff, initialGrid_reflect]
  constructor
  · intro h p hp htime hkey
    exact h (reflectPoint p) (mem_reflectHistory.mpr hp) htime
      ((keyBetween_rev a b p.1).mpr hkey)
  · intro h p hp htime hkey
    obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    exact h q (mem_reflectHistory.mp hp) htime ((keyBetween_rev a b q.1).mp hkey)

private theorem reflect_unit_leftward_source_empty {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {E : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily 1 true E) {p : Point n} (hp : p ∈ E) :
    (uniformKeyBand 1 p.1.rev, S.sourceBand 1 p) ∉ uniformOccupied (X.map Fin.rev) 1 := by
  have h := hE.source_empty p hp
  exact ((sameEmptyGap_one_reflect_iff X (S.sourceBand 1 p) p.1 p.1).mpr ⟨h, h, rfl⟩).1

private theorem reflect_unit_leftward_sourceVertex {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {E : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily 1 true E) {p q : Point n} (hp : p ∈ E) (hq : q ∈ E)
    (hv : S.reflect.sourceVertex 1 (reflectPoint p) =
      S.reflect.sourceVertex 1 (reflectPoint q)) :
    S.sourceVertex 1 p = S.sourceVertex 1 q := by
  have ht : S.sourceBand 1 p = S.sourceBand 1 q := by
    simpa only [sourceVertex, sourceBand_reflect] using congrArg Prod.fst hv
  have hgap : SameEmptyGap (uniformOccupied (X.map Fin.rev) 1) (S.sourceBand 1 p)
      (uniformKeyBand 1 p.1.rev) (uniformKeyBand 1 q.1.rev) := by
    refine ⟨reflect_unit_leftward_source_empty hE hp, ?_, ?_⟩
    · simpa only [ht] using reflect_unit_leftward_source_empty hE hq
    · have h2 := congrArg Prod.snd hv
      simp only [sourceVertex, sourceBand_reflect, ht] at h2
      rw [ht]
      exact h2
  refine Prod.ext ht ?_
  simpa only [sourceVertex, ht] using ((sameEmptyGap_one_reflect_iff X
    (S.sourceBand 1 p) p.1 q.1).mp hgap).2.2

/-- An admissible leftward unit family becomes a rightward unit family in the reflected
snapshot. -/
theorem IsCoarseRepresentativeFamily.reflect_unit_leftward
    {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily 1 true E) :
    S.reflect.IsCoarseRepresentativeFamily 1 false (reflectHistory E) := by
  refine ⟨hE.width_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [representatives_reflect]
    exact Finset.image_subset_image hE.subset_representatives hp
  · intro p hp
    obtain ⟨p, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    have hl : p.1 < accessColAt X p := by
      simpa only [representativeSide, decide_eq_true_eq] using hE.side p (mem_reflectHistory.mp hp)
    unfold representativeSide
    rw [accessColAt_reflect]
    simpa only [reflectPoint, Fin.rev_lt_rev, decide_eq_false_iff_not] using not_lt_of_ge hl.le
  · intro p hp
    obtain ⟨p, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    rw [sourceBand_reflect]
    exact reflect_unit_leftward_source_empty hE (mem_reflectHistory.mp hp)
  · intro p hp
    obtain ⟨p, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    rw [sourceBand_reflect]
    exact hE.receipt_after p (mem_reflectHistory.mp hp)
  · intro p hp q hq hne hv
    obtain ⟨p, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) q
    have hpE := mem_reflectHistory.mp hp
    have hqE := mem_reflectHistory.mp hq
    have h := hE.rays_disjoint p hpE q hqE (fun h => hne (congrArg reflectPoint h))
      (reflect_unit_leftward_sourceVertex hE hpE hqE hv)
    change RightRaysDisjoint (X.map Fin.rev) (reflectPoint p) (reflectPoint q)
    unfold RightRaysDisjoint
    rw [accessColAt_reflect, accessColAt_reflect]
    simpa only [reflectPoint, Fin.rev_le_rev, RepresentativeRaysDisjoint, ite_true, or_comm] using h
  · intro p hp q hq hv hk
    obtain ⟨p, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) q
    have hpE := mem_reflectHistory.mp hp
    have hqE := mem_reflectHistory.mp hq
    have hkey : p.1 = q.1 := Fin.rev_injective (Fin.ext (by
      simpa only [uniformKeyBand, Nat.div_one, reflectPoint] using hk))
    exact congrArg reflectPoint (hE.key_band_inj p hpE q hqE
      (reflect_unit_leftward_sourceVertex hE hpE hqE hv) (congrArg (uniformKeyBand 1) hkey))

/-- Paired profile summing the rightward profile of `S` and of its horizontal reflection. -/
@[expose] noncomputable def twoDirectionProfile {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) (D : ℕ) : ℝ :=
  S.rightwardProfile D + S.reflect.rightwardProfile D

theorem twoDirectionProfile_nonneg {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) : 0 ≤ S.twoDirectionProfile D :=
  add_nonneg (S.rightwardProfile_nonneg D) (S.reflect.rightwardProfile_nonneg D)

theorem twoDirectionProfile_eq_zero_of_length_le {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) {D : ℕ} (hD : X.length ≤ D) : S.twoDirectionProfile D = 0 := by
  unfold twoDirectionProfile
  rw [S.rightwardProfile_eq_zero_of_length_le hD,
    S.reflect.rightwardProfile_eq_zero_of_length_le (by simpa only [List.length_map] using hD)]
  exact zero_add 0

end RepresentativeSnapshot

/-! ### Two-direction grid-step reduction -/

/-- Rightward coarse-family contraction step hypothesis for a fixed snapshot `S`. -/
@[expose] def SnapshotRightwardGridStep {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) (C a : ℕ) : Prop :=
  ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ Multiscale.bandCount X.length D → 2 ≤ k →
    ∀ E, S.IsCoarseRepresentativeFamily D false E →
      ∃ E' ⊆ E, S.IsCoarseRepresentativeFamily (D * d) false E' ∧
        (E.card : ℝ) ≤ (C : ℝ) *
          ((k : ℝ) * E'.card + (S.grid.card : ℝ) / k +
            (Multiscale.bandCount X.length D : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor a d +
            (Multiscale.bandCount X.length D : ℝ) * d / k)

private theorem rightwardProfile_le_step {n C a : ℕ}
    {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (hgrid : SnapshotRightwardGridStep S C a)
    {D d k : ℕ} (hD : 0 < D) (hd : 2 ≤ d) (hfactor : d ≤ Multiscale.bandCount X.length D)
    (hk : 2 ≤ k) :
    S.rightwardProfile D ≤ (C : ℝ) *
      ((k : ℝ) * S.rightwardProfile (D * d) + (S.grid.card : ℝ) / k +
        (Multiscale.bandCount X.length D : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor a d +
        (Multiscale.bandCount X.length D : ℝ) * d / k) := by
  obtain ⟨E, hE, hmax⟩ := S.exists_rightwardProfile_max hD
  obtain ⟨E', _, hE', hcard⟩ := hgrid D d k hD hd hfactor hk E hE
  rw [← hmax]
  apply hcard.trans
  have hmul := mul_le_mul_of_nonneg_left
    (RepresentativeSnapshot.card_family_le_rightwardProfile hE') (Nat.cast_nonneg k)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add hmul le_rfl) le_rfl) le_rfl) (Nat.cast_nonneg C)

/-- Applying the rightward grid step in both key orders bounds `twoDirectionProfile` by the same
expression with twice the coefficient. -/
theorem RepresentativeSnapshot.twoDirectionProfile_le_step_of_snapshot {n C a : ℕ}
    {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (hgrid : SnapshotRightwardGridStep S C a)
    (hreflect : SnapshotRightwardGridStep S.reflect C a)
    {D d k : ℕ} (hD : 0 < D) (hd : 2 ≤ d) (hfactor : d ≤ Multiscale.bandCount X.length D)
    (hk : 2 ≤ k) :
    S.twoDirectionProfile D ≤ ((2 * C : ℕ) : ℝ) *
      ((k : ℝ) * S.twoDirectionProfile (D * d) + (S.grid.card : ℝ) / k +
        (Multiscale.bandCount X.length D : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor a d +
        (Multiscale.bandCount X.length D : ℝ) * d / k) := by
  have hs := rightwardProfile_le_step S hgrid hD hd hfactor hk
  have hr := rightwardProfile_le_step S.reflect hreflect hD hd
    (by simpa only [List.length_map] using hfactor) hk
  have hcard : S.reflect.grid.card = S.grid.card := card_reflectHistory S.grid
  rw [List.length_map, hcard] at hr
  let U : ℝ := (S.grid.card : ℝ) / k +
    (Multiscale.bandCount X.length D : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor a d +
      (Multiscale.bandCount X.length D : ℝ) * d / k
  let K := (k : ℝ) * S.twoDirectionProfile (D * d)
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (S.twoDirectionProfile_nonneg _)
  have hs' : S.rightwardProfile D ≤ (C : ℝ) *
      ((k : ℝ) * S.rightwardProfile (D * d) + U) := by
    convert hs using 1
    simp only [U]
    ring
  have hr' : S.reflect.rightwardProfile D ≤ (C : ℝ) *
      ((k : ℝ) * S.reflect.rightwardProfile (D * d) + U) := by
    convert hr using 1
    simp only [U]
    ring
  calc
    S.twoDirectionProfile D ≤ _ := add_le_add hs' hr'
    _ = C * (K + 2 * U) := by simp only [K, RepresentativeSnapshot.twoDirectionProfile]; ring
    _ ≤ C * (2 * (K + U)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hK]) (Nat.cast_nonneg C)
    _ = _ := by push_cast; simp only [K, U]; ring

/-- Avoiding a permutation pattern of size at most `1` forces an empty access list. -/
theorem length_eq_zero_of_avoidsPermutation_of_size_le_one {n s : ℕ}
    {X : List (Fin n)} (π : Equiv.Perm (Fin s)) (hs : s ≤ 1)
    (havoid : AvoidsPermutation π (initialGrid X)) : X.length = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · exact (havoid (containsPermutation_zero π (initialGrid X))).elim
  · have hempty : initialGrid X = ∅ := eq_empty_of_avoidsPermutation_one havoid
    have hcard := card_initialGrid X
    rw [hempty, Finset.card_empty] at hcard
    exact hcard.symm

end Cslib.DataStructure.SplayTree.Geometry
