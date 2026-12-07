/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotIntervalBundling
import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGridCounting
import CslibFrontier.Foundations.Combinatorics.IntervalBundling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting pairs in a coarsening's bundles

A bundle pair is ordered by its child source band. Interior pairs in each parent-vertex and
source-band class charge to fine-grid contacts, while the two extremes of each class account for
the remaining pairs. Applying `mul_sum_bundle_sizes_le` yields a coarse parent family controlling
the child family size up to the fine contact budget and boundary pairs.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.exists_coarseParentFamily_card_bound`: existence of an
  admissible coarse parent subfamily controlling the child family size.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib

/-! ### Bundle pair-charging arithmetic -/

private theorem mul_bundle_size_le_four_mul_pairs {k q : ℕ} (hk : 2 ≤ k) (hkq : k ≤ q) :
    k * q ≤ 4 * q.choose 2 := by
  have hq1 : 1 ≤ q := by omega
  have hchoose := Nat.add_one_mul_choose_eq (q - 1) 1
  simp only [Nat.choose_one_right, Nat.sub_add_cancel hq1] at hchoose
  have hfactor : k ≤ 2 * (q - 1) := by omega
  have hmul := Nat.mul_le_mul_left q hfactor
  nlinarith

private theorem mul_bundle_size_le_square_add_four_mul_pairs (k q : ℕ) (hk : 2 ≤ k) :
    k * q ≤ k * k + 4 * q.choose 2 := by
  by_cases hq : q < k
  · exact (Nat.mul_le_mul_left k (le_of_lt hq)).trans (Nat.le_add_right _ _)
  · exact (mul_bundle_size_le_four_mul_pairs hk (by omega : k ≤ q)).trans (Nat.le_add_left _ _)

private theorem mul_sum_bundle_sizes_le {I : Type*} (S : Finset I) (size : I → ℕ)
    (k : ℕ) (hk : 2 ≤ k) :
    k * (∑ i ∈ S, size i) ≤ k * k * S.card + 4 * ∑ i ∈ S, (size i).choose 2 := by
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ S) =>
    mul_bundle_size_le_square_add_four_mul_pairs k (size i) hk
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ S, (k * k + 4 * (size i).choose 2) := hsum
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum]
      ring

/-! ### Parent bundling across source vertices -/

private def parentRepresentativeFibre {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (G : History n) (E : Finset (Point n)) (v : ℕ × ℕ) : Finset (Point n) :=
  E.filter fun p => sourceVertex X W G p = v

private theorem parentFibre_subset {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (G : History n) (E : Finset (Point n)) (v : ℕ × ℕ) :
    parentRepresentativeFibre X W G E v ⊆ E :=
  Finset.filter_subset _ _

private structure ParentBundling {n : ℕ} (X : List (Fin n)) (D d : ℕ)
    (G : History n) (E : Finset (Point n)) where
  atVertex : ∀ v, IntervalBundling (parentRepresentativeFibre X (D * d) G E v)
    (extendedRepresentativeLeft X (D * d)) extendedRepresentativeRight
  retained : ∀ v, IsCoarseRightwardFamily X (D * d) G (atVertex v).representatives
  source_inj : ∀ v c, Set.InjOn (sourceBand G D) ((atVertex v).bundle c)

namespace ParentBundling

variable {n : ℕ} {X : List (Fin n)} {D d : ℕ} {G : History n} {E : Finset (Point n)}

private def assigned (B : ParentBundling X D d G E) (p : Point n) : Point n :=
  (B.atVertex (sourceVertex X (D * d) G p)).assign p

private def representatives (B : ParentBundling X D d G E) : Finset (Point n) :=
  E.image B.assigned

private theorem assigned_mem_atVertex (B : ParentBundling X D d G E)
    {v : ℕ × ℕ} {p : Point n} (hp : p ∈ E)
    (hv : sourceVertex X (D * d) G p = v) :
    B.assigned p ∈ (B.atVertex v).representatives := by
  have heq := congrArg (fun u => (B.atVertex u).assign p) hv
  change B.assigned p = (B.atVertex v).assign p at heq
  rw [heq]
  exact (B.atVertex v).assign_mem p (Finset.mem_filter.mpr ⟨hp, hv⟩)

private theorem assigned_vertex (B : ParentBundling X D d G E) {p : Point n} (hp : p ∈ E) :
    sourceVertex X (D * d) G (B.assigned p) = sourceVertex X (D * d) G p :=
  (Finset.mem_filter.mp ((B.atVertex _).representatives_subset
    (B.assigned_mem_atVertex hp rfl))).2

private theorem representative_atVertex (B : ParentBundling X D d G E)
    {c : Point n} (hc : c ∈ B.representatives) :
    c ∈ (B.atVertex (sourceVertex X (D * d) G c)).representatives := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
  rw [B.assigned_vertex hp]
  exact B.assigned_mem_atVertex hp rfl

private theorem representatives_subset (B : ParentBundling X D d G E) :
    B.representatives ⊆ E := fun _ hp =>
  (Finset.mem_filter.mp ((B.atVertex _).representatives_subset
    (B.representative_atVertex hp))).1

private theorem admissible (B : ParentBundling X D d G E) :
    IsCoarseRightwardFamily X (D * d) G B.representatives where
  width_pos := (B.retained (0, 0)).width_pos
  subset_strictlyVisible := fun _ hp =>
    (B.retained _).subset_strictlyVisible (B.representative_atVertex hp)
  rightward := fun p hp => (B.retained _).rightward p (B.representative_atVertex hp)
  source_empty := fun p hp => (B.retained _).source_empty p (B.representative_atVertex hp)
  receipt_after := fun p hp => (B.retained _).receipt_after p (B.representative_atVertex hp)
  rays_disjoint := fun p hp q hq hne hv => (B.retained _).rays_disjoint p
    (B.representative_atVertex hp) q (by rw [hv]; exact B.representative_atVertex hq) hne hv
  key_band_inj := fun p hp q hq hv hb => (B.retained _).key_band_inj p
    (B.representative_atVertex hp) q (by rw [hv]; exact B.representative_atVertex hq) hv hb

private def members (B : ParentBundling X D d G E) (c : Point n) : Finset (Point n) :=
  E.filter fun p => B.assigned p = c

private theorem mem_members {B : ParentBundling X D d G E} {p c : Point n} :
    p ∈ B.members c ↔ p ∈ E ∧ B.assigned p = c := Finset.mem_filter

private theorem mem_local_bundle {B : ParentBundling X D d G E}
    {p c : Point n} (hm : p ∈ B.members c) :
    p ∈ (B.atVertex (sourceVertex X (D * d) G c)).bundle c := by
  have ⟨hp, ha⟩ := mem_members.mp hm
  have hv : sourceVertex X (D * d) G p = sourceVertex X (D * d) G c :=
    (B.assigned_vertex hp).symm.trans (congrArg _ ha)
  have heq := congrArg (fun u => (B.atVertex u).assign p) hv
  exact IntervalBundling.mem_bundle.mpr
    ⟨Finset.mem_filter.mpr ⟨hp, hv⟩, heq.symm.trans ha⟩

private theorem mem_local_bundle_at {B : ParentBundling X D d G E} {v : ℕ × ℕ}
    {x c : Point n} (hx : x ∈ E) (hxc : B.assigned x = c)
    (hcv : sourceVertex X (D * d) G c = v) :
    x ∈ (B.atVertex v).bundle c := by
  have heq := congrArg (fun u => (B.atVertex u).bundle c) hcv
  change (B.atVertex (sourceVertex X (D * d) G c)).bundle c = (B.atVertex v).bundle c at heq
  rw [← heq]
  exact mem_local_bundle (mem_members.mpr ⟨hx, hxc⟩)

private theorem source_inj_members (B : ParentBundling X D d G E) (c : Point n) :
    Set.InjOn (sourceBand G D) (↑(B.members c) : Set (Point n)) :=
  fun _ hp _ hq h => B.source_inj _ c (mem_local_bundle hp) (mem_local_bundle hq) h

private theorem endpoint_inj (B : ParentBundling X D d G E)
    {c c' : Point n} (hc : c ∈ B.representatives) (hc' : c' ∈ B.representatives)
    (hv : sourceVertex X (D * d) G c = sourceVertex X (D * d) G c')
    (hr : extendedRepresentativeRight c = extendedRepresentativeRight c') : c = c' := by
  by_contra hne
  let b := B.atVertex (sourceVertex X (D * d) G c)
  have hcB : c ∈ b.representatives := B.representative_atVertex hc
  have hs := congrArg (fun v => (B.atVertex v).representatives) hv
  change b.representatives = (B.atVertex (sourceVertex X (D * d) G c')).representatives at hs
  have hc'B : c' ∈ b.representatives := by rw [hs]; exact B.representative_atVertex hc'
  rcases b.representatives_disjoint c hcB c' hc'B hne with h | h
  · exact (not_le_of_gt (extendedRepresentative_proper X _ c')) (hr ▸ h)
  · exact (not_le_of_gt (extendedRepresentative_proper X _ c)) (hr.symm ▸ h)

end ParentBundling

private theorem coarseRightwardFamily_mono {n : ℕ} {X : List (Fin n)} {D : ℕ}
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

private theorem exists_parentBundling {n : ℕ} {X : List (Fin n)} {D d : ℕ}
    {G : History n} {E : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, sourceBand G (D * d) p) ∉
        uniformOccupied X (D * d))
    (hafter : ∀ p ∈ E, sourceBand G (D * d) p < uniformTimeBand (D * d) p.2)
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      sourceVertex X D G p = sourceVertex X D G q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q) :
    Nonempty (ParentBundling X D d G E) := by
  have hex (v : ℕ × ℕ) :=
    exists_parent_intervalBundling
      (coarseRightwardFamily_mono hE (parentFibre_subset X (D * d) G E v)) hd
      (fun p hp => hempty p (parentFibre_subset X (D * d) G E v hp))
      (fun p hp => hafter p (parentFibre_subset X (D * d) G E v hp))
      (fun _ hp _ hq => (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
      (fun p hp q hq => hbandInj p (parentFibre_subset X (D * d) G E v hp)
        q (parentFibre_subset X (D * d) G E v hq))
  choose B hfamily hsource using hex
  exact ⟨⟨B, hfamily, hsource⟩⟩

namespace ParentBundling

variable {n : ℕ} {X : List (Fin n)} {D d : ℕ} {G : History n} {E : Finset (Point n)}

private def pairs (B : ParentBundling X D d G E) : Finset (Point n × Point n) :=
  (E ×ˢ E).filter fun pq => B.assigned pq.1 = B.assigned pq.2 ∧
    sourceBand G D pq.1 < sourceBand G D pq.2

private theorem mem_pairs {B : ParentBundling X D d G E} {pq : Point n × Point n} :
    pq ∈ B.pairs ↔ pq.1 ∈ E ∧ pq.2 ∈ E ∧ B.assigned pq.1 = B.assigned pq.2 ∧
      sourceBand G D pq.1 < sourceBand G D pq.2 := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, and_assoc]

private theorem same_parent_vertex (B : ParentBundling X D d G E) {pq : Point n × Point n}
    (hpq : pq ∈ B.pairs) :
    sourceVertex X (D * d) G pq.1 = sourceVertex X (D * d) G pq.2 := by
  obtain ⟨hp, hq, heq, _⟩ := mem_pairs.mp hpq
  exact (B.assigned_vertex hp).symm.trans ((congrArg _ heq).trans (B.assigned_vertex hq))

private theorem card_pairs_eq_sum (B : ParentBundling X D d G E) :
    B.pairs.card = ∑ c ∈ B.representatives, (B.members c).card.choose 2 := by
  classical
  have hc (c : Point n) :
      (B.pairs.filter fun p => B.assigned p.2 = c) =
        (B.members c).offDiag.filter
          (fun p => sourceBand G D p.1 < sourceBand G D p.2) := by
    ext p
    simp only [Finset.mem_filter, mem_pairs, Finset.mem_offDiag, mem_members]
    constructor
    · rintro ⟨⟨hp, hq, ha, hlt⟩, heq⟩
      exact ⟨⟨⟨hp, ha.trans heq⟩, ⟨hq, heq⟩,
        fun h => hlt.ne (congrArg (sourceBand G D) h)⟩, hlt⟩
    · rintro ⟨⟨⟨hp, ha⟩, ⟨hq, heq⟩, _⟩, hlt⟩
      exact ⟨⟨hp, hq, ha.trans heq.symm, hlt⟩, heq⟩
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun p : Point n × Point n => B.assigned p.2)
    (t := B.representatives)
    (fun p hp => Finset.mem_image.mpr ⟨p.2, (mem_pairs.mp hp).2.1, rfl⟩)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hc]
  exact card_orderedPairs _ _ (B.source_inj_members c)

private theorem mul_card_le (B : ParentBundling X D d G E) (k : ℕ) (hk : 2 ≤ k) :
    k * E.card ≤ k * k * B.representatives.card + 4 * B.pairs.card := by
  classical
  have hsum : ∑ c ∈ B.representatives, (B.members c).card = E.card := by
    simpa only [members, representatives] using (Finset.card_eq_sum_card_image B.assigned E).symm
  rw [← hsum, B.card_pairs_eq_sum]
  exact mul_sum_bundle_sizes_le _ _ k hk

private def pairClass (X : List (Fin n)) (D d : ℕ) (G : History n)
    (pq : Point n × Point n) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (sourceVertex X (D * d) G pq.2, sourceBand G D pq.1 % d, sourceBand G D pq.2 % d)

private def pairRank (B : ParentBundling X D d G E) (pq : Point n × Point n) : ℤ :=
  extendedRepresentativeRight (B.assigned pq.2)

private theorem child_bands_eq_of_pairClass_eq (B : ParentBundling X D d G E)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    (h : pairClass X D d G a = pairClass X D d G b) :
    sourceBand G D a.1 = sourceBand G D b.1 ∧ sourceBand G D a.2 = sourceBand G D b.2 := by
  have hva := B.same_parent_vertex ha
  have hvb := B.same_parent_vertex hb
  have hq : sourceVertex X (D * d) G a.2 = sourceVertex X (D * d) G b.2 := congrArg Prod.fst h
  have hp := hva.trans (hq.trans hvb.symm)
  have hdiv₁ : sourceBand G (D * d) a.1 = sourceBand G (D * d) b.1 := congrArg Prod.fst hp
  have hdiv₂ : sourceBand G (D * d) a.2 = sourceBand G (D * d) b.2 := congrArg Prod.fst hq
  simp only [sourceBand_mul] at hdiv₁ hdiv₂
  have hmod₁ := congrArg (fun z => z.2.1) h
  have hmod₂ := congrArg (fun z => z.2.2) h
  simp only [pairClass] at hmod₁ hmod₂
  exact ⟨by rw [← Nat.mod_add_div (sourceBand G D a.1) d, hmod₁, hdiv₁, Nat.mod_add_div],
    by rw [← Nat.mod_add_div (sourceBand G D a.2) d, hmod₂, hdiv₂, Nat.mod_add_div]⟩

private theorem assigned_eq_of_pairClass_pairRank (B : ParentBundling X D d G E)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    (hc : pairClass X D d G a = pairClass X D d G b) (hr : B.pairRank a = B.pairRank b) :
    B.assigned a.2 = B.assigned b.2 := by
  have haE := (mem_pairs.mp ha).2.1
  have hbE := (mem_pairs.mp hb).2.1
  exact B.endpoint_inj
    (Finset.mem_image.mpr ⟨a.2, haE, rfl⟩) (Finset.mem_image.mpr ⟨b.2, hbE, rfl⟩)
    ((B.assigned_vertex haE).trans ((congrArg Prod.fst hc).trans (B.assigned_vertex hbE).symm)) hr

private theorem pair_eq_of_child_bands_eq_assigned_eq (B : ParentBundling X D d G E)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    (h₁ : sourceBand G D a.1 = sourceBand G D b.1)
    (h₂ : sourceBand G D a.2 = sourceBand G D b.2)
    (hc : B.assigned a.2 = B.assigned b.2) : a = b := by
  obtain ⟨ha₁, ha₂, haeq, _⟩ := mem_pairs.mp ha
  obtain ⟨hb₁, hb₂, hbeq, _⟩ := mem_pairs.mp hb
  exact Prod.ext
    (B.source_inj_members _ (mem_members.mpr ⟨ha₁, haeq⟩)
      (mem_members.mpr ⟨hb₁, hbeq.trans hc.symm⟩) h₁)
    (B.source_inj_members _ (mem_members.mpr ⟨ha₂, rfl⟩)
      (mem_members.mpr ⟨hb₂, hc.symm⟩) h₂)

private theorem pairClass_rank_injOn (B : ParentBundling X D d G E) :
    Set.InjOn (fun pq => (pairClass X D d G pq, B.pairRank pq))
      (↑B.pairs : Set (Point n × Point n)) := by
  intro a ha b hb heq
  have hc := congrArg Prod.fst heq
  obtain ⟨h₁, h₂⟩ := B.child_bands_eq_of_pairClass_eq ha hb hc
  exact B.pair_eq_of_child_bands_eq_assigned_eq ha hb h₁ h₂
    (B.assigned_eq_of_pairClass_pairRank ha hb hc (congrArg Prod.snd heq))

private def contactCharge (G : History n) (D : ℕ)
    (pq : Point n × Point n) (w : Point n) : Prop :=
  w.1 = pq.2.1 ∧ uniformTimeBand D w.2 = sourceBand G D pq.1

private theorem contactCharge_unique (B : ParentBundling X D d G E)
    (hE : IsCoarseRightwardFamily X D G E) (hd : 0 < d)
    (hafter : ∀ p ∈ E, sourceBand G (D * d) p < uniformTimeBand (D * d) p.2)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    {w : Point n} (hwa : contactCharge G D a w) (hwb : contactCharge G D b w) : a = b := by
  have hca : sourceBand G D a.1 = sourceBand G D b.1 := hwa.2.symm.trans hwb.2
  have hpar : sourceBand G (D * d) a.2 = sourceBand G (D * d) b.2 :=
    (congrArg Prod.fst (B.same_parent_vertex ha)).symm.trans
      ((by simpa only [sourceBand_mul] using congrArg (fun u => u / d) hca :
        sourceBand G (D * d) a.1 = sourceBand G (D * d) b.1).trans
        (congrArg Prod.fst (B.same_parent_vertex hb)))
  have haE := (mem_pairs.mp ha).2.1
  have hbE := (mem_pairs.mp hb).2.1
  obtain ⟨haG, _, _, haRow, _, haPos, _⟩ := mem_strictlyVisible.mp (hE.subset_strictlyVisible haE)
  obtain ⟨hbG, _, _, hbRow, _, hbPos, _⟩ := mem_strictlyVisible.mp (hE.subset_strictlyVisible hbE)
  have hW := Nat.mul_pos hE.width_pos hd
  have hAs : colHeightBelow G a.2.1 a.2.2 ≤ uniformBandLast (D * d) (sourceBand G (D * d) a.2) :=
    ((uniformTimeBand_eq_iff hW haPos).mp rfl).2
  have hBs : colHeightBelow G b.2.1 b.2.2 ≤ uniformBandLast (D * d) (sourceBand G (D * d) b.2) :=
    ((uniformTimeBand_eq_iff hW hbPos).mp rfl).2
  have hAt := ((uniformTimeBand_eq_iff hW (by omega : 0 < a.2.2)).mp rfl).1
  have hBt := ((uniformTimeBand_eq_iff hW (by omega : 0 < b.2.2)).mp rfl).1
  have hq : a.2 = b.2 := outgoing_strictlyVisible_eq_of_key_eq haG hbG hAs
    (by rwa [hpar]) ((uniformBandLast_lt_first (hafter a.2 haE)).trans_le hAt)
    (by rw [hpar]; exact (uniformBandLast_lt_first (hafter b.2 hbE)).trans_le hBt)
    (hwa.1.symm.trans hwb.1)
  exact B.pair_eq_of_child_bands_eq_assigned_eq ha hb hca
    (congrArg (sourceBand G D) hq) (congrArg B.assigned hq)

private theorem noOriginalInSlab_of_parent_gap {a b q : Point n} {s t : ℤ}
    (ha : (uniformKeyBand (D * d) a.1, sourceBand G (D * d) a) ∉
      uniformOccupied X (D * d))
    (hb : (uniformKeyBand (D * d) b.1, sourceBand G (D * d) b) ∉
      uniformOccupied X (D * d))
    (hab : sourceVertex X (D * d) G a = sourceVertex X (D * d) G b)
    (haq : sourceBand G (D * d) a = sourceBand G (D * d) q)
    (hs : colHeightBelow G a.1 a.2 ≤ s) (ht : t ≤ colHeightBelow G q.1 q.2) :
    NoOriginalInSlab X s t a.1 b.1 := by
  intro p hp hsp hpt hkey
  let W := D * d
  let u := sourceBand G W a
  have habTime : sourceBand G W a = sourceBand G W b := congrArg Prod.fst hab
  have hgap : SameEmptyGap (uniformOccupied X W) u
      (uniformKeyBand W a.1) (uniformKeyBand W b.1) := by
    refine ⟨ha, ?_, ?_⟩
    · change (uniformKeyBand W b.1, sourceBand G W a) ∉ uniformOccupied X W
      rw [habTime]
      exact hb
    · have heq := congrArg Prod.snd hab
      change gapIndex (uniformOccupied X W) (sourceBand G W a) (uniformKeyBand W a.1) =
        gapIndex (uniformOccupied X W) (sourceBand G W b) (uniformKeyBand W b.1) at heq
      rw [← habTime] at heq
      exact heq
  have htime : uniformTimeBand W p.2 = u := by
    apply le_antisymm
    · have hh := uniformTimeBand_monotone W (hpt.trans ht)
      change uniformTimeBand W p.2 ≤ sourceBand G W q at hh
      rwa [← haq] at hh
    · exact uniformTimeBand_monotone W (hs.trans hsp.le)
  have hlo := hkey.1
  have hhi := hkey.2
  simp only [min_le_iff, le_max_iff] at hlo hhi
  have hbetween : min (uniformKeyBand W a.1) (uniformKeyBand W b.1) ≤ uniformKeyBand W p.1 ∧
      uniformKeyBand W p.1 ≤ max (uniformKeyBand W a.1) (uniformKeyBand W b.1) := by
    simp only [min_le_iff, le_max_iff]
    exact ⟨hlo.imp (fun h => uniformKeyBand_monotone W h) (fun h => uniformKeyBand_monotone W h),
      hhi.imp (fun h => uniformKeyBand_monotone W h) (fun h => uniformKeyBand_monotone W h)⟩
  exact (sameEmptyGap_iff_no_occupied_between _ _ _ _).mp hgap _ hbetween
    (Finset.mem_image.mpr ⟨p, hp, Prod.ext rfl htime⟩)

private theorem fibre_sameSource_disjoint
    (hE : IsCoarseRightwardFamily X D G E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, sourceBand G (D * d) p) ∉
        uniformOccupied X (D * d))
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      sourceVertex X D G p = sourceVertex X D G q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q)
    (v : ℕ × ℕ) :
    ∀ x ∈ parentRepresentativeFibre X (D * d) G E v,
      ∀ y ∈ parentRepresentativeFibre X (D * d) G E v,
      x ≠ y → sourceBand G D x = sourceBand G D y →
      extendedRepresentativeRight x ≤ extendedRepresentativeLeft X (D * d) y ∨
        extendedRepresentativeRight y ≤ extendedRepresentativeLeft X (D * d) x := by
  intro x hx y hy hxy hsource
  obtain ⟨hxE, hxv⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyE, hyv⟩ := Finset.mem_filter.mp hy
  exact extendedRepresentative_disjoint_of_same_parent_child hE hd hempty hbandInj
    hxE hyE hxy (hxv.trans hyv.symm) hsource

private theorem exists_contactCharge (B : ParentBundling X D d G E)
    (hG : WeaklyVisible X G) (hE : IsCoarseRightwardFamily X D G E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, sourceBand G (D * d) p) ∉
        uniformOccupied X (D * d))
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      sourceVertex X D G p = sourceVertex X D G q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q)
    {p : Point n × Point n} (hp : p ∈ B.pairs)
    (hprev : ∃ a ∈ B.pairs,
      pairClass X D d G a = pairClass X D d G p ∧ B.pairRank a < B.pairRank p)
    (hnext : ∃ b ∈ B.pairs,
      pairClass X D d G b = pairClass X D d G p ∧ B.pairRank p < B.pairRank b) :
    ∃ w ∈ G, contactCharge G D p w := by
  obtain ⟨a, ha, haLab, haRank⟩ := hprev
  obtain ⟨b, hb, hbLab, hbRank⟩ := hnext
  obtain ⟨ha₁, ha₂, hae, _⟩ := mem_pairs.mp ha
  obtain ⟨hp₁, hp₂, hpe, hpl⟩ := mem_pairs.mp hp
  obtain ⟨hb₁, hb₂, hbe, _⟩ := mem_pairs.mp hb
  obtain ⟨has₁, _⟩ := B.child_bands_eq_of_pairClass_eq ha hp haLab
  obtain ⟨hbs₁, hbs₂⟩ := B.child_bands_eq_of_pairClass_eq hb hp hbLab
  let v := sourceVertex X (D * d) G p.2
  have haLoc : sourceVertex X (D * d) G (B.assigned a.2) = v :=
    (B.assigned_vertex ha₂).trans (congrArg Prod.fst haLab)
  have hbLoc : sourceVertex X (D * d) G (B.assigned b.2) = v :=
    (B.assigned_vertex hb₂).trans (congrArg Prod.fst hbLab)
  have hvisA := hE.subset_strictlyVisible ha₁
  have hvisB := hE.subset_strictlyVisible hb₁
  have hvisP := hE.subset_strictlyVisible hp₂
  obtain ⟨_, _, _, _, hposA, _⟩ := (mem_strictlyVisible.mp hvisA).2
  obtain ⟨_, _, _, _, hposB, _⟩ := (mem_strictlyVisible.mp hvisB).2
  obtain ⟨_, _, _, _, hposP, _⟩ := (mem_strictlyVisible.mp hvisP).2
  have hA := (uniformTimeBand_eq_iff hE.width_pos hposA).mp has₁
  have hB := (uniformTimeBand_eq_iff hE.width_pos hposB).mp hbs₁
  have hP := (uniformTimeBand_eq_iff hE.width_pos hposP).mp rfl
  have hAparent : sourceVertex X (D * d) G a.1 = v :=
    (B.same_parent_vertex ha).trans (congrArg Prod.fst haLab)
  have hBparent : sourceVertex X (D * d) G b.1 = v :=
    (B.same_parent_vertex hb).trans (congrArg Prod.fst hbLab)
  have hnorig := noOriginalInSlab_of_parent_gap (hempty a.1 ha₁) (hempty b.1 hb₁)
    (hAparent.trans hBparent.symm)
    (show sourceBand G (D * d) a.1 = sourceBand G (D * d) p.2 from congrArg Prod.fst hAparent)
    hA.2 le_rfl
  have hpos : 0 < uniformBandFirst D (sourceBand G D p.1) := by
    unfold uniformBandFirst; positivity
  obtain ⟨t, htlo, hthi, htmem⟩ := exists_touch_of_interior_shared_bundle hG
    (B.atVertex v) (sourceBand G D)
    (fibre_sameSource_disjoint hE hd hempty hbandInj v)
    (mem_local_bundle_at ha₁ hae haLoc)
    (mem_local_bundle_at hp₁ hpe (B.assigned_vertex hp₂))
    (mem_local_bundle_at hb₁ hbe hbLoc)
    (mem_local_bundle_at hp₂ rfl (B.assigned_vertex hp₂))
    (mem_local_bundle_at hb₂ rfl hbLoc)
    haRank hbRank has₁ hbs₂.symm hvisA hvisB hvisP hpos hA.1 hB.1 hA.2 hB.2
    ((uniformBandLast_lt_first hpl).trans_le hP.1) hnorig
  exact ⟨(p.2.1, t), htmem, rfl,
    (uniformTimeBand_eq_iff hE.width_pos (lt_of_lt_of_le hpos htlo)).mpr ⟨htlo, hthi⟩⟩

private theorem card_pairs_le (B : ParentBundling X D d G E)
    (hG : WeaklyVisible X G) (hE : IsCoarseRightwardFamily X D G E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, sourceBand G (D * d) p) ∉
        uniformOccupied X (D * d))
    (hafter : ∀ p ∈ E, sourceBand G (D * d) p < uniformTimeBand (D * d) p.2)
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      sourceVertex X D G p = sourceVertex X D G q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q) :
    B.pairs.card ≤ G.card +
      2 * ((E.image (sourceVertex X (D * d) G)).card * (d * d)) := by
  classical
  let labels := (E.image (sourceVertex X (D * d) G)) ×ˢ (Finset.range d ×ˢ Finset.range d)
  have hcard := card_le_of_interior_charge B.pairs labels G
    (pairClass X D d G) B.pairRank (contactCharge G D) (by
      intro p hp
      have hpE := (mem_pairs.mp hp).2.1
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p.2, hpE, rfl⟩,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd),
          Finset.mem_range.mpr (Nat.mod_lt _ hd)⟩⟩)
    B.pairClass_rank_injOn
    (fun _ hp hpast hfuture => B.exists_contactCharge hG hE hd hempty hbandInj hp hpast hfuture)
    (fun _ ha _ hb _ hwa hwb => B.contactCharge_unique hE hd hafter ha hb hwa hwb)
  simpa only [labels, Finset.card_product, Finset.card_range] using hcard

end ParentBundling

/-- Starting from the rightward points left by the concrete grid filters, bundling retains an actual
admissible parent subfamily whose size controls the child family up to the fine contact budget and
two boundary pairs per parent vertex and child-band pair. -/
theorem exists_coarseParentFamily_card_bound {n : ℕ} {X : List (Fin n)} {D d : ℕ}
    {G : History n} {E : Finset (Point n)}
    (hG : WeaklyVisible X G) (hE : IsCoarseRightwardFamily X D G E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, sourceBand G (D * d) p) ∉
        uniformOccupied X (D * d))
    (hafter : ∀ p ∈ E, sourceBand G (D * d) p < uniformTimeBand (D * d) p.2)
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      sourceVertex X D G p = sourceVertex X D G q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ E' ⊆ E, IsCoarseRightwardFamily X (D * d) G E' ∧
      k * E.card ≤ k * k * E'.card +
        4 * (G.card + 2 * ((E.image (sourceVertex X (D * d) G)).card *
          (d * d))) := by
  obtain ⟨B⟩ := exists_parentBundling hE hd hempty hafter hbandInj
  exact ⟨B.representatives, B.representatives_subset, B.admissible,
    (B.mul_card_le k hk).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 (B.card_pairs_le hG hE hd hempty hafter hbandInj)) _)⟩

end Cslib.DataStructure.SplayTree.Geometry
