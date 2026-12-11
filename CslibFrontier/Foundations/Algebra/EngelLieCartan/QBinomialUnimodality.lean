/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Powerset

import CslibFrontier.Foundations.Algebra.EngelLieCartan.Sl2Weyl
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian `q`-Binomial Coefficients, Box Partitions, and Sylvester–Stanley–Proctor Unimodality

This module defines the Gaussian `q`-binomial coefficients `qBinomCoeff n k d` and rectangular box
partitions `BoxPartition k m d`, constructs the explicit bijection between
`BoxPartition k (n - k) d` and `k`-element subsets of `Fin n` with shifted element sum
`d + k(k - 1)/2`, and proves Sylvester's unimodality theorem via Proctor's `sl_2(ℚ)`
representation on `⋀^k V(n - 1)` together with Hard Lefschetz from `Sl2Weyl`.

## Main results

* `Cslib.Algebra.LieAndSl2.qBinomCoeff`: coefficient of `q^d` in `[n choose k]_q`, defined by the
  `q`-Pascal recurrence (computable and axiom-free).
* `Cslib.Algebra.LieAndSl2.BoxPartition`: integer partitions of `d` fitting inside a `k × m` box.
* `Cslib.Algebra.LieAndSl2.sylvester_stanley_qBinomCoeff_unimodal`: proves the bijection with
  shifted-sum `k`-subsets, subset cardinality identity, symmetry `qBinomCoeff n k d =
  qBinomCoeff n k (k(n - k) - d)`, ascending/descending unimodality, and peaking at
  `d = k(n - k) / 2`.

## Implementation notes

* Proctor's `sl_2(ℚ)` operators `proctorE`, `proctorF`, `proctorH` are defined uniformly over
  adjacent edges `r : Fin (n - 1)` via `proctorEdgeOp`, swapping `edgeHi r ↔ edgeLo r` with edge
  weight `(r + 1)(n - r - 1)`.
* Verification of `[E, F] = H` factors cleanly through the symmetric two-step summand
  `proctorStepTerm`, off-diagonal commutation (`proctorStepTerm_comm`), diagonal cancellation
  (`proctorStepTerm_reverse`), and telescoping (`proctorDiag_diff_eq`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

/-! ### Gaussian `q`-binomial coefficients and `BoxPartition` bijection -/

/-- Coefficient of `q^d` in the Gaussian binomial polynomial `[n choose k]_q`, defined by the
`q`-Pascal recurrence `[n + 1 choose k + 1]_q = [n choose k + 1]_q + q^{n - k} [n choose k]_q`. -/
@[expose] def qBinomCoeff : ℕ → ℕ → ℕ → ℕ
  | _, 0, d => if d = 0 then 1 else 0
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, d =>
      if n < k then 0
      else qBinomCoeff n (k + 1) d +
        if n - k ≤ d then qBinomCoeff n k (d - (n - k)) else 0

/-- An integer partition of `d` fitting inside a `k × m` rectangle (at most `k` parts, each at
most `m`, stored in weakly decreasing order). -/
structure BoxPartition (k m d : ℕ) where
  /-- The `k` parts in weakly decreasing order. -/
  parts : Fin k → ℕ
  /-- Parts are weakly decreasing (`i ≤ j → parts j ≤ parts i`). -/
  antitone : ∀ ⦃i j : Fin k⦄, i ≤ j → parts j ≤ parts i
  /-- Each part is bounded above by the box width `m`. -/
  le_width : ∀ i : Fin k, parts i ≤ m
  /-- The parts sum to `d`. -/
  sum_eq : (∑ i : Fin k, parts i) = d

section Combinatorics

variable {n k : ℕ}

private lemma qBinomCoeff_eq_zero_of_lt {d : ℕ} (h : n < k) :
    qBinomCoeff n k d = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [qBinomCoeff]
      exact ite_eq_left (by omega : n < k)

private lemma orderEmbOfFin_gap {S : Finset (Fin n)} (hcard : S.card = k) :
    ∀ (i j : Fin k), i ≤ j →
      (S.orderEmbOfFin hcard i).val + (j.val - i.val) ≤ (S.orderEmbOfFin hcard j).val := by
  intro i j hij
  have hstep : ∀ d : ℕ, ∀ (a b : Fin k), b.val = a.val + d →
      (S.orderEmbOfFin hcard a).val + d ≤ (S.orderEmbOfFin hcard b).val := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have hEq : a = b := Fin.ext (by omega)
      subst hEq
      omega
    | succ d ih =>
      intro a b hab
      let b' : Fin k := ⟨a.val + d, by omega⟩
      have h1 := ih a b' rfl
      have hlt : b' < b := by
        rw [Fin.lt_def]
        dsimp only [b']
        omega
      have hstrict := (S.orderEmbOfFin hcard).strictMono hlt
      have hval : (S.orderEmbOfFin hcard b').val < (S.orderEmbOfFin hcard b).val :=
        Fin.lt_def.mp hstrict
      omega
  have hij_val : i.val ≤ j.val := Fin.le_def.mp hij
  exact hstep (j.val - i.val) i j (by omega)

private lemma orderEmbOfFin_ge_idx {S : Finset (Fin n)} (hcard : S.card = k)
    (i : Fin k) : i.val ≤ (S.orderEmbOfFin hcard i).val := by
  have h0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hgap := orderEmbOfFin_gap hcard ⟨0, h0⟩ i (Fin.le_def.mpr (Nat.zero_le _))
  dsimp only at hgap
  omega

private lemma orderEmbOfFin_sub_le {S : Finset (Fin n)} (hcard : S.card = k)
    (i : Fin k) : (S.orderEmbOfFin hcard i).val - i.val ≤ n - k := by
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let last : Fin k := ⟨k - 1, by omega⟩
  have hgap := orderEmbOfFin_gap hcard i last (by
    rw [Fin.le_def]
    dsimp only [last]
    omega)
  have hlt : (S.orderEmbOfFin hcard last).val < n := (S.orderEmbOfFin hcard last).isLt
  dsimp only [last] at hgap
  omega

private lemma sum_finset_ge_min {S : Finset (Fin n)} (hcard : S.card = k) :
    k * (k - 1) / 2 ≤ ∑ s ∈ S, s.val := by
  rw [← Finset.sum_range_id k, ← Fin.sum_univ_eq_sum_range (fun m => m) k]
  have hsum : ∑ s ∈ S, s.val = ∑ i : Fin k, (S.orderEmbOfFin hcard i).val := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ S hcard]
    rw [Finset.sum_image (fun a _ b _ h => (S.orderEmbOfFin hcard).injective h)]
  rw [hsum]
  exact Finset.sum_le_sum fun i _ => orderEmbOfFin_ge_idx hcard i

private lemma boxPartitionToEmb_strictMono {d : ℕ} (hkn : k ≤ n) (bp : BoxPartition k (n - k) d) :
    StrictMono (fun i : Fin k => (⟨bp.parts i.rev + i.val, by
      have hw := bp.le_width i.rev
      omega⟩ : Fin n)) := by
  intro i j hij
  have hant := bp.antitone (Fin.rev_le_rev.mpr (le_of_lt hij))
  exact Fin.mk_lt_mk.mpr (by omega)

private def boxPartitionToEmb {d : ℕ} (hkn : k ≤ n) (bp : BoxPartition k (n - k) d) :
    Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨bp.parts i.rev + i.val, by
      have hw := bp.le_width i.rev
      omega⟩)
    (boxPartitionToEmb_strictMono hkn bp)

private lemma boxPartitionToEmb_card_and_sum {d : ℕ} (hkn : k ≤ n) (bp : BoxPartition k (n - k) d) :
    (Finset.univ.image (boxPartitionToEmb hkn bp)).card = k ∧
      (∑ s ∈ Finset.univ.image (boxPartitionToEmb hkn bp), s.val) = d + k * (k - 1) / 2 := by
  refine ⟨by rw [Finset.card_image_of_injective _ (boxPartitionToEmb hkn bp).injective,
    Finset.card_fin], ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => (boxPartitionToEmb hkn bp).injective h)]
  have hsplit : ∑ i : Fin k, (boxPartitionToEmb hkn bp i).val =
      (∑ i : Fin k, bp.parts i.rev) + ∑ i : Fin k, i.val := by
    rw [← Finset.sum_add_distrib]
    rfl
  have hrev : (∑ i : Fin k, bp.parts i.rev) = ∑ i : Fin k, bp.parts i :=
    Equiv.sum_comp Fin.revPerm bp.parts
  rw [hsplit, hrev, bp.sum_eq,
    Fin.sum_univ_eq_sum_range (fun m => m) k, Finset.sum_range_id]

private lemma subsetToBoxPartition_antitone {S : Finset (Fin n)} (hcard : S.card = k) :
    ∀ ⦃i j : Fin k⦄, i ≤ j →
      (S.orderEmbOfFin hcard j.rev).val - j.rev.val ≤
        (S.orderEmbOfFin hcard i.rev).val - i.rev.val := by
  intro i j hij
  have hgap := orderEmbOfFin_gap hcard j.rev i.rev (Fin.rev_le_rev.mpr hij)
  omega

private lemma subsetToBoxPartition_sum_eq {d : ℕ} {S : Finset (Fin n)} (hcard : S.card = k)
    (hsum : (∑ s ∈ S, s.val) = d + k * (k - 1) / 2) :
    (∑ i : Fin k, ((S.orderEmbOfFin hcard i.rev).val - i.rev.val)) = d := by
  let e : Fin k ↪o Fin n := S.orderEmbOfFin hcard
  have hrev : (∑ i : Fin k, ((e i.rev).val - i.rev.val)) =
      ∑ i : Fin k, ((e i).val - i.val) :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin k => (e i).val - i.val)
  change (∑ i : Fin k, ((e i.rev).val - i.rev.val)) = d
  rw [hrev]
  have hadd : (∑ i : Fin k, ((e i).val - i.val)) + ∑ i : Fin k, i.val = ∑ i : Fin k, (e i).val := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (orderEmbOfFin_ge_idx hcard i)
  have hSe : ∑ i : Fin k, (e i).val = ∑ s ∈ S, s.val := by
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S hcard]
    rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
  rw [hSe, hsum, Fin.sum_univ_eq_sum_range (fun m => m) k, Finset.sum_range_id] at hadd
  omega

private lemma boxPartitionEquivSubsets_left_inv {d : ℕ} (hkn : k ≤ n)
    (bp : BoxPartition k (n - k) d) :
    BoxPartition.mk
      (fun i : Fin k =>
        ((Finset.univ.image (boxPartitionToEmb hkn bp)).orderEmbOfFin
          (boxPartitionToEmb_card_and_sum hkn bp).left i.rev).val - i.rev.val)
      (subsetToBoxPartition_antitone (boxPartitionToEmb_card_and_sum hkn bp).left)
      (fun i => orderEmbOfFin_sub_le (boxPartitionToEmb_card_and_sum hkn bp).left i.rev)
      (subsetToBoxPartition_sum_eq (boxPartitionToEmb_card_and_sum hkn bp).left
        (boxPartitionToEmb_card_and_sum hkn bp).right) = bp := by
  cases bp with
  | mk parts ant lew sumeq =>
    let f := boxPartitionToEmb hkn ⟨parts, ant, lew, sumeq⟩
    have hcard : (Finset.univ.image f).card = k :=
      (boxPartitionToEmb_card_and_sum hkn ⟨parts, ant, lew, sumeq⟩).left
    have hemb : ∀ i : Fin k, (Finset.univ.image f).orderEmbOfFin hcard i = f i := fun i =>
      (congrFun (Finset.orderEmbOfFin_unique hcard
        (fun j => Finset.mem_image_of_mem f (Finset.mem_univ j)) f.strictMono) i).symm
    have hparts : (fun i : Fin k =>
        ((Finset.univ.image f).orderEmbOfFin hcard i.rev).val - i.rev.val) = parts := by
      funext i
      rw [hemb]
      change (parts i.rev.rev + i.rev.val) - i.rev.val = parts i
      rw [Fin.rev_rev, Nat.add_sub_cancel]
    simp only [BoxPartition.mk.injEq]
    exact hparts

private lemma boxPartitionEquivSubsets_right_inv {d : ℕ} (hkn : k ≤ n)
    (S : {S : Finset (Fin n) // S.card = k ∧ (∑ s ∈ S, s.val) = d + k * (k - 1) / 2}) :
    Finset.univ.image (boxPartitionToEmb hkn
      { parts := fun i => (S.val.orderEmbOfFin S.property.left i.rev).val - i.rev.val
        antitone := subsetToBoxPartition_antitone S.property.left
        le_width := fun i => orderEmbOfFin_sub_le S.property.left i.rev
        sum_eq := subsetToBoxPartition_sum_eq S.property.left S.property.right }) = S.val := by
  let e : Fin k ↪o Fin n := S.val.orderEmbOfFin S.property.left
  trans Finset.univ.image e
  · refine Finset.image_congr fun i _ => ?_
    apply Fin.ext
    change ((e i.rev.rev).val - i.rev.rev.val) + i.val = (e i).val
    rw [Fin.rev_rev]
    exact Nat.sub_add_cancel (orderEmbOfFin_ge_idx S.property.left i)
  · exact Finset.image_orderEmbOfFin_univ S.val S.property.left

/-- Bijection between `BoxPartition k (n - k) d` and `k`-subsets of `Fin n` with shifted element
sum `d + k(k - 1)/2`. -/
private def boxPartitionEquivSubsets (n k d : ℕ) (hkn : k ≤ n) :
    BoxPartition k (n - k) d ≃
      {S : Finset (Fin n) // S.card = k ∧ (∑ s ∈ S, s.val) = d + k * (k - 1) / 2} where
  toFun bp := ⟨Finset.univ.image (boxPartitionToEmb hkn bp), boxPartitionToEmb_card_and_sum hkn bp⟩
  invFun S :=
    { parts := fun i => (S.val.orderEmbOfFin S.property.left i.rev).val - i.rev.val
      antitone := subsetToBoxPartition_antitone S.property.left
      le_width := fun i => orderEmbOfFin_sub_le S.property.left i.rev
      sum_eq := subsetToBoxPartition_sum_eq S.property.left S.property.right }
  left_inv bp := boxPartitionEquivSubsets_left_inv hkn bp
  right_inv S := Subtype.ext (boxPartitionEquivSubsets_right_inv hkn S)

private lemma last_notMem_map_castSuccEmb (T : Finset (Fin n)) :
    Fin.last n ∉ T.map Fin.castSuccEmb := by
  intro hmem
  rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
  exact Fin.castSucc_ne_last i hi

private lemma filter_castSucc_map_eq {S : Finset (Fin (n + 1))} (hnot : Fin.last n ∉ S) :
    (Finset.univ.filter fun i : Fin n => i.castSucc ∈ S).map Fin.castSuccEmb = S := by
  ext x
  simp only [Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    have hne : x ≠ Fin.last n := fun h => hnot (h ▸ hx)
    have hlt : x.val < n := by
      have hxlt := x.isLt
      have hvalne : x.val ≠ n := fun h => hne (Fin.ext h)
      omega
    have heq : (⟨x.val, hlt⟩ : Fin n).castSucc = x := Fin.ext rfl
    exact ⟨⟨x.val, hlt⟩, heq.symm ▸ hx, heq⟩

private lemma card_subsets_zero (m d : ℕ) :
    ((Finset.univ : Finset (Finset (Fin m))).filter fun S =>
      S.card = 0 ∧ (∑ s ∈ S, s.val) = d + 0 * (0 - 1) / 2).card = qBinomCoeff m 0 d := by
  simp only [qBinomCoeff, Nat.zero_mul, Nat.zero_div, add_zero]
  by_cases hd0 : d = 0
  · subst hd0
    have hfilt : ((Finset.univ : Finset (Finset (Fin m))).filter fun S =>
        S.card = 0 ∧ (∑ s ∈ S, s.val) = 0) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Finset.card_eq_zero.mp h.left, fun h => h ▸ ⟨rfl, rfl⟩⟩
    rw [hfilt, Finset.card_singleton, ite_eq_left rfl]
  · rw [ite_eq_right hd0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨hc, hs⟩
    rw [Finset.card_eq_zero.mp hc, Finset.sum_empty] at hs
    exact hd0 hs.symm

private lemma tri_succ (k : ℕ) : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
  have h1 : (∑ i : Fin (k + 1), i.val) = (k + 1) * (k + 1 - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun m => m) (k + 1), Finset.sum_range_id]
  rw [Fin.sum_univ_castSucc] at h1
  simp only [Fin.val_castSucc, Fin.val_last] at h1
  rw [Fin.sum_univ_eq_sum_range (fun m => m) k, Finset.sum_range_id] at h1
  exact h1.symm

/-- The number of `k`-element subsets of `Fin n` with element sum `d + k(k - 1)/2` equals
`qBinomCoeff n k d` whenever `k ≤ n`. -/
private lemma card_subsets_eq_qBinomCoeff :
    ∀ (n k d : ℕ), k ≤ n →
      ((Finset.univ : Finset (Finset (Fin n))).filter fun S =>
        S.card = k ∧ (∑ s ∈ S, s.val) = d + k * (k - 1) / 2).card = qBinomCoeff n k d := by
  intro n
  induction n with
  | zero =>
    intro k d hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact card_subsets_zero 0 d
  | succ n ih =>
    intro k d hk
    cases k with
    | zero => exact card_subsets_zero (n + 1) d
    | succ k =>
      have hnk : ¬ (n < k) := by omega
      simp only [qBinomCoeff, ite_eq_right hnk]
      let A := (Finset.univ : Finset (Finset (Fin (n + 1)))).filter fun S =>
        S.card = k + 1 ∧ (∑ s ∈ S, s.val) = d + (k + 1) * (k + 1 - 1) / 2
      have hsum_map : ∀ T : Finset (Fin n),
          ∑ s ∈ T.map Fin.castSuccEmb, s.val = ∑ s ∈ T, s.val := fun T =>
        Finset.sum_map T Fin.castSuccEmb fun s => s.val
      rw [← Finset.card_filter_add_card_filter_not (s := A) (p := fun S => Fin.last n ∉ S)]
      simp only [not_not]
      congr 1
      · -- Subsets not containing `Fin.last n` contribute `qBinomCoeff n (k + 1) d`.
        by_cases hkn : k + 1 ≤ n
        · rw [← ih (k + 1) d hkn]
          refine (Finset.card_bij (fun T _ => T.map Fin.castSuccEmb) (fun T hT => ?_)
            (fun T₁ _ T₂ _ h => ?_) (fun S hS => ?_)).symm
          · rcases (Finset.mem_filter.mp hT).right with ⟨hcard, hsum⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [Finset.card_map, hcard], by rw [hsum_map, hsum]⟩,
              last_notMem_map_castSuccEmb T⟩
          · ext i
            simpa only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
              using Finset.ext_iff.mp h i.castSucc
          · rcases Finset.mem_filter.mp hS with ⟨hSA, hnot⟩
            rcases (Finset.mem_filter.mp hSA).right with ⟨hcard, hsum⟩
            let T : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ S
            have hTmap : T.map Fin.castSuccEmb = S := filter_castSucc_map_eq hnot
            refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hTmap⟩
            · rwa [← hTmap, Finset.card_map] at hcard
            · rwa [← hTmap, hsum_map] at hsum
        · rw [qBinomCoeff_eq_zero_of_lt (by omega), Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro S hSA hnot
          have hcard := (Finset.mem_filter.mp hSA).right.left
          have hlt : S.card < (Finset.univ : Finset (Fin (n + 1))).card :=
            Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h =>
              hnot (h.symm ▸ Finset.mem_univ _))
          rw [Finset.card_fin] at hlt
          omega
      · -- Subsets containing `Fin.last n` contribute `qBinomCoeff n k (d - (n - k))`.
        by_cases hle : n - k ≤ d
        · rw [ite_eq_left hle, ← ih k (d - (n - k)) (by omega)]
          refine (Finset.card_bij (fun T _ => insert (Fin.last n) (T.map Fin.castSuccEmb))
            (fun T hT => ?_) (fun T₁ _ T₂ _ h => ?_) (fun S hS => ?_)).symm
          · rcases (Finset.mem_filter.mp hT).right with ⟨hcard, hsum⟩
            have hnot := last_notMem_map_castSuccEmb T
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
              Finset.mem_insert_self _ _⟩
            · rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard]
            · rw [Finset.sum_insert hnot, hsum_map, Fin.val_last, hsum, tri_succ k]
              omega
          · ext i
            have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
            simpa only [Finset.mem_insert, hne, false_or, Finset.mem_map, Fin.castSuccEmb_apply,
              Fin.castSucc_inj, exists_eq_right] using Finset.ext_iff.mp h i.castSucc
          · rcases Finset.mem_filter.mp hS with ⟨hSA, hlast⟩
            rcases (Finset.mem_filter.mp hSA).right with ⟨hcard, hsum⟩
            let S' := S.erase (Fin.last n)
            let T : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ S'
            have hTmap : T.map Fin.castSuccEmb = S' :=
              filter_castSucc_map_eq (Finset.notMem_erase (Fin.last n) S)
            refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
              by rw [hTmap, Finset.insert_erase hlast]⟩
            · have h1 := Finset.card_erase_of_mem hlast
              rw [← Finset.card_map (f := Fin.castSuccEmb), hTmap]
              exact h1.trans (by omega)
            · have h1 := Finset.sum_erase_add S (fun s : Fin (n + 1) => s.val) hlast
              rw [show S.erase (Fin.last n) = T.map Fin.castSuccEmb from hTmap.symm, hsum_map,
                hsum, Fin.val_last, tri_succ k] at h1
              omega
        · rw [ite_eq_right hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro S hSA hlast
          rcases (Finset.mem_filter.mp hSA).right with ⟨hcard, hsum⟩
          have hcard' : (S.erase (Fin.last n)).card = k := by
            rw [Finset.card_erase_of_mem hlast, hcard]
            omega
          have hge := sum_finset_ge_min hcard'
          have h1 := Finset.sum_erase_add S (fun s : Fin (n + 1) => s.val) hlast
          rw [hsum, Fin.val_last, tri_succ k] at h1
          omega

end Combinatorics

/-! ### Proctor's `sl_2(ℚ)` representation on `k`-element subsets of `Fin n` -/

section ProctorRep

variable {n k : ℕ}

private lemma proctorSwap_card (T : {S : Finset (Fin n) // S.card = k})
    (a b : Fin n) (ha : a ∈ T.val) (hb : b ∉ T.val) :
    (insert b (T.val.erase a)).card = k := by
  have hnot : b ∉ T.val.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  have hpos : 0 < k := T.property ▸ Finset.card_pos.mpr ⟨a, ha⟩
  rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem ha, T.property]
  omega

private def proctorSwap (T : {S : Finset (Fin n) // S.card = k})
    (a b : Fin n) (ha : a ∈ T.val) (hb : b ∉ T.val) :
    {S : Finset (Fin n) // S.card = k} :=
  ⟨insert b (T.val.erase a), proctorSwap_card T a b ha hb⟩

private lemma mem_proctorSwap_iff (T : {S : Finset (Fin n) // S.card = k})
    (a b x : Fin n) (ha : a ∈ T.val) (hb : b ∉ T.val) :
    x ∈ (proctorSwap T a b ha hb).val ↔ x = b ∨ x ≠ a ∧ x ∈ T.val := by
  simp only [proctorSwap, Finset.mem_insert, Finset.mem_erase]

private lemma proctorSwap_sum (T : {S : Finset (Fin n) // S.card = k})
    (a b : Fin n) (ha : a ∈ T.val) (hb : b ∉ T.val) :
    (∑ x ∈ (proctorSwap T a b ha hb).val, x.val) + a.val =
      (∑ x ∈ T.val, x.val) + b.val := by
  have hnot : b ∉ T.val.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  have h0 := Finset.sum_erase_add T.val (fun x : Fin n => x.val) ha
  change (∑ x ∈ insert b (T.val.erase a), x.val) + a.val = _
  rw [Finset.sum_insert hnot]
  omega

private lemma proctorSwap_cancel (T : {S : Finset (Fin n) // S.card = k})
    {a a' b : Fin n} (ha'eq : a' = a) (ha : a ∈ T.val) (hb : b ∉ T.val)
    (hb' : b ∈ (proctorSwap T a b ha hb).val) (ha' : a' ∉ (proctorSwap T a b ha hb).val) :
    proctorSwap (proctorSwap T a b ha hb) b a' hb' ha' = T := by
  subst ha'eq
  apply Subtype.ext
  ext x
  simp only [proctorSwap, Finset.mem_insert, Finset.mem_erase]
  by_cases hxa : x = a'
  · subst hxa
    simp [ha]
  · by_cases hxb : x = b
    · subst hxb
      simp [hb, hxa]
    · simp [hxa, hxb]

private lemma proctorSwap_comm (T : {S : Finset (Fin n) // S.card = k})
    (a₁ b₁ a₂ b₂ : Fin n)
    (ha₁ : a₁ ∈ T.val) (hb₁ : b₁ ∉ T.val) (ha₂ : a₂ ∈ T.val) (hb₂ : b₂ ∉ T.val)
    (ha₁₂ : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂)
    (ha₂' : a₂ ∈ (proctorSwap T a₁ b₁ ha₁ hb₁).val)
    (hb₂' : b₂ ∉ (proctorSwap T a₁ b₁ ha₁ hb₁).val)
    (ha₁' : a₁ ∈ (proctorSwap T a₂ b₂ ha₂ hb₂).val)
    (hb₁' : b₁ ∉ (proctorSwap T a₂ b₂ ha₂ hb₂).val) :
    proctorSwap (proctorSwap T a₁ b₁ ha₁ hb₁) a₂ b₂ ha₂' hb₂' =
      proctorSwap (proctorSwap T a₂ b₂ ha₂ hb₂) a₁ b₁ ha₁' hb₁' := by
  apply Subtype.ext
  ext x
  have hba₁ : b₁ ≠ a₂ := fun h => hb₁ (h ▸ ha₂)
  have hba₂ : b₂ ≠ a₁ := fun h => hb₂ (h ▸ ha₁)
  simp only [proctorSwap, Finset.mem_insert, Finset.mem_erase]
  by_cases h1 : x = b₂
  · subst h1
    simp [hba₂, hb₁₂.symm]
  · by_cases h2 : x = b₁
    · subst h2
      simp [hba₁, hb₁₂]
    · by_cases h3 : x = a₁
      · subst h3
        simp [h1, h2, ha₁₂]
      · by_cases h4 : x = a₂
        · subst h4
          simp [h1, h2, h3]
        · simp [h1, h2, h3, h4]

private def edgeLo {n : ℕ} (r : Fin (n - 1)) : Fin n := ⟨r.val, by omega⟩

private def edgeHi {n : ℕ} (r : Fin (n - 1)) : Fin n := ⟨r.val + 1, by omega⟩

private def edgeWt (n : ℕ) (r : Fin (n - 1)) : ℚ :=
  (((r.val + 1) * (n - (r.val + 1)) : ℕ) : ℚ)

private def proctorEdgeOp (n k : ℕ) (src dst : Fin (n - 1) → Fin n) (wt : Fin (n - 1) → ℚ) :
    Module.End ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) where
  toFun f T :=
    ∑ r : Fin (n - 1),
      if h : src r ∈ T.val ∧ dst r ∉ T.val then
        wt r * f (proctorSwap T (src r) (dst r) h.left h.right)
      else 0
  map_add' f g := by
    ext T
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  map_smul' c f := by
    ext T
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring

private def proctorE (n k : ℕ) : Module.End ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) :=
  proctorEdgeOp n k edgeHi edgeLo (edgeWt n)

private def proctorF (n k : ℕ) : Module.End ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) :=
  proctorEdgeOp n k edgeLo edgeHi (fun _ => 1)

private def proctorH (n k : ℕ) : Module.End ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) where
  toFun f T :=
    (((2 * ((∑ r ∈ T.val, r.val : ℕ) : ℤ) - (k : ℤ) * ((n : ℤ) - 1) : ℤ)) : ℚ) * f T
  map_add' f g := by
    ext T
    simp [mul_add]
  map_smul' c f := by
    ext T
    simp [mul_left_comm]

private lemma proctor_comm_H_edgeOp (n k : ℕ) (src dst : Fin (n - 1) → Fin n)
    (wt : Fin (n - 1) → ℚ) (δ : ℤ)
    (hδ : ∀ r : Fin (n - 1), ((src r).val : ℤ) - ((dst r).val : ℤ) = δ) :
    (proctorH n k).comp (proctorEdgeOp n k src dst wt) -
        (proctorEdgeOp n k src dst wt).comp (proctorH n k) =
      ((2 * δ : ℤ) : ℚ) • proctorEdgeOp n k src dst wt := by
  apply LinearMap.ext
  intro f
  ext T
  change proctorH n k (proctorEdgeOp n k src dst wt f) T -
      proctorEdgeOp n k src dst wt (proctorH n k f) T =
    ((2 * δ : ℤ) : ℚ) * proctorEdgeOp n k src dst wt f T
  dsimp only [proctorH, proctorEdgeOp, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : src r ∈ T.val ∧ dst r ∉ T.val
  · rw [dite_eq_left hr, dite_eq_left hr]
    have hsum := proctorSwap_sum T (src r) (dst r) hr.left hr.right
    have hsr := hδ r
    have hsum_z : ((∑ x ∈ (proctorSwap T (src r) (dst r) hr.left hr.right).val, x.val : ℕ) : ℤ) =
        ((∑ x ∈ T.val, x.val : ℕ) : ℤ) - δ := by omega
    rw [hsum_z]
    push_cast
    ring
  · rw [dite_eq_right hr, dite_eq_right hr]
    ring

private lemma proctor_comm_H_E (n k : ℕ) :
    (proctorH n k).comp (proctorE n k) - (proctorE n k).comp (proctorH n k) =
      (2 : ℚ) • proctorE n k := by
  simpa [proctorE] using proctor_comm_H_edgeOp n k edgeHi edgeLo (edgeWt n) 1 fun r => by
    dsimp [edgeHi, edgeLo]
    omega

private lemma proctor_comm_H_F (n k : ℕ) :
    (proctorH n k).comp (proctorF n k) - (proctorF n k).comp (proctorH n k) =
      (-2 : ℚ) • proctorF n k := by
  simpa [proctorF] using proctor_comm_H_edgeOp n k edgeLo edgeHi (fun _ => 1) (-1) fun r => by
    dsimp [edgeHi, edgeLo]
    omega

/-- Two-step swap summand `a₁ ↦ b₁` followed by `a₂ ↦ b₂` weighted by `c`. -/
private def proctorStepTerm (a₁ b₁ a₂ b₂ : Fin n) (c : ℚ)
    (f : {S : Finset (Fin n) // S.card = k} → ℚ)
    (T : {S : Finset (Fin n) // S.card = k}) : ℚ :=
  if h₁ : a₁ ∈ T.val ∧ b₁ ∉ T.val then
    let T' := proctorSwap T a₁ b₁ h₁.left h₁.right
    if h₂ : a₂ ∈ T'.val ∧ b₂ ∉ T'.val then
      c * f (proctorSwap T' a₂ b₂ h₂.left h₂.right)
    else 0
  else 0

private lemma proctorStepTerm_eq_zero_of_not_second {a₁ b₁ a₂ b₂ : Fin n}
    (hb₁a₂ : b₁ ≠ a₂) (hb₂a₁ : b₂ ≠ a₁) (c : ℚ)
    (f : {S : Finset (Fin n) // S.card = k} → ℚ)
    (T : {S : Finset (Fin n) // S.card = k}) (hnot : ¬ (a₂ ∈ T.val ∧ b₂ ∉ T.val)) :
    proctorStepTerm a₁ b₁ a₂ b₂ c f T = 0 := by
  dsimp only [proctorStepTerm]
  split_ifs with h₁ h₂
  · exfalso
    have ha₂ : a₂ ∈ T.val := ((mem_proctorSwap_iff ..).mp h₂.left).resolve_left hb₁a₂.symm |>.right
    have hb₂ : b₂ ∉ T.val := fun hb =>
      h₂.right ((mem_proctorSwap_iff ..).mpr (Or.inr ⟨hb₂a₁, hb⟩))
    exact hnot ⟨ha₂, hb₂⟩
  · rfl
  · rfl

private lemma proctorStepTerm_comm {a₁ b₁ a₂ b₂ : Fin n}
    (ha₁b₁ : a₁ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂) (hb₁a₂ : b₁ ≠ a₂) (hb₂a₁ : b₂ ≠ a₁) (c : ℚ)
    (f : {S : Finset (Fin n) // S.card = k} → ℚ)
    (T : {S : Finset (Fin n) // S.card = k}) :
    proctorStepTerm a₁ b₁ a₂ b₂ c f T = proctorStepTerm a₂ b₂ a₁ b₁ c f T := by
  by_cases h₁ : a₁ ∈ T.val ∧ b₁ ∉ T.val
  · by_cases h₂ : a₂ ∈ T.val ∧ b₂ ∉ T.val
    · dsimp only [proctorStepTerm]
      rw [dite_eq_left h₁, dite_eq_left h₂]
      by_cases ha : a₁ = a₂
      · subst ha
        have hL : ¬ (a₁ ∈ (proctorSwap T a₁ b₁ h₁.left h₁.right).val ∧
            b₂ ∉ (proctorSwap T a₁ b₁ h₁.left h₁.right).val) :=
          fun h => ((mem_proctorSwap_iff ..).mp h.left).elim ha₁b₁ fun h' => h'.left rfl
        have hR : ¬ (a₁ ∈ (proctorSwap T a₁ b₂ h₂.left h₂.right).val ∧
            b₁ ∉ (proctorSwap T a₁ b₂ h₂.left h₂.right).val) :=
          fun h => ((mem_proctorSwap_iff ..).mp h.left).elim ha₂b₂ fun h' => h'.left rfl
        rw [dite_eq_right hL, dite_eq_right hR]
      · by_cases hb : b₁ = b₂
        · subst hb
          have hL : ¬ (a₂ ∈ (proctorSwap T a₁ b₁ h₁.left h₁.right).val ∧
              b₁ ∉ (proctorSwap T a₁ b₁ h₁.left h₁.right).val) :=
            fun h => h.right (Finset.mem_insert_self _ _)
          have hR : ¬ (a₁ ∈ (proctorSwap T a₂ b₁ h₂.left h₂.right).val ∧
              b₁ ∉ (proctorSwap T a₂ b₁ h₂.left h₂.right).val) :=
            fun h => h.right (Finset.mem_insert_self _ _)
          rw [dite_eq_right hL, dite_eq_right hR]
        · have h₂' : a₂ ∈ (proctorSwap T a₁ b₁ h₁.left h₁.right).val ∧
              b₂ ∉ (proctorSwap T a₁ b₁ h₁.left h₁.right).val :=
            ⟨(mem_proctorSwap_iff ..).mpr (Or.inr ⟨Ne.symm ha, h₂.left⟩),
              (mem_proctorSwap_iff ..).not.mpr (not_or.mpr ⟨Ne.symm hb, fun h => h₂.right h.right⟩)⟩
          have h₁' : a₁ ∈ (proctorSwap T a₂ b₂ h₂.left h₂.right).val ∧
              b₁ ∉ (proctorSwap T a₂ b₂ h₂.left h₂.right).val :=
            ⟨(mem_proctorSwap_iff ..).mpr (Or.inr ⟨ha, h₁.left⟩),
              (mem_proctorSwap_iff ..).not.mpr (not_or.mpr ⟨hb, fun h => h₁.right h.right⟩)⟩
          rw [dite_eq_left h₂', dite_eq_left h₁']
          congr 2
          exact proctorSwap_comm T a₁ b₁ a₂ b₂ h₁.left h₁.right h₂.left h₂.right ha hb
            h₂'.left h₂'.right h₁'.left h₁'.right
    · rw [proctorStepTerm_eq_zero_of_not_second hb₁a₂ hb₂a₁ c f T h₂, proctorStepTerm,
        dite_eq_right h₂]
  · rw [proctorStepTerm, dite_eq_right h₁,
      proctorStepTerm_eq_zero_of_not_second hb₂a₁ hb₁a₂ c f T h₁]

private lemma proctorStepTerm_reverse {a b : Fin n} (hab : a ≠ b) (c : ℚ)
    (f : {S : Finset (Fin n) // S.card = k} → ℚ)
    (T : {S : Finset (Fin n) // S.card = k}) :
    proctorStepTerm a b b a c f T = if a ∈ T.val ∧ b ∉ T.val then c * f T else 0 := by
  dsimp only [proctorStepTerm]
  by_cases h : a ∈ T.val ∧ b ∉ T.val
  · have h' : b ∈ (proctorSwap T a b h.left h.right).val ∧
        a ∉ (proctorSwap T a b h.left h.right).val :=
      ⟨Finset.mem_insert_self _ _,
        (mem_proctorSwap_iff ..).not.mpr (not_or.mpr ⟨hab, fun h0 => h0.left rfl⟩)⟩
    rw [dite_eq_left h, dite_eq_left h', ite_eq_left h,
      proctorSwap_cancel T rfl h.left h.right h'.left h'.right]
  · rw [dite_eq_right h, ite_eq_right h]

/-- Telescoping identity showing the diagonal commutator coefficient equals
`2 ∑ r ∈ T, r - k(n - 1)`. -/
private lemma proctorDiag_diff_eq (T : {S : Finset (Fin n) // S.card = k}) :
    (∑ r : Fin (n - 1), if edgeHi r ∈ T.val ∧ edgeLo r ∉ T.val then edgeWt n r else 0) -
    (∑ r : Fin (n - 1), if edgeLo r ∈ T.val ∧ edgeHi r ∉ T.val then edgeWt n r else 0) =
    (((2 * ((∑ r ∈ T.val, r.val : ℕ) : ℤ) - (k : ℤ) * ((n : ℤ) - 1) : ℤ)) : ℚ) := by
  have hcancel : ∀ r : Fin (n - 1),
      (if edgeHi r ∈ T.val ∧ edgeLo r ∉ T.val then edgeWt n r else 0) -
        (if edgeLo r ∈ T.val ∧ edgeHi r ∉ T.val then edgeWt n r else 0) =
      (if edgeHi r ∈ T.val then edgeWt n r else 0) -
        (if edgeLo r ∈ T.val then edgeWt n r else 0) := fun r => by
    by_cases h1 : edgeHi r ∈ T.val <;> by_cases h2 : edgeLo r ∈ T.val <;> simp [h1, h2]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun r _ => hcancel r, Finset.sum_sub_distrib]
  cases n with
  | zero =>
    have hT0 : T.val = ∅ := Finset.eq_empty_of_isEmpty T.val
    have hk0 : k = 0 := by rw [← T.property, hT0, Finset.card_empty]
    simp [hT0, hk0]
  | succ m =>
    have hTfilt : Finset.univ.filter (fun s : Fin (m + 1) => s ∈ T.val) = T.val := by
      ext s
      simp
    have hedgeHi : ∀ r : Fin m, edgeHi (n := m + 1) r = r.succ := fun _ => Fin.ext rfl
    have hedgeLo : ∀ r : Fin m, edgeLo (n := m + 1) r = r.castSucc := fun _ => Fin.ext rfl
    have hhi : (∑ r : Fin m, if edgeHi (n := m + 1) r ∈ T.val then edgeWt (m + 1) r else 0) =
        ∑ s ∈ T.val, ((s.val * (m + 1 - s.val) : ℕ) : ℚ) := by
      rw [← hTfilt, Finset.sum_filter, Fin.sum_univ_succ]
      simp [hedgeHi, edgeWt]
    have hlo : (∑ r : Fin m, if edgeLo (n := m + 1) r ∈ T.val then edgeWt (m + 1) r else 0) =
        ∑ s ∈ T.val, (((s.val + 1) * (m + 1 - (s.val + 1)) : ℕ) : ℚ) := by
      rw [← hTfilt, Finset.sum_filter, Fin.sum_univ_castSucc]
      simp [hedgeLo, edgeWt]
    change (∑ r : Fin m, if edgeHi (n := m + 1) r ∈ T.val then edgeWt (m + 1) r else 0) -
      (∑ r : Fin m, if edgeLo (n := m + 1) r ∈ T.val then edgeWt (m + 1) r else 0) = _
    rw [hhi, hlo, ← Finset.sum_sub_distrib]
    have hterm : ∀ r ∈ T.val,
        ((r.val * (m + 1 - r.val) : ℕ) : ℚ) - (((r.val + 1) * (m + 1 - (r.val + 1)) : ℕ) : ℚ) =
          2 * (r.val : ℚ) - (m : ℚ) := fun r _ => by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt r.isLt),
        Nat.cast_sub r.isLt, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hterm]
    push_cast
    sum_ring [T.property]

private lemma edgeHi_ne_edgeLo {n : ℕ} (r : Fin (n - 1)) :
    edgeHi (n := n) r ≠ edgeLo r := fun h => by
  have hval := congrArg Fin.val h
  dsimp only [edgeHi, edgeLo] at hval
  omega

private lemma proctor_comm_E_F (n k : ℕ) :
    (proctorE n k).comp (proctorF n k) - (proctorF n k).comp (proctorE n k) =
      proctorH n k := by
  apply LinearMap.ext
  intro f
  ext T
  change proctorE n k (proctorF n k f) T - proctorF n k (proctorE n k f) T = proctorH n k f T
  have hEF : proctorE n k (proctorF n k f) T =
      ∑ r : Fin (n - 1), ∑ q : Fin (n - 1),
        proctorStepTerm (edgeHi r) (edgeLo r) (edgeLo q) (edgeHi q) (edgeWt n r) f T := by
    dsimp only [proctorE, proctorF, proctorEdgeOp, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : edgeHi r ∈ T.val ∧ edgeLo r ∉ T.val
    · rw [dite_eq_left hr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [proctorStepTerm]
      rw [dite_eq_left hr]
      split_ifs <;> simp
    · rw [dite_eq_right hr]
      symm
      refine Finset.sum_eq_zero fun q _ => ?_
      dsimp only [proctorStepTerm]
      exact dite_eq_right hr
  have hFE : proctorF n k (proctorE n k f) T =
      ∑ r : Fin (n - 1), ∑ q : Fin (n - 1),
        proctorStepTerm (edgeLo q) (edgeHi q) (edgeHi r) (edgeLo r) (edgeWt n r) f T := by
    dsimp only [proctorE, proctorF, proctorEdgeOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : edgeLo q ∈ T.val ∧ edgeHi q ∉ T.val
    · rw [dite_eq_left hq, one_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [proctorStepTerm]
      rw [dite_eq_left hq]
    · rw [dite_eq_right hq]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      dsimp only [proctorStepTerm]
      exact dite_eq_right hq
  rw [hEF, hFE, ← Finset.sum_sub_distrib]
  have hdiag : ∀ r : Fin (n - 1),
      (∑ q : Fin (n - 1),
        proctorStepTerm (edgeHi r) (edgeLo r) (edgeLo q) (edgeHi q) (edgeWt n r) f T) -
      (∑ q : Fin (n - 1),
        proctorStepTerm (edgeLo q) (edgeHi q) (edgeHi r) (edgeLo r) (edgeWt n r) f T) =
      ((if edgeHi r ∈ T.val ∧ edgeLo r ∉ T.val then edgeWt n r else 0) -
        (if edgeLo r ∈ T.val ∧ edgeHi r ∉ T.val then edgeWt n r else 0)) * f T := by
    intro r
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
    · rw [proctorStepTerm_reverse (edgeHi_ne_edgeLo r),
        proctorStepTerm_reverse (edgeHi_ne_edgeLo r).symm]
      split_ifs <;> ring
    · intro q _ hqr
      have h3 : edgeLo (n := n) r ≠ edgeLo q := fun h => hqr (Fin.ext (congrArg Fin.val h).symm)
      have h4 : edgeHi (n := n) q ≠ edgeHi r := fun h => by
        have hval := congrArg Fin.val h
        dsimp only [edgeHi] at hval
        exact hqr (Fin.ext (by omega))
      rw [proctorStepTerm_comm (edgeHi_ne_edgeLo r) (edgeHi_ne_edgeLo q).symm h3 h4, sub_self]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  rw [Finset.sum_congr rfl fun r _ => hdiag r, ← Finset.sum_mul, Finset.sum_sub_distrib,
    proctorDiag_diff_eq]
  rfl

private def proctorSl2Rep (n k : ℕ) :
    Sl2Rep ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) where
  E := proctorE n k
  F := proctorF n k
  H := proctorH n k
  comm_H_E := proctor_comm_H_E n k
  comm_H_F := proctor_comm_H_F n k
  comm_E_F := proctor_comm_E_F n k

private lemma proctorSl2Rep_finrank_weightSpace (n k d : ℕ) (hkn : k ≤ n) :
    Module.finrank ℚ
      ((proctorSl2Rep n k).weightSpace (2 * (d : ℤ) - ((k * (n - k) : ℕ) : ℤ))) =
        qBinomCoeff n k d := by
  set w : ℤ := 2 * (d : ℤ) - ((k * (n - k) : ℕ) : ℤ)
  set wt : {S : Finset (Fin n) // S.card = k} → ℤ := fun T =>
    2 * ((∑ r ∈ T.val, r.val : ℕ) : ℤ) - (k : ℤ) * ((n : ℤ) - 1)
  set P := (Finset.univ : Finset {S : Finset (Fin n) // S.card = k}).filter fun T => wt T = w
  rw [finrank_weightSpace_of_diag_H (proctorSl2Rep n k) wt (fun _ _ => rfl) w]
  change P.card = qBinomCoeff n k d
  -- Identify weight `2 d - k(n - k)` with subset sum `d + k(k - 1)/2`.
  have heven : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have h2 : 2 ∣ k * (k - 1) := by
      cases k with
      | zero => simp
      | succ m => simpa [Nat.add_sub_cancel, Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    exact Nat.mul_div_cancel' h2
  have hwt_iff : ∀ T : {S : Finset (Fin n) // S.card = k},
      wt T = w ↔ (∑ s ∈ T.val, s.val) = d + k * (k - 1) / 2 := by
    intro T
    dsimp only [wt, w]
    have hmul_sub : ((k * (n - k) : ℕ) : ℤ) = (k : ℤ) * ((n : ℤ) - (k : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hkn]
    have heven_z : 2 * ((k * (k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
      have h1 : ((2 * (k * (k - 1) / 2) : ℕ) : ℤ) = ((k * (k - 1) : ℕ) : ℤ) := by
        exact_mod_cast heven
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
          at h1 ⊢
        linarith
    rw [hmul_sub]
    constructor
    · intro h
      have h2 : (2 : ℤ) * ((∑ s ∈ T.val, s.val : ℕ) : ℤ) =
          (2 : ℤ) * ((d : ℤ) + ((k * (k - 1) / 2 : ℕ) : ℤ)) := by
        linarith
      have h1 : ((∑ s ∈ T.val, s.val : ℕ) : ℤ) = (d : ℤ) + ((k * (k - 1) / 2 : ℕ) : ℤ) := by
        linarith
      exact_mod_cast h1
    · intro h
      have h1 : ((∑ s ∈ T.val, s.val : ℕ) : ℤ) = (d : ℤ) + ((k * (k - 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast h
      linarith
  let Q := (Finset.univ : Finset (Finset (Fin n))).filter fun S =>
    S.card = k ∧ (∑ s ∈ S, s.val) = d + k * (k - 1) / 2
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun T _ => T.val) (fun T hT => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun S hS => ?_)
    · have hwT := (Finset.mem_filter.mp hT).right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.property, (hwt_iff T).mp hwT⟩
    · rcases (Finset.mem_filter.mp hS).right with ⟨hcard, hsum⟩
      exact ⟨⟨S, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hwt_iff ⟨S, hcard⟩).mpr hsum⟩,
        rfl⟩
  rw [hPQ]
  exact card_subsets_eq_qBinomCoeff n k d hkn

end ProctorRep

/-! ### Sylvester–Stanley–Proctor `q`-binomial unimodality theorem -/

/-- **Sylvester–Stanley–Proctor theorem:** the Gaussian binomial coefficients `qBinomCoeff n k d`
count partitions in a `k × (n - k)` box (equivalently `k`-subsets of `Fin n` with shifted sum
`d + k(k - 1)/2`) and form a symmetric, unimodal sequence peaking at `d = k(n - k) / 2`, proved
via Hard Lefschetz on Proctor's `sl_2(ℚ)`-representation. -/
theorem sylvester_stanley_qBinomCoeff_unimodal (n k d : ℕ) :
    (k ≤ n →
      Nonempty (BoxPartition k (n - k) d ≃
        {S : Finset (Fin n) // S.card = k ∧ (∑ s ∈ S, s.val) = d + k * (k - 1) / 2}) ∧
      ((Finset.univ : Finset (Finset (Fin n))).filter fun S =>
        S.card = k ∧ (∑ s ∈ S, s.val) = d + k * (k - 1) / 2).card = qBinomCoeff n k d) ∧
    (k ≤ n → d ≤ k * (n - k) →
      qBinomCoeff n k d = qBinomCoeff n k (k * (n - k) - d)) ∧
    (2 * (d + 1) ≤ k * (n - k) → qBinomCoeff n k d ≤ qBinomCoeff n k (d + 1)) ∧
    (k * (n - k) ≤ 2 * d → qBinomCoeff n k (d + 1) ≤ qBinomCoeff n k d) ∧
    qBinomCoeff n k d ≤ qBinomCoeff n k (k * (n - k) / 2) := by
  by_cases hkn : k ≤ n
  · -- Apply Hard Lefschetz to `proctorSl2Rep n k` to deduce symmetry, unimodality, and peaking.
    have hlef := sl2Rep_weyl_lefschetz_and_classification (proctorSl2Rep n k)
    let M : ℕ := k * (n - k)
    have hsymm : ∀ a : ℕ, a ≤ M → qBinomCoeff n k a = qBinomCoeff n k (M - a) := by
      intro a ha
      rw [← proctorSl2Rep_finrank_weightSpace n k a hkn,
        ← proctorSl2Rep_finrank_weightSpace n k (M - a) hkn]
      by_cases h2a : 2 * a ≤ M
      · let w : ℕ := M - 2 * a
        have h1 : 2 * (a : ℤ) - (M : ℤ) = -(w : ℤ) := by
          dsimp only [w]
          omega
        have h2 : 2 * ((M - a : ℕ) : ℤ) - (M : ℤ) = (w : ℤ) := by
          dsimp only [w]
          omega
        rw [h1, h2]
        exact (hlef.right.right.left w).right.right.right
      · let w : ℕ := 2 * a - M
        have h1 : 2 * (a : ℤ) - (M : ℤ) = (w : ℤ) := by
          dsimp only [w]
          omega
        have h2 : 2 * ((M - a : ℕ) : ℤ) - (M : ℤ) = -(w : ℤ) := by
          dsimp only [w]
          omega
        rw [h1, h2]
        exact ((hlef.right.right.left w).right.right.right).symm
    have hasc : ∀ a : ℕ, 2 * (a + 1) ≤ M → qBinomCoeff n k a ≤ qBinomCoeff n k (a + 1) := by
      intro a ha
      rw [← proctorSl2Rep_finrank_weightSpace n k a hkn,
        ← proctorSl2Rep_finrank_weightSpace n k (a + 1) hkn]
      let w0 : ℤ := 2 * (a : ℤ) - (M : ℤ)
      have hw0 : w0 ≤ -1 := by
        dsimp only [w0]
        omega
      have hw1 : 2 * ((a + 1 : ℕ) : ℤ) - (M : ℤ) = w0 + 2 := by
        dsimp only [w0]
        omega
      rw [hw1]
      exact (hlef.right.right.right.left w0 hw0).right
    have hdesc : ∀ a : ℕ, M ≤ 2 * a → qBinomCoeff n k (a + 1) ≤ qBinomCoeff n k a := by
      intro a ha
      rw [← proctorSl2Rep_finrank_weightSpace n k a hkn,
        ← proctorSl2Rep_finrank_weightSpace n k (a + 1) hkn]
      let w0 : ℤ := 2 * (a : ℤ) - (M : ℤ)
      have hw0 : -1 ≤ w0 := by
        dsimp only [w0]
        omega
      have hw1 : 2 * ((a + 1 : ℕ) : ℤ) - (M : ℤ) = w0 + 2 := by
        dsimp only [w0]
        omega
      rw [hw1]
      exact (hlef.right.right.right.right.left w0 hw0).right
    have hpeak : qBinomCoeff n k d ≤ qBinomCoeff n k (M / 2) := by
      by_cases hle : d ≤ M / 2
      · have hchain : ∀ m : ℕ, d + m ≤ M / 2 → qBinomCoeff n k d ≤ qBinomCoeff n k (d + m) := by
          intro m
          induction m with
          | zero =>
            intro _
            exact le_rfl
          | succ m ih =>
            intro hm
            exact le_trans (ih (by omega)) (hasc (d + m) (by omega))
        have hstep := hchain (M / 2 - d) (by omega)
        rwa [Nat.add_sub_cancel' hle] at hstep
      · have hchain : ∀ m : ℕ, qBinomCoeff n k (M / 2 + m) ≤ qBinomCoeff n k (M / 2) := by
          intro m
          induction m with
          | zero => exact le_rfl
          | succ m ih =>
            have hge : M ≤ 2 * (M / 2 + m) ∨ M = 2 * (M / 2) + 1 ∧ m = 0 := by omega
            rcases hge with hge | ⟨hodd, hm0⟩
            · exact le_trans (hdesc (M / 2 + m) hge) ih
            · subst hm0
              rw [zero_add]
              have hsym := hsymm (M / 2) (by omega)
              have hsub : M - M / 2 = M / 2 + 1 := by omega
              rw [hsub] at hsym
              exact le_of_eq hsym.symm
        have hstep := hchain (d - M / 2)
        rwa [Nat.add_sub_cancel' (by omega : M / 2 ≤ d)] at hstep
    exact ⟨fun _ => ⟨⟨boxPartitionEquivSubsets n k d hkn⟩,
        card_subsets_eq_qBinomCoeff n k d hkn⟩,
      fun _ hd => hsymm d hd, hasc d, hdesc d, hpeak⟩
  · have hlt : n < k := by omega
    refine ⟨fun h => absurd h hkn, fun h => absurd h hkn, ?_, ?_, ?_⟩
    · intro _
      rw [qBinomCoeff_eq_zero_of_lt hlt, qBinomCoeff_eq_zero_of_lt hlt]
    · intro _
      rw [qBinomCoeff_eq_zero_of_lt hlt, qBinomCoeff_eq_zero_of_lt hlt]
    · rw [qBinomCoeff_eq_zero_of_lt hlt, qBinomCoeff_eq_zero_of_lt hlt]

end Cslib.Algebra.LieAndSl2
