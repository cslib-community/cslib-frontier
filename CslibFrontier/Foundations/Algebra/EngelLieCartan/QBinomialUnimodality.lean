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
import CslibFrontier.Foundations.Algebra.EngelLieCartan.ClebschGordan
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

* Proctor's `sl_2(ℚ)` operators `proctorE`, `proctorF`, `proctorH` act on functions on `k`-element
  subsets of `Fin n` by swapping an element `s ∈ T` down to `s - 1 ∉ T` (with weight `s(n - s)`)
  or up to `t + 1 ∉ T`.
* Verification of `[E, F] = H` factors cleanly through the summand functions `proctorTermEF` /
  `proctorTermFE`, off-diagonal cancellation (`proctorTermEF_eq_proctorTermFE_of_ne`), diagonal
  collapse (`proctorDiag_EF_sum` / `proctorDiag_FE_sum`), and blocked-pair cancellation
  (`proctorDiag_diff_eq`).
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

/-- The number of `k`-element subsets of `Fin n` with element sum `d + k(k - 1)/2` equals
`qBinomCoeff n k d` whenever `k ≤ n`. -/
private lemma card_subsets_eq_qBinomCoeff :
    ∀ (n k d : ℕ), k ≤ n →
      ((Finset.univ : Finset (Finset (Fin n))).filter fun S =>
        S.card = k ∧ (∑ s ∈ S, s.val) = d + k * (k - 1) / 2).card = qBinomCoeff n k d := by
  have hk0_case : ∀ (m d : ℕ),
      ((Finset.univ : Finset (Finset (Fin m))).filter fun S =>
        S.card = 0 ∧ (∑ s ∈ S, s.val) = d + 0 * (0 - 1) / 2).card = qBinomCoeff m 0 d := by
    intro m d
    simp only [qBinomCoeff, Nat.zero_mul, Nat.zero_div, add_zero]
    by_cases hd0 : d = 0
    · subst hd0
      have hfilt : ((Finset.univ : Finset (Finset (Fin m))).filter fun S =>
          S.card = 0 ∧ (∑ s ∈ S, s.val) = 0) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun h => Finset.card_eq_zero.mp h.left, fun h => ?_⟩
        subst h
        simp
      rw [hfilt, Finset.card_singleton]
      simp
    · have hfilt : ((Finset.univ : Finset (Finset (Fin m))).filter fun S =>
          S.card = 0 ∧ (∑ s ∈ S, s.val) = d) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        have hS0 : S = ∅ := Finset.card_eq_zero.mp h.left
        subst hS0
        simp only [Finset.sum_empty] at h
        exact hd0 h.right.symm
      rw [hfilt, Finset.card_empty, ite_eq_right hd0]
  intro n
  induction n with
  | zero =>
    intro k d hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk0_case 0 d
  | succ n ih =>
    intro k d hk
    cases k with
    | zero => exact hk0_case (n + 1) d
    | succ k =>
      have hnk : ¬ (n < k) := by omega
      simp only [qBinomCoeff, ite_eq_right hnk]
      let A := (Finset.univ : Finset (Finset (Fin (n + 1)))).filter fun S =>
        S.card = k + 1 ∧ (∑ s ∈ S, s.val) = d + (k + 1) * (k + 1 - 1) / 2
      let A₀ := A.filter fun S => Fin.last n ∉ S
      let A₁ := A.filter fun S => Fin.last n ∈ S
      have hsplit : A.card = A₀.card + A₁.card := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        congr 1
        ext S
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      rw [hsplit]
      congr 1
      · -- Subsets not containing `Fin.last n` contribute `qBinomCoeff n (k + 1) d`.
        by_cases hkn : k + 1 ≤ n
        · let B₀ := (Finset.univ : Finset (Finset (Fin n))).filter fun T =>
            T.card = k + 1 ∧ (∑ s ∈ T, s.val) = d + (k + 1) * (k + 1 - 1) / 2
          have hmap : A₀ = B₀.image (fun T => T.map Fin.castSuccEmb) := by
            ext S
            simp only [A₀, A, B₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨⟨hcard, hsum⟩, hnot⟩
              let T : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ S
              have hTmap : T.map Fin.castSuccEmb = S := filter_castSucc_map_eq hnot
              refine ⟨T, ⟨?_, ?_⟩, hTmap⟩
              · rw [← hTmap, Finset.card_map] at hcard
                exact hcard
              · rw [← hTmap, Finset.sum_map] at hsum
                exact hsum
            · rintro ⟨T, ⟨hcard, hsum⟩, rfl⟩
              refine ⟨⟨?_, ?_⟩, last_notMem_map_castSuccEmb T⟩
              · rw [Finset.card_map]
                exact hcard
              · rw [Finset.sum_map]
                exact hsum
          have hinj : Function.Injective (fun T : Finset (Fin n) => T.map Fin.castSuccEmb) := by
            intro T₁ T₂ h
            ext i
            have hi := Finset.ext_iff.mp h i.castSucc
            simpa only [Finset.mem_map_equiv, Finset.mem_map, Fin.castSuccEmb_apply,
              Fin.castSucc_inj, exists_eq_right] using hi
          rw [hmap, Finset.card_image_of_injective _ hinj]
          exact ih (k + 1) d hkn
        · have hemp : A₀ = ∅ := by
            ext S
            simp only [A₀, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            rintro ⟨⟨hcard, _⟩, hnot⟩
            have hlt : S.card < (Finset.univ : Finset (Fin (n + 1))).card :=
              Finset.card_lt_card
                (Finset.ssubset_univ_iff.mpr fun h => hnot (h ▸ Finset.mem_univ _))
            rw [Finset.card_fin] at hlt
            omega
          rw [hemp, Finset.card_empty, qBinomCoeff_eq_zero_of_lt (by omega)]
      · -- Subsets containing `Fin.last n` contribute `qBinomCoeff n k (d - (n - k))`.
        have htri : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
          have h1 : (∑ i : Fin (k + 1), i.val) = (k + 1) * (k + 1 - 1) / 2 := by
            rw [Fin.sum_univ_eq_sum_range (fun m => m) (k + 1), Finset.sum_range_id]
          rw [Fin.sum_univ_castSucc] at h1
          simp only [Fin.val_castSucc, Fin.val_last] at h1
          rw [Fin.sum_univ_eq_sum_range (fun m => m) k, Finset.sum_range_id] at h1
          exact h1.symm
        by_cases hle : n - k ≤ d
        · rw [ite_eq_left hle]
          let B₁ := (Finset.univ : Finset (Finset (Fin n))).filter fun T =>
            T.card = k ∧ (∑ s ∈ T, s.val) = (d - (n - k)) + k * (k - 1) / 2
          have hmap : A₁ = B₁.image (fun T => insert (Fin.last n) (T.map Fin.castSuccEmb)) := by
            ext S
            simp only [A₁, A, B₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨⟨hcard, hsum⟩, hlast⟩
              let S' := S.erase (Fin.last n)
              let T : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ S'
              have hTmap : T.map Fin.castSuccEmb = S' :=
                filter_castSucc_map_eq (Finset.notMem_erase (Fin.last n) S)
              have hS_eq : insert (Fin.last n) (T.map Fin.castSuccEmb) = S := by
                rw [hTmap, Finset.insert_erase hlast]
              refine ⟨T, ⟨?_, ?_⟩, hS_eq⟩
              · have h1 := Finset.card_erase_of_mem hlast
                rw [hcard] at h1
                rw [← Finset.card_map (f := Fin.castSuccEmb), hTmap]
                dsimp only [S']
                omega
              · have h1 := Finset.sum_erase_add S (fun s : Fin (n + 1) => s.val) hlast
                rw [hsum, Fin.val_last, htri] at h1
                have h2 : ∑ s ∈ T, s.val = ∑ s ∈ S', s.val := by
                  rw [← hTmap, Finset.sum_map]
                  rfl
                rw [h2]
                dsimp only [S']
                omega
            · rintro ⟨T, ⟨hcard, hsum⟩, rfl⟩
              have hnot_last : Fin.last n ∉ T.map Fin.castSuccEmb :=
                last_notMem_map_castSuccEmb T
              refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
              · rw [Finset.card_insert_of_notMem hnot_last, Finset.card_map, hcard]
              · rw [Finset.sum_insert hnot_last, Finset.sum_map, Fin.val_last]
                change n + ∑ s ∈ T, s.val = _
                rw [hsum, htri]
                omega
          have hinj : Function.Injective
              (fun T : Finset (Fin n) => insert (Fin.last n) (T.map Fin.castSuccEmb)) := by
            intro T₁ T₂ h
            ext i
            have hi := Finset.ext_iff.mp h i.castSucc
            have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
            simpa only [Finset.mem_insert, hne, false_or, Finset.mem_map, Fin.castSuccEmb_apply,
              Fin.castSucc_inj, exists_eq_right] using hi
          rw [hmap, Finset.card_image_of_injective _ hinj]
          exact ih k (d - (n - k)) (by omega)
        · rw [ite_eq_right hle]
          have hemp : A₁ = ∅ := by
            ext S
            simp only [A₁, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            rintro ⟨⟨hcard, hsum⟩, hlast⟩
            let S' := S.erase (Fin.last n)
            have hcard' : S'.card = k := by
              rw [Finset.card_erase_of_mem hlast, hcard]
              omega
            have hge := sum_finset_ge_min hcard'
            have h1 := Finset.sum_erase_add S (fun s : Fin (n + 1) => s.val) hlast
            rw [hsum, Fin.val_last, htri] at h1
            dsimp only [S'] at hge
            omega
          rw [hemp, Finset.card_empty]

end Combinatorics

/-! ### Proctor's `sl_2(ℚ)` representation on `k`-element subsets of `Fin n` -/

section ProctorRep

variable {n k : ℕ}

private def proctorSwap (T : {S : Finset (Fin n) // S.card = k})
    (a b : Fin n) (ha : a ∈ T.val) (hb : b ∉ T.val) :
    {S : Finset (Fin n) // S.card = k} :=
  ⟨insert b (T.val.erase a), by
    have hnot : b ∉ T.val.erase a := fun h => hb (Finset.mem_of_mem_erase h)
    have hpos : 0 < k := by
      rw [← T.property]
      exact Finset.card_pos.mpr ⟨a, ha⟩
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem ha, T.property]
    omega⟩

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

private def proctorE (n k : ℕ) : Module.End ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) where
  toFun f T :=
    ∑ s : Fin n,
      if hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val then
        ((s.val * (n - s.val) : ℕ) : ℚ) *
          f (proctorSwap T s ⟨s.val - 1, by omega⟩ hs.left hs.right.right)
      else 0
  map_add' f g := by
    ext T
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val
    · rw [dite_eq_left hs, dite_eq_left hs, dite_eq_left hs, mul_add]
    · rw [dite_eq_right hs, dite_eq_right hs, dite_eq_right hs, add_zero]
  map_smul' c f := by
    ext T
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val
    · rw [dite_eq_left hs, dite_eq_left hs, mul_left_comm]
    · rw [dite_eq_right hs, dite_eq_right hs, mul_zero]

private def proctorF (n k : ℕ) : Module.End ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) where
  toFun f T :=
    ∑ t : Fin n,
      if ht : t ∈ T.val then
        if hlt : t.val + 1 < n then
          if hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
            f (proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot)
          else 0
        else 0
      else 0
  map_add' f g := by
    ext T
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ T.val
    · rw [dite_eq_left ht, dite_eq_left ht, dite_eq_left ht]
      by_cases hlt : t.val + 1 < n
      · rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
        by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
        · rw [dite_eq_left hnot, dite_eq_left hnot, dite_eq_left hnot]
        · rw [dite_eq_right hnot, dite_eq_right hnot, dite_eq_right hnot, add_zero]
      · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right hlt, add_zero]
    · rw [dite_eq_right ht, dite_eq_right ht, dite_eq_right ht, add_zero]
  map_smul' c f := by
    ext T
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ T.val
    · rw [dite_eq_left ht, dite_eq_left ht]
      by_cases hlt : t.val + 1 < n
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
        · rw [dite_eq_left hnot, dite_eq_left hnot]
        · rw [dite_eq_right hnot, dite_eq_right hnot, mul_zero]
      · rw [dite_eq_right hlt, dite_eq_right hlt, mul_zero]
    · rw [dite_eq_right ht, dite_eq_right ht, mul_zero]

private def proctorH (n k : ℕ) : Module.End ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) where
  toFun f T :=
    (((2 * ((∑ r ∈ T.val, r.val : ℕ) : ℤ) - (k : ℤ) * ((n : ℤ) - 1) : ℤ)) : ℚ) * f T
  map_add' f g := by
    ext T
    simp [mul_add]
  map_smul' c f := by
    ext T
    simp [mul_left_comm]

private lemma proctor_comm_H_E (n k : ℕ) :
    (proctorH n k).comp (proctorE n k) - (proctorE n k).comp (proctorH n k) =
      (2 : ℚ) • proctorE n k := by
  apply LinearMap.ext
  intro f
  ext T
  change proctorH n k (proctorE n k f) T - proctorE n k (proctorH n k f) T =
    (2 : ℚ) * proctorE n k f T
  dsimp only [proctorH, proctorE, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val
  · rw [dite_eq_left hs, dite_eq_left hs]
    have hsum := proctorSwap_sum T s ⟨s.val - 1, by omega⟩ hs.left hs.right.right
    dsimp only at hsum
    have hsum_z : ((∑ r ∈ (proctorSwap T s ⟨s.val - 1, by omega⟩ hs.left hs.right.right).val,
        r.val : ℕ) : ℤ) = ((∑ r ∈ T.val, r.val : ℕ) : ℤ) - 1 := by omega
    rw [hsum_z]
    push_cast
    ring
  · rw [dite_eq_right hs, dite_eq_right hs]
    ring

private lemma proctor_comm_H_F (n k : ℕ) :
    (proctorH n k).comp (proctorF n k) - (proctorF n k).comp (proctorH n k) =
      (-2 : ℚ) • proctorF n k := by
  apply LinearMap.ext
  intro f
  ext T
  change proctorH n k (proctorF n k f) T - proctorF n k (proctorH n k f) T =
    (-2 : ℚ) * proctorF n k f T
  dsimp only [proctorH, proctorF, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t ∈ T.val
  · rw [dite_eq_left ht, dite_eq_left ht]
    by_cases hlt : t.val + 1 < n
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
      · rw [dite_eq_left hnot, dite_eq_left hnot]
        have hsum := proctorSwap_sum T t ⟨t.val + 1, hlt⟩ ht hnot
        dsimp only at hsum
        have hsum_z : ((∑ r ∈ (proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot).val,
            r.val : ℕ) : ℤ) = ((∑ r ∈ T.val, r.val : ℕ) : ℤ) + 1 := by omega
        rw [hsum_z]
        push_cast
        ring
      · rw [dite_eq_right hnot, dite_eq_right hnot]
        ring
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      ring
  · rw [dite_eq_right ht, dite_eq_right ht]
    ring

/-- Single `(s, t)` summand of `proctorE (proctorF f) T`. -/
private def proctorTermEF (f : {S : Finset (Fin n) // S.card = k} → ℚ)
    (T : {S : Finset (Fin n) // S.card = k}) (s t : Fin n) : ℚ :=
  if hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val then
    let T' := proctorSwap T s ⟨s.val - 1, by omega⟩ hs.left hs.right.right
    if ht : t ∈ T'.val then
      if hlt : t.val + 1 < n then
        if hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T'.val then
          ((s.val * (n - s.val) : ℕ) : ℚ) * f (proctorSwap T' t ⟨t.val + 1, hlt⟩ ht hnot)
        else 0
      else 0
    else 0
  else 0

/-- Single `(s, t)` summand of `proctorF (proctorE f) T`. -/
private def proctorTermFE (f : {S : Finset (Fin n) // S.card = k} → ℚ)
    (T : {S : Finset (Fin n) // S.card = k}) (s t : Fin n) : ℚ :=
  if ht : t ∈ T.val then
    if hlt : t.val + 1 < n then
      if hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
        let U' := proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot
        if hs : s ∈ U'.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ U'.val then
          ((s.val * (n - s.val) : ℕ) : ℚ) *
            f (proctorSwap U' s ⟨s.val - 1, by omega⟩ hs.left hs.right.right)
        else 0
      else 0
    else 0
  else 0

private lemma proctorTermEF_eq_proctorTermFE_of_ne
    (f : {S : Finset (Fin n) // S.card = k} → ℚ)
    (T : {S : Finset (Fin n) // S.card = k}) {s t : Fin n} (hne : s.val ≠ t.val + 1) :
    proctorTermEF f T s t = proctorTermFE f T s t := by
  dsimp only [proctorTermEF, proctorTermFE]
  by_cases hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val
  · rw [dite_eq_left hs]
    let s_prev : Fin n := ⟨s.val - 1, by omega⟩
    let T' := proctorSwap T s s_prev hs.left hs.right.right
    have hts_prev : t ≠ s_prev := fun h => by
      have hval := congrArg Fin.val h
      dsimp only [s_prev] at hval
      omega
    by_cases ht_all : t ∈ T.val ∧ ∃ hlt : t.val + 1 < n, (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
    · rcases ht_all with ⟨ht, hlt, hnot⟩
      let t_next : Fin n := ⟨t.val + 1, hlt⟩
      rw [dite_eq_left ht, dite_eq_left hlt, dite_eq_left hnot]
      let U' := proctorSwap T t t_next ht hnot
      by_cases hts_eq : t = s
      · subst hts_eq
        have h1 : t ∉ T'.val := by
          rw [mem_proctorSwap_iff]
          rintro (h | ⟨hne', _⟩)
          · have hval := congrArg Fin.val h
            dsimp only [s_prev] at hval
            omega
          · exact hne' rfl
        have h2 : t ∉ U'.val := by
          rw [mem_proctorSwap_iff]
          rintro (h | ⟨hne', _⟩)
          · have hval := congrArg Fin.val h
            dsimp only [t_next] at hval
            omega
          · exact hne' rfl
        have h2' : ¬ (t ∈ U'.val ∧ 0 < t.val ∧ s_prev ∉ U'.val) := fun h => h2 h.left
        rw [dite_eq_right h1, dite_eq_right h2']
      · have ht_T' : t ∈ T'.val := (mem_proctorSwap_iff ..).mpr (Or.inr ⟨hts_eq, ht⟩)
        have hs_U' : s ∈ U'.val := (mem_proctorSwap_iff ..).mpr (Or.inr ⟨Ne.symm hts_eq, hs.left⟩)
        by_cases hcol : t_next = s_prev
        · have h1 : t_next ∈ T'.val := hcol ▸ Finset.mem_insert_self _ _
          have h2 : s_prev ∈ U'.val := hcol ▸ Finset.mem_insert_self _ _
          have h2' : ¬ (s ∈ U'.val ∧ 0 < s.val ∧ s_prev ∉ U'.val) := fun h => h.right.right h2
          rw [dite_eq_left ht_T', dite_eq_left hlt, dite_eq_right (not_not.mpr h1),
            dite_eq_right h2']
        · have htn_T' : t_next ∉ T'.val :=
            (mem_proctorSwap_iff ..).not.mpr (not_or.mpr ⟨hcol, fun h => hnot h.right⟩)
          have hsp_U' : s_prev ∉ U'.val :=
            (mem_proctorSwap_iff ..).not.mpr
              (not_or.mpr ⟨Ne.symm hcol, fun h => hs.right.right h.right⟩)
          have hs_cond : s ∈ U'.val ∧ 0 < s.val ∧ s_prev ∉ U'.val :=
            ⟨hs_U', hs.right.left, hsp_U'⟩
          rw [dite_eq_left ht_T', dite_eq_left hlt, dite_eq_left htn_T', dite_eq_left hs_cond]
          congr 2
          exact proctorSwap_comm T s s_prev t t_next hs.left hs.right.right ht hnot
            (Ne.symm hts_eq) (Ne.symm hcol) ht_T' htn_T' hs_U' hsp_U'
    · -- `ht_all` is false, so both sides vanish.
      have hRHS0 : proctorTermFE f T s t = 0 := by
        dsimp only [proctorTermFE]
        by_cases ht : t ∈ T.val
        · by_cases hlt : t.val + 1 < n
          · by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
            · exact absurd ⟨ht, hlt, hnot⟩ ht_all
            · simp only [ht, hlt, hnot, ↓reduceDIte]
          · simp only [ht, hlt, ↓reduceDIte]
        · simp only [ht, ↓reduceDIte]
      change _ = proctorTermFE f T s t
      rw [hRHS0]
      by_cases ht_T' : t ∈ T'.val
      · have ht_T : t ∈ T.val := by
          simp only [T', proctorSwap, Finset.mem_insert, Finset.mem_erase] at ht_T'
          exact (ht_T'.resolve_left hts_prev).right
        by_cases hlt : t.val + 1 < n
        · have htn_T : (⟨t.val + 1, hlt⟩ : Fin n) ∈ T.val := by
            by_contra hnot
            exact ht_all ⟨ht_T, hlt, hnot⟩
          have htn_ne_s : (⟨t.val + 1, hlt⟩ : Fin n) ≠ s := fun h => by
            have hval := congrArg Fin.val h
            dsimp only at hval
            omega
          have htn_T' : (⟨t.val + 1, hlt⟩ : Fin n) ∈ T'.val :=
            (mem_proctorSwap_iff ..).mpr (Or.inr ⟨htn_ne_s, htn_T⟩)
          rw [dite_eq_left ht_T', dite_eq_left hlt, dite_eq_right (not_not.mpr htn_T')]
        · rw [dite_eq_left ht_T', dite_eq_right hlt]
      · rw [dite_eq_right ht_T']
  · -- `hs` is false, so both sides vanish.
    rw [dite_eq_right hs]
    symm
    by_cases ht : t ∈ T.val
    · by_cases hlt : t.val + 1 < n
      · by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
        · rw [dite_eq_left ht, dite_eq_left hlt, dite_eq_left hnot]
          let U' := proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot
          have hnot_s : ¬ (s ∈ U'.val ∧ 0 < s.val ∧
              (⟨s.val - 1, by omega⟩ : Fin n) ∉ U'.val) := by
            rintro ⟨hsU, hspos, hspU⟩
            have hs_ne : s ≠ ⟨t.val + 1, hlt⟩ := fun h => by
              have hval := congrArg Fin.val h
              dsimp only at hval
              omega
            have hsT : s ∈ T.val := by
              simp only [U', proctorSwap, Finset.mem_insert, Finset.mem_erase] at hsU
              exact (hsU.resolve_left hs_ne).right
            have hsp_ne_t : (⟨s.val - 1, by omega⟩ : Fin n) ≠ t := fun h => by
              have hval := congrArg Fin.val h
              dsimp only at hval
              omega
            have hspT : (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val := fun hmem =>
              hspU (by
                simp only [U', proctorSwap, Finset.mem_insert, Finset.mem_erase]
                exact Or.inr ⟨hsp_ne_t, hmem⟩)
            exact hs ⟨hsT, hspos, hspT⟩
          rw [dite_eq_right hnot_s]
        · simp only [ht, hlt, hnot, ↓reduceDIte]
      · simp only [ht, hlt, ↓reduceDIte]
    · simp only [ht, ↓reduceDIte]

private lemma proctorDiag_EF_sum (f : {S : Finset (Fin n) // S.card = k} → ℚ)
    (T : {S : Finset (Fin n) // S.card = k}) :
    (∑ s : Fin n, ∑ t : Fin n, if s.val = t.val + 1 then proctorTermEF f T s t else 0) =
      (∑ s : Fin n,
        if s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val then
          ((s.val * (n - s.val) : ℕ) : ℚ) else 0) * f T := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val
  · rw [ite_eq_left hs]
    let t₀ : Fin n := ⟨s.val - 1, by omega⟩
    rw [Finset.sum_eq_single t₀]
    · have hst0 : s.val = t₀.val + 1 := by
        dsimp only [t₀]
        omega
      rw [ite_eq_left hst0]
      dsimp only [proctorTermEF]
      rw [dite_eq_left hs]
      have ht0_mem : t₀ ∈ (proctorSwap T s t₀ hs.left hs.right.right).val :=
        Finset.mem_insert_self _ _
      have hlt0 : t₀.val + 1 < n := by
        dsimp only [t₀]
        omega
      have hidx0 : (⟨t₀.val + 1, hlt0⟩ : Fin n) = s := Fin.ext (Nat.sub_add_cancel hs.right.left)
      have hs_not : (⟨t₀.val + 1, hlt0⟩ : Fin n) ∉
          (proctorSwap T s t₀ hs.left hs.right.right).val := by
        rw [hidx0]
        simp only [proctorSwap, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun h => by
          have hval := congrArg Fin.val h
          dsimp only [t₀] at hval
          omega, fun h _ => h rfl⟩
      rw [dite_eq_left ht0_mem, dite_eq_left hlt0, dite_eq_left hs_not]
      congr 2
      exact proctorSwap_cancel T hidx0 hs.left hs.right.right ht0_mem hs_not
    · intro t _ ht_ne
      have hne : s.val ≠ t.val + 1 := fun h =>
        ht_ne (Fin.ext (show t.val = s.val - 1 by omega))
      exact ite_eq_right hne
    · intro ht0
      exact absurd (Finset.mem_univ t₀) ht0
  · rw [ite_eq_right hs, zero_mul]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hst : s.val = t.val + 1
    · rw [ite_eq_left hst]
      dsimp only [proctorTermEF]
      rw [dite_eq_right hs]
    · exact ite_eq_right hst

private lemma proctorDiag_FE_sum (f : {S : Finset (Fin n) // S.card = k} → ℚ)
    (T : {S : Finset (Fin n) // S.card = k}) :
    (∑ s : Fin n, ∑ t : Fin n, if s.val = t.val + 1 then proctorTermFE f T s t else 0) =
      (∑ t : Fin n,
        if t ∈ T.val ∧ ∃ hlt : t.val + 1 < n, (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
          (((t.val + 1) * (n - (t.val + 1)) : ℕ) : ℚ) else 0) * f T := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht_all : t ∈ T.val ∧ ∃ hlt : t.val + 1 < n, (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
  · rcases ht_all with ⟨ht, hlt, hnot⟩
    rw [ite_eq_left ⟨ht, hlt, hnot⟩]
    let s₀ : Fin n := ⟨t.val + 1, hlt⟩
    rw [Finset.sum_eq_single s₀]
    · have hst0 : s₀.val = t.val + 1 := rfl
      rw [ite_eq_left hst0]
      dsimp only [proctorTermFE]
      rw [dite_eq_left ht, dite_eq_left hlt, dite_eq_left hnot]
      have hs0_mem : s₀ ∈ (proctorSwap T t s₀ ht hnot).val := Finset.mem_insert_self _ _
      have hs0_pos : 0 < s₀.val := Nat.succ_pos _
      have hidx0 : (⟨s₀.val - 1, by omega⟩ : Fin n) = t := Fin.ext (Nat.add_sub_cancel t.val 1)
      have ht_not : (⟨s₀.val - 1, by omega⟩ : Fin n) ∉ (proctorSwap T t s₀ ht hnot).val := by
        rw [hidx0]
        simp only [proctorSwap, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun h => by
          have hval := congrArg Fin.val h
          dsimp only [s₀] at hval
          omega, fun h _ => h rfl⟩
      rw [dite_eq_left ⟨hs0_mem, hs0_pos, ht_not⟩]
      congr 2
      exact proctorSwap_cancel T hidx0 ht hnot hs0_mem ht_not
    · intro s _ hs_ne
      have hne : s.val ≠ t.val + 1 := fun h => hs_ne (Fin.ext h)
      exact ite_eq_right hne
    · intro hs0
      exact absurd (Finset.mem_univ s₀) hs0
  · rw [ite_eq_right ht_all, zero_mul]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hst : s.val = t.val + 1
    · rw [ite_eq_left hst]
      dsimp only [proctorTermFE]
      by_cases ht : t ∈ T.val
      · by_cases hlt : t.val + 1 < n
        · by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
          · exact absurd ⟨ht, hlt, hnot⟩ ht_all
          · simp only [ht, hlt, hnot, ↓reduceDIte]
        · simp only [ht, hlt, ↓reduceDIte]
      · simp only [ht, ↓reduceDIte]
    · exact ite_eq_right hst

/-- Blocked-pair cancellation identity showing the diagonal commutator coefficient equals
`2 ∑ r ∈ T, r - k(n - 1)`. -/
private lemma proctorDiag_diff_eq (T : {S : Finset (Fin n) // S.card = k}) :
    (∑ s : Fin n,
      if s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val then
        ((s.val * (n - s.val) : ℕ) : ℚ) else 0) -
    (∑ t : Fin n,
      if t ∈ T.val ∧ ∃ hlt : t.val + 1 < n, (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
        (((t.val + 1) * (n - (t.val + 1)) : ℕ) : ℚ) else 0) =
    (((2 * ((∑ r ∈ T.val, r.val : ℕ) : ℤ) - (k : ℤ) * ((n : ℤ) - 1) : ℤ)) : ℚ) := by
  let B : ℚ := ∑ r : Fin n,
    if ∃ hlt : r.val + 1 < n, r ∈ T.val ∧ (⟨r.val + 1, hlt⟩ : Fin n) ∈ T.val then
      (((r.val + 1) * (n - (r.val + 1)) : ℕ) : ℚ) else 0
  have hsum1 : (∑ s : Fin n,
      if s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val then
        ((s.val * (n - s.val) : ℕ) : ℚ) else 0) + B =
      ∑ s ∈ T.val, ((s.val * (n - s.val) : ℕ) : ℚ) := by
    have hB_shift : B = ∑ s : Fin n,
        if s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∈ T.val then
          ((s.val * (n - s.val) : ℕ) : ℚ) else 0 := by
      have h1 : B = ∑ r ∈ Finset.univ.filter (fun r : Fin n =>
          ∃ hlt : r.val + 1 < n, r ∈ T.val ∧ (⟨r.val + 1, hlt⟩ : Fin n) ∈ T.val),
            (((r.val + 1) * (n - (r.val + 1)) : ℕ) : ℚ) := by
        rw [Finset.sum_filter]
      have h2 : (∑ s : Fin n,
          if s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∈ T.val then
            ((s.val * (n - s.val) : ℕ) : ℚ) else 0) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin n =>
            s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∈ T.val),
            ((s.val * (n - s.val) : ℕ) : ℚ) := by
        rw [Finset.sum_filter]
      rw [h1, h2]
      refine Finset.sum_bij
        (fun r hr => ⟨r.val + 1, (Finset.mem_filter.mp hr).right.choose⟩)
        (fun r hr => by
          rcases (Finset.mem_filter.mp hr).right with ⟨hlt, hrT, hr1T⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1T, Nat.succ_pos _, ?_⟩
          have hidx : (⟨r.val + 1 - 1, by omega⟩ : Fin n) = r :=
            Fin.ext (Nat.add_sub_cancel r.val 1)
          rwa [hidx])
        (fun r₁ _ r₂ _ h => Fin.ext (by
          have hval := congrArg Fin.val h
          dsimp only at hval
          omega))
        (fun s hs => by
          rcases (Finset.mem_filter.mp hs).right with ⟨hsT, hspos, hspT⟩
          have hslt : s.val - 1 + 1 < n := by
            have hsl := s.isLt
            omega
          have hidx : (⟨s.val - 1 + 1, hslt⟩ : Fin n) = s := Fin.ext (Nat.sub_add_cancel hspos)
          refine ⟨⟨s.val - 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslt, hspT, hidx.symm ▸ hsT⟩,
            Fin.ext (Nat.sub_add_cancel hspos)⟩)
        (fun _ _ => rfl)
    rw [hB_shift, ← Finset.sum_add_distrib]
    have hTfilt : Finset.univ.filter (fun s : Fin n => s ∈ T.val) = T.val := by
      ext s
      simp
    conv_rhs => rw [← hTfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsT : s ∈ T.val
    · rw [ite_eq_left hsT]
      by_cases hs0 : 0 < s.val
      · by_cases hsp : (⟨s.val - 1, by omega⟩ : Fin n) ∈ T.val
        · simp [hsT, hs0, hsp]
        · simp [hsT, hs0, hsp]
      · have hse0 : s.val = 0 := by omega
        simp [hse0]
    · simp [hsT]
  have hsum2 : (∑ t : Fin n,
      if t ∈ T.val ∧ ∃ hlt : t.val + 1 < n, (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
        (((t.val + 1) * (n - (t.val + 1)) : ℕ) : ℚ) else 0) + B =
      ∑ t ∈ T.val, (((t.val + 1) * (n - (t.val + 1)) : ℕ) : ℚ) := by
    dsimp only [B]
    rw [← Finset.sum_add_distrib]
    have hTfilt : Finset.univ.filter (fun t : Fin n => t ∈ T.val) = T.val := by
      ext t
      simp
    conv_rhs => rw [← hTfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases htT : t ∈ T.val
    · rw [ite_eq_left htT]
      by_cases hlt : t.val + 1 < n
      · by_cases htn : (⟨t.val + 1, hlt⟩ : Fin n) ∈ T.val
        · have h1 : ¬ (t ∈ T.val ∧ ∃ h : t.val + 1 < n, (⟨t.val + 1, h⟩ : Fin n) ∉ T.val) :=
            fun ⟨_, _, hn⟩ => hn htn
          have h2 : ∃ h : t.val + 1 < n, t ∈ T.val ∧ (⟨t.val + 1, h⟩ : Fin n) ∈ T.val :=
            ⟨hlt, htT, htn⟩
          rw [ite_eq_right h1, ite_eq_left h2, zero_add]
        · have h1 : t ∈ T.val ∧ ∃ h : t.val + 1 < n, (⟨t.val + 1, h⟩ : Fin n) ∉ T.val :=
            ⟨htT, hlt, htn⟩
          have h2 : ¬ ∃ h : t.val + 1 < n, t ∈ T.val ∧ (⟨t.val + 1, h⟩ : Fin n) ∈ T.val :=
            fun ⟨_, _, hm⟩ => htn hm
          rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      · have htn_eq : t.val + 1 = n := by omega
        have h1 : ¬ (t ∈ T.val ∧ ∃ h : t.val + 1 < n, (⟨t.val + 1, h⟩ : Fin n) ∉ T.val) :=
          fun ⟨_, h, _⟩ => hlt h
        have h2 : ¬ ∃ h : t.val + 1 < n, t ∈ T.val ∧ (⟨t.val + 1, h⟩ : Fin n) ∈ T.val :=
          fun ⟨h, _, _⟩ => hlt h
        rw [ite_eq_right h1, ite_eq_right h2, htn_eq, Nat.sub_self, mul_zero, Nat.cast_zero,
          add_zero]
    · have h1 : ¬ (t ∈ T.val ∧ ∃ h : t.val + 1 < n, (⟨t.val + 1, h⟩ : Fin n) ∉ T.val) :=
        fun ⟨h, _⟩ => htT h
      have h2 : ¬ ∃ h : t.val + 1 < n, t ∈ T.val ∧ (⟨t.val + 1, h⟩ : Fin n) ∈ T.val :=
        fun ⟨_, h, _⟩ => htT h
      rw [ite_eq_right htT, ite_eq_right h1, ite_eq_right h2, add_zero]
  have hsub_eq : (∑ s : Fin n,
      if s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val then
        ((s.val * (n - s.val) : ℕ) : ℚ) else 0) -
      (∑ t : Fin n,
        if t ∈ T.val ∧ ∃ hlt : t.val + 1 < n, (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
          (((t.val + 1) * (n - (t.val + 1)) : ℕ) : ℚ) else 0) =
      (∑ r ∈ T.val, ((r.val * (n - r.val) : ℕ) : ℚ)) -
        (∑ r ∈ T.val, (((r.val + 1) * (n - (r.val + 1)) : ℕ) : ℚ)) := by
    linarith
  have hterm : ∀ r ∈ T.val,
      ((r.val * (n - r.val) : ℕ) : ℚ) - (((r.val + 1) * (n - (r.val + 1)) : ℕ) : ℚ) =
        2 * (r.val : ℚ) - ((n : ℚ) - 1) := fun r _ => by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt r.isLt), Nat.cast_sub r.isLt,
      Nat.cast_add, Nat.cast_one]
    ring
  rw [hsub_eq, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm]
  push_cast
  sum_ring [T.property]

private lemma proctor_comm_E_F (n k : ℕ) :
    (proctorE n k).comp (proctorF n k) - (proctorF n k).comp (proctorE n k) =
      proctorH n k := by
  apply LinearMap.ext
  intro f
  ext T
  change proctorE n k (proctorF n k f) T - proctorF n k (proctorE n k f) T = proctorH n k f T
  -- Expand both double sums in terms of `proctorTermEF` and `proctorTermFE`.
  have hEF_eq :
      proctorE n k (proctorF n k f) T = ∑ s : Fin n, ∑ t : Fin n, proctorTermEF f T s t := by
    dsimp only [proctorE, proctorF, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val
    · rw [dite_eq_left hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [proctorTermEF]
      rw [dite_eq_left hs]
      split_ifs <;> simp
    · rw [dite_eq_right hs]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      dsimp only [proctorTermEF]
      exact dite_eq_right hs
  have hFE_eq :
      proctorF n k (proctorE n k f) T = ∑ s : Fin n, ∑ t : Fin n, proctorTermFE f T s t := by
    dsimp only [proctorE, proctorF, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ T.val
    · rw [dite_eq_left ht]
      by_cases hlt : t.val + 1 < n
      · rw [dite_eq_left hlt]
        by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
        · rw [dite_eq_left hnot]
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [proctorTermFE]
          rw [dite_eq_left ht, dite_eq_left hlt, dite_eq_left hnot]
        · rw [dite_eq_right hnot]
          symm
          refine Finset.sum_eq_zero fun s _ => ?_
          dsimp only [proctorTermFE]
          rw [dite_eq_left ht, dite_eq_left hlt, dite_eq_right hnot]
      · rw [dite_eq_right hlt]
        symm
        refine Finset.sum_eq_zero fun s _ => ?_
        dsimp only [proctorTermFE]
        rw [dite_eq_left ht, dite_eq_right hlt]
    · rw [dite_eq_right ht]
      symm
      refine Finset.sum_eq_zero fun s _ => ?_
      dsimp only [proctorTermFE]
      rw [dite_eq_right ht]
  -- Cancel off-diagonal terms and evaluate the diagonal difference via `proctorDiag_diff_eq`.
  rw [hEF_eq, hFE_eq]
  have hdiff_sum : (∑ s : Fin n, ∑ t : Fin n, proctorTermEF f T s t) -
      (∑ s : Fin n, ∑ t : Fin n, proctorTermFE f T s t) =
      (∑ s : Fin n, ∑ t : Fin n, if s.val = t.val + 1 then proctorTermEF f T s t else 0) -
        (∑ s : Fin n, ∑ t : Fin n, if s.val = t.val + 1 then proctorTermFE f T s t else 0) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : s.val = t.val + 1
    · simp [hst]
    · simp [hst, proctorTermEF_eq_proctorTermFE_of_ne f T hst]
  rw [hdiff_sum, proctorDiag_EF_sum, proctorDiag_FE_sum, ← sub_mul, proctorDiag_diff_eq]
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
