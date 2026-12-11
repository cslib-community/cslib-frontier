/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.CutCount
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Chains meeting a partially specified subset of the Boolean cube

Suppose every point of a subcube can be moved into a set by changing bits in a small
block. For the original counting argument below, reverse the chain if needed so that at
least half of the prescribed bits are true. Count chains at the moment when the last of
these bits turns on. Requiring a unique last bit makes the contributions disjoint.

## Main results

* `Cslib.BitString.card_mul_le_chainHit` gives a lower bound on the number of labelings
  whose threshold chain visits the set.
-/

public section

namespace Cslib.BitString

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate constraints making `j` the last prescribed true bit to turn on at label `a`. -/
private def pivotBox {N : ℕ} (P : Finset ι) (x : ι → Bool) (j : ι) (a : Fin N)
    (i : ι) : Finset (Fin N) :=
  if i ∈ P then
    if x i then (if i = j then {a} else Iio a) else Ioi a
  else univ

private theorem prod_card_pivotBox {N : ℕ} {P T : Finset ι} (hd : Disjoint P T)
    {x : ι → Bool} {j : ι} (hj : j ∈ P.filter fun i => x i = true) (a : Fin N) :
    (∏ i ∈ univ \ T, #(pivotBox P x j a i)) =
      N ^ #((univ \ T) \ P) *
        (a.val ^ (#{i ∈ P | x i = true} - 1) * (N - 1 - a.val) ^ #{i ∈ P | ¬x i = true}) := by
  have hP := subset_sdiff.mpr ⟨subset_univ P, hd⟩
  rw [← prod_sdiff hP, ← prod_filter_mul_prod_filter_not P (fun i => x i = true),
    ← prod_erase_mul _ _ hj]
  have hj' := mem_filter.mp hj
  simp only [pivotBox, hj'.1, hj'.2, ↓reduceIte, card_singleton, mul_one]
  rw [← card_erase_of_mem hj]
  refine congrArg₂ (· * ·) (prod_eq_pow_card ?_)
    (congrArg₂ (· * ·) (prod_eq_pow_card ?_) (prod_eq_pow_card ?_))
  · intro i hi
    simp [(mem_sdiff.mp hi).2]
  · intro i hi
    obtain ⟨hne, hi⟩ := mem_erase.mp hi
    obtain ⟨hi, hxi⟩ := mem_filter.mp hi
    simp [hi, hxi, hne, Fin.card_Iio]
  · intro i hi
    obtain ⟨hi, hxi⟩ := mem_filter.mp hi
    simp [hi, hxi, Fin.card_Ioi]

omit [Fintype ι] in
private theorem pivotBox_unique {N : ℕ} {P : Finset ι} {x : ι → Bool} {j k : ι} {a b : Fin N}
    (hj : j ∈ P.filter fun i => x i = true) (hk : k ∈ P.filter fun i => x i = true)
    {z : ι → Fin N} (hz : ∀ i, z i ∈ pivotBox P x j a i)
    (hz' : ∀ i, z i ∈ pivotBox P x k b i) : j = k ∧ a = b := by
  obtain ⟨hj, hxj⟩ := mem_filter.mp hj
  obtain ⟨hk, hxk⟩ := mem_filter.mp hk
  have hja : z j = a := by simpa [pivotBox, hj, hxj] using hz j
  have hkb : z k = b := by simpa [pivotBox, hk, hxk] using hz' k
  by_cases he : j = k
  · exact ⟨he, by rw [← hja, ← hkb, he]⟩
  have hab : a < b := by simpa [pivotBox, hj, hxj, he, hja] using hz' j
  have hba : b < a := by simpa [pivotBox, hk, hxk, Ne.symm he, hkb] using hz k
  exact (lt_asymm hab hba).elim

private theorem chain_box_bound {r p b t i : ℕ} (hr : 0 < r) (hp : 0 < p) (hb : b ≤ p)
    (hs : p + b ≤ 4 * r ^ 2) (ht : t ≤ r) (hi : i < r) :
    (16 * r ^ 2) ^ (p + b + t) ≤ 128 * r ^ 2 * 2 ^ (p + b + t) *
      ((8 * r ^ 2 + i) ^ (p - 1) * (8 * r ^ 2 - i - 1) ^ b * (8 * r ^ 2 - r) ^ t) := by
  -- Bernoulli's inequality with a loss of at most d per factor, clearing denominators.
  have bound {x y d k : ℕ} (hx : 0 < x) (hd : x ≤ y + d) (hk : 2 * k * d ≤ x) :
      x ^ k ≤ 2 * y ^ k := by
    rcases le_total x y with hxy | hyx
    · exact (Nat.pow_le_pow_left hxy k).trans (Nat.le_mul_of_pos_left _ (by decide))
    have loss (m : ℕ) : x ^ m * x ≤ y ^ m * x + m * d * x ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ]
        have h₁ := Nat.mul_le_mul_right y ih
        have h₂ := Nat.mul_le_mul_left (x ^ m * x) hd
        have h₃ := Nat.mul_le_mul_left (m * d * x ^ m) hyx
        grind
    apply Nat.le_of_mul_le_mul_right _ hx
    have h₁ := loss k
    have h₂ := Nat.mul_le_mul_right (x ^ k) hk
    grind
  let q := 8 * r ^ 2
  have hsq : r ^ 2 ≤ q := Nat.le_mul_of_pos_left _ (by decide : 0 < 8)
  have hrq : r ≤ q := (Nat.le_pow (by decide : 0 < 2)).trans hsq
  have hq : 0 < q := hr.trans_le hrq
  -- Pair each short side with a long one so their linear deviations cancel.
  have hpair : (q * q) ^ b ≤ 2 * ((q + i) * (q - i - 1)) ^ b := by
    apply bound (d := 2 * q) (Nat.mul_pos hq hq)
    · have he := congrArg (fun z => (q + i) * z)
        (show q - i - 1 + (i + 1) = q by omega)
      have hsmall : i * (i + 1) ≤ q :=
        (Nat.mul_le_mul hi.le hi).trans ((sq r).symm.le.trans hsq)
      grind
    · have hbq : 4 * b ≤ 8 * r ^ 2 := by omega
      rw [show 2 * b * (2 * q) = 4 * b * q by ring]
      exact Nat.mul_le_mul_right _ hbq
  have htail : q ^ t ≤ 2 * (q - r) ^ t := by
    apply bound (d := r) hq (Nat.sub_add_cancel hrq).ge
    rw [mul_assoc]
    exact Nat.mul_le_mul (by decide : 2 ≤ 8) ((Nat.mul_le_mul_right _ ht).trans (sq r).symm.le)
  rw [show 16 * r ^ 2 = 2 * q by omega, mul_pow]
  calc
    _ = 2 ^ (p + b + t) * (q ^ (p - b) * (q * q) ^ b * q ^ t) := by
      rw [pow_add q, pow_add q, mul_pow q q, ← mul_assoc (q ^ (p - b)), pow_sub_mul_pow _ hb]
    _ ≤ 2 ^ (p + b + t) * ((q + i) ^ (p - b) * (2 * ((q + i) * (q - i - 1)) ^ b) *
        (2 * (q - r) ^ t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.le_add_right q i) _) hpair) htail)
    _ = 4 * (q + i) * 2 ^ (p + b + t) *
        ((q + i) ^ (p - 1) * (q - i - 1) ^ b * (q - r) ^ t) := by
      rw [mul_pow]
      have e : (q + i) ^ (p - b) * (q + i) ^ b = (q + i) ^ (p - 1) * (q + i) := by
        rw [pow_sub_mul_pow _ hb, Nat.pow_pred_mul hp]
      grind
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- Count the hits where `j` is uniquely last at a given central label. -/
private theorem card_le_pivotHits {r : ℕ} (hr : 0 < r) {P T : Finset ι}
    (hp' : #P ≤ 4 * r ^ 2) (ht : #T ≤ r) (hd : Disjoint P T)
    (x : ι → Bool) (W : (ι → Bool) → Prop) [DecidablePred W]
    (hw : ∀ u : ι → Bool, (∀ i ∈ P, u i = x i) →
      ∃ y, (∀ i, i ∉ T → y i = u i) ∧ W y)
    (hx : #{i ∈ P | ¬x i = true} ≤ #{i ∈ P | x i = true})
    {j : ι} (hj : j ∈ P.filter fun i => x i = true) {a : Fin (16 * r ^ 2)}
    (ha : 8 * r ^ 2 ≤ a.val) (ha' : a.val < 8 * r ^ 2 + r) :
    Fintype.card (ι → Fin (16 * r ^ 2)) ≤ 128 * r ^ 2 * 2 ^ (#P + #T) *
      #{z : ι → Fin (16 * r ^ 2) |
        (∀ i, z i ∈ pivotBox P x j a i) ∧ W (chainCut z (a.val + 1))} := by
  have hr2 : r ≤ r ^ 2 := Nat.le_pow (by decide)
  have hcut := le_card_filter_chainCut (a.val + 1) (8 * r ^ 2 - r)
    (by omega) (by omega) T (pivotBox P x j a)
    (fun i hi => by simp [pivotBox, disjoint_right.mp hd hi]) W (by
      intro z hz
      apply hw
      intro i hi
      have h := hz i
      cases hxi : x i
      · simp [chainCut, pivotBox, hi, hxi] at h ⊢
        omega
      · simp only [pivotBox, hi, hxi, ↓reduceIte] at h
        split at h <;> simp [chainCut] at h ⊢ <;> omega)
  rw [prod_card_pivotBox hd hj] at hcut
  have hcard := card_filter_add_card_filter_not (s := P) (fun i => x i = true)
  have hbox := chain_box_bound hr (card_pos.mpr ⟨j, hj⟩) hx (hcard.trans_le hp') ht
    (show a.val - 8 * r ^ 2 < r by omega)
  rw [hcard, Nat.add_sub_of_le ha, show 8 * r ^ 2 - (a.val - 8 * r ^ 2) - 1 =
    16 * r ^ 2 - 1 - a.val by omega] at hbox
  have hfree : #((univ \ T) \ P) + (#P + #T) = Fintype.card ι := by
    rw [← add_assoc, card_sdiff_add_card_eq_card (subset_sdiff.mpr ⟨subset_univ P, hd⟩),
      card_sdiff_add_card_eq_card (subset_univ T), card_univ]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hcut)
  rw [Fintype.card_fun, Fintype.card_fin, ← hfree, pow_add, mul_assoc ((16 * r ^ 2) ^ _),
    mul_left_comm (128 * _ * _)]
  exact Nat.mul_le_mul_left _ hbox

/-- Reversing all labels and the threshold complements every cut. -/
private theorem card_chainHit_compl (N : ℕ) (W : (ι → Bool) → Prop) [DecidablePred W] :
    #{z : ι → Fin N | ∃ a : Fin (N + 1), W (fun i => !chainCut z a.val i)} =
      #{z : ι → Fin N | ∃ a : Fin (N + 1), W (chainCut z a.val)} := by
  refine card_equiv (Equiv.arrowCongr (Equiv.refl ι) Fin.revPerm) fun z => ?_
  simp only [mem_filter, mem_univ, true_and]
  refine Fin.revPerm.exists_congr fun a => iff_of_eq (congrArg W ?_)
  funext i
  apply Bool.eq_iff_iff.mpr
  change (!chainCut z a.val i) = true ↔ chainCut (fun j => (z j).rev) a.rev.val i = true
  simp [chainCut, Fin.val_rev]
  omega

/-- Suppose any point agreeing with `x` on `P` can be moved into `W` by changing only bits
in the disjoint set `T`, with `r ^ 2 ≤ #P ≤ 4 * r ^ 2` and `#T ≤ r`. For `r > 0`, the count
says a uniform labeling in `Fin (16 * r ^ 2)` gives a chain hitting `W` with probability
at least `r / (256 * 2 ^ (#P + #T))`. -/
theorem card_mul_le_chainHit {r : ℕ} (P T : Finset ι)
    (hp : r ^ 2 ≤ #P) (hp' : #P ≤ 4 * r ^ 2) (ht : #T ≤ r) (hd : Disjoint P T)
    (x : ι → Bool) (W : (ι → Bool) → Prop) [DecidablePred W]
    (hw : ∀ u : ι → Bool, (∀ i ∈ P, u i = x i) →
      ∃ y, (∀ i, i ∉ T → y i = u i) ∧ W y) :
    r * Fintype.card (ι → Fin (16 * r ^ 2)) ≤ 256 * 2 ^ (#P + #T) *
      #{z : ι → Fin (16 * r ^ 2) | ∃ a : Fin (16 * r ^ 2 + 1), W (chainCut z a.val)} := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp
  wlog hx : #{i ∈ P | ¬x i = true} ≤ #{i ∈ P | x i = true} generalizing x W
  · refine (this (fun i => !x i) (fun y => W (fun i => !y i)) ?_ ?_).trans_eq
      (congrArg (_ * ·) (card_chainHit_compl _ W))
    · intro u hu
      obtain ⟨y, hy, hyW⟩ := hw (fun i => !u i) (by
        intro i hi
        simp [hu i hi])
      refine ⟨fun i => !y i, ?_, by simpa using hyW⟩
      intro i hi
      simp [hy i hi]
    · simpa using (le_of_not_ge hx)
  -- Disjoint hits indexed by the last true bit and its label in the central interval.
  have hr2 : r ≤ r ^ 2 := Nat.le_pow (by decide)
  let N := 16 * r ^ 2
  let L : Fin N := ⟨8 * r ^ 2, by omega⟩
  let U : Fin N := ⟨8 * r ^ 2 + r, by omega⟩
  let S := {i ∈ P | x i = true} ×ˢ Ico L U
  let E (p : ι × Fin N) : Finset (ι → Fin N) := {z : ι → Fin N |
    (∀ i, z i ∈ pivotBox P x p.1 p.2 i) ∧ W (chainCut z (p.2.val + 1))}
  have hdis : (S : Set (ι × Fin N)).PairwiseDisjoint E := by
    rintro ⟨j, a⟩ hj ⟨k, b⟩ hk hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨he, ha⟩ := pivotBox_unique (mem_product.mp hj).1 (mem_product.mp hk).1
      (mem_filter.mp hz).2.1 (mem_filter.mp hz').2.1
    exact hne (Prod.ext he ha)
  have hS : r ^ 2 * r ≤ 2 * #S := by
    have hcard := card_filter_add_card_filter_not (s := P) (fun i => x i = true)
    unfold S
    rw [card_product, Fin.card_Ico, show U.val - L.val = r by simp [U, L], ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsum : #S * Fintype.card (ι → Fin N) ≤
      128 * r ^ 2 * 2 ^ (#P + #T) * #(S.biUnion E) := by
    rw [card_biUnion hdis, mul_sum]
    refine card_nsmul_le_sum _ _ _ fun ⟨j, a⟩ ha => ?_
    obtain ⟨hj, ha⟩ := mem_product.mp ha
    obtain ⟨hl, hu⟩ := mem_Ico.mp ha
    exact card_le_pivotHits hr hp' ht hd x W hw hx hj (a := a) hl hu
  have hsub : S.biUnion E ⊆ {z ∈ (univ : Finset (ι → Fin N)) |
      ∃ a : Fin (N + 1), W (chainCut z a.val)} := by
    intro z hz
    obtain ⟨⟨j, a⟩, -, hz⟩ := mem_biUnion.mp hz
    exact mem_filter.mpr ⟨mem_univ _, ⟨a.val + 1, by omega⟩, (mem_filter.mp hz).2.2⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r ^ 2 by omega)
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ hS).trans ?_
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left 2 (hsum.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))).trans ?_
  unfold N
  exact le_of_eq (by ring)

end Cslib.BitString
