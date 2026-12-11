/-
Copyright (c) 2026 Karn Seth, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NIH.Protocol
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.Product
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty NIH leaf laws, Hellinger Cut-and-Paste, and Jayram's inequality

This module establishes the multiparty number-in-hand (NIH) Hellinger-distance machinery over
`CslibFrontier.Computability.Communication.NIH.Protocol`:

1. **Leaf-transcript product factorization (`leafDist`, `mixDist`):** Under any product input
   distribution `ν`, the leaf-transcript law `leafDist p ν` of a deterministic NIH protocol `p`
   factors across players (`∏ i, ν i (p.leafSide l i)`), yielding exact multiparty Hellinger
   Cut-and-Paste for disjoint player subsets `A, B` (`bhattacharyya_leafDist_cutAndPaste`,
   `hellingerSq_leafDist_cutAndPaste`,
   [BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.3], [Jayram2009]).
2. **Jayram's *Hellinger Strikes Back* inequality (`hellingerSq_leafDist_le_four_mul_sum`,
   `hellingerSq_leafDist_le_two_mul_sum`):** Iterating the `L²` variance inequality over the
   `2 ^ m - 1` XOR-induced perfect matchings of `BitString m` and padding arbitrary `t` with empty
   subsets yields the optimal linear star-vs-diagonal squared Hellinger inequality
   `h²(leafDist p μ₀, leafDist p μ₁) ≤ 4 * ∑ j, h²(leafDist p μ₀, leafDist p (update μ₀ j _))`
   for every `t : ℕ` [Jayram2009], together with the sharp `t = 2` constant `2`
   [BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.4].

## Main definitions

* `Cslib.Communication.NIH.leafDist`: leaf-transcript distribution of an NIH protocol under
  independent player input distributions.
* `Cslib.Communication.NIH.mixDist`: subset-indexed product distribution interpolating `μ₀` and
  `μ₁`.

## Main results

* `Cslib.Communication.NIH.bhattacharyya_leafDist_cutAndPaste`,
  `Cslib.Communication.NIH.hellingerSq_leafDist_cutAndPaste`: multiparty Hellinger Cut-and-Paste
  for disjoint player subsets.
* `Cslib.Communication.NIH.hellingerSq_leafDist_le_four_mul_sum`,
  `Cslib.Communication.NIH.hellingerSq_leafDist_le_two_mul_sum`: Jayram's multiparty
  star-vs-diagonal squared Hellinger inequality [Jayram2009] and its sharp `t = 2` specialization
  [BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.4].

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, *An information statistics approach
  to data stream and communication complexity*, Section 6, Lemmas 6.3–6.4]
  [BarYossefJayramKumarSivakumar2004].
* [T. S. Jayram, *Hellinger strikes back: a note on the multi-party information complexity of
  AND*][Jayram2009].
-/

public section

namespace Cslib.Communication.NIH

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

universe w

variable {Z : Type w}

/-- Leaf distribution of an NIH protocol `p` when players hold independent inputs drawn from
`ν : ∀ j, PMF (X j)`. -/
noncomputable def leafDist {t : ℕ} {X : Fin t → Type*} [∀ j, Finite (X j)]
    (p : ViewProtocol X Z) (ν : ∀ j, PMF (X j)) : PMF (Fin p.leafCount) :=
  (PMF.pi ν).map (p.leaf view)

theorem leafDist_eq {t : ℕ} {X : Fin t → Type*} [∀ j, Finite (X j)]
    (p : ViewProtocol X Z) (ν : ∀ j, PMF (X j)) :
    leafDist p ν = (PMF.pi ν).map (p.leaf view) := by
  rw [leafDist]

private lemma leafDist_apply_eq_prod {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (ν : ∀ i, PMF (X i)) (l : Fin p.leafCount) :
    (leafDist p ν l).toReal = ∏ i, ((ν i).toOuterMeasure (p.leafSide l i)).toReal := by
  classical
  let := fun i => Fintype.ofFinite (X i)
  have henn : leafDist p ν l = ∏ i, (ν i).toOuterMeasure (p.leafSide l i) := by
    rw [leafDist_eq, PMF.map_apply, tsum_fintype]
    have hpt (x : ∀ i, X i) :
        (@ite ℝ≥0∞ (l = p.leaf view x) (Classical.propDecidable _) ((PMF.pi ν) x) 0) =
          ∏ i, (p.leafSide l i).indicator (ν i) (x i) := by
      by_cases hl : l = p.leaf view x
      · have hall : ∀ i, x i ∈ p.leafSide l i := by
          simpa only [view_apply] using p.leaf_eq_iff.mp hl.symm
        rw [ite_eq_left hl, pi_apply]
        exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hall i) _).symm
      · have hnot : ¬ ∀ i, x i ∈ p.leafSide l i := fun h =>
          hl (p.leaf_eq_iff.mpr (by simpa only [view_apply] using h)).symm
        push Not at hnot
        obtain ⟨i₀, hi₀⟩ := hnot
        rw [ite_eq_right hl]
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
    refine (Finset.sum_congr rfl fun x _ => hpt x).trans ?_
    rw [← Fintype.prod_sum (fun i a => (p.leafSide l i).indicator (ν i) a)]
    exact Finset.prod_congr rfl fun i _ => (PMF.toOuterMeasure_apply_fintype _ _).symm
  rw [henn, ENNReal.toReal_prod]

/-- Subset-indexed product distribution assigning `μ₁ i` to players `i ∈ S` and `μ₀ i` to players
`i ∉ S`. -/
def mixDist {t : ℕ} {X : Fin t → Type*} (μ₀ μ₁ : ∀ i, PMF (X i)) (S : Finset (Fin t)) :
    ∀ i, PMF (X i) :=
  fun i => if i ∈ S then μ₁ i else μ₀ i

@[simp] theorem mixDist_empty {t : ℕ} {X : Fin t → Type*} (μ₀ μ₁ : ∀ i, PMF (X i)) :
    mixDist μ₀ μ₁ ∅ = μ₀ := by
  funext i
  simp [mixDist]

@[simp] theorem mixDist_univ {t : ℕ} {X : Fin t → Type*} (μ₀ μ₁ : ∀ i, PMF (X i)) :
    mixDist μ₀ μ₁ Finset.univ = μ₁ := by
  funext i
  simp [mixDist]

/-- Mixing `μ₀` and `μ₁` on a singleton `{j}` updates only coordinate `j`. -/
theorem mixDist_singleton {t : ℕ} {X : Fin t → Type*} (μ₀ μ₁ : ∀ i, PMF (X i)) (j : Fin t) :
    mixDist μ₀ μ₁ {j} = Function.update μ₀ j (μ₁ j) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [mixDist]
  · simp [mixDist, hi]

/-- **Multiparty Hellinger Cut-and-Paste (Bhattacharyya form):** for disjoint subsets `A, B` of
players, the Bhattacharyya coefficient between `mixDist μ₀ μ₁ A` and `mixDist μ₀ μ₁ B` equals that
between `μ₀` and `mixDist μ₀ μ₁ (A ∪ B)`
[BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.3], [Jayram2009]. -/
theorem bhattacharyya_leafDist_cutAndPaste {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) {A B : Finset (Fin t)} (hdisj : Disjoint A B) :
    bhattacharyya (leafDist p (mixDist μ₀ μ₁ A)) (leafDist p (mixDist μ₀ μ₁ B)) =
      bhattacharyya (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A ∪ B))) := by
  rw [bhattacharyya_eq_sum, bhattacharyya_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [leafDist_apply_eq_prod, leafDist_apply_eq_prod, leafDist_apply_eq_prod,
    leafDist_apply_eq_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hiA : i ∈ A
  · have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
    simp only [mixDist, hiA, hiB, Finset.mem_union, true_or, ↓reduceIte, mul_comm]
  · by_cases hiB : i ∈ B
    · simp only [mixDist, hiA, hiB, Finset.mem_union, or_true, ↓reduceIte]
    · simp only [mixDist, hiA, hiB, Finset.mem_union, or_self, ↓reduceIte]

/-- **Multiparty Hellinger Cut-and-Paste:** for disjoint subsets `A, B` of players,
`h²(leafDist p (mixDist μ₀ μ₁ A), leafDist p (mixDist μ₀ μ₁ B)) =
 h²(leafDist p μ₀, leafDist p (mixDist μ₀ μ₁ (A ∪ B)))`
[BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.3], [Jayram2009]. -/
theorem hellingerSq_leafDist_cutAndPaste {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) {A B : Finset (Fin t)} (hdisj : Disjoint A B) :
    hellingerSq (leafDist p (mixDist μ₀ μ₁ A)) (leafDist p (mixDist μ₀ μ₁ B)) =
      hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A ∪ B))) := by
  simp only [hellingerSq_eq_one_sub_bhattacharyya, bhattacharyya_leafDist_cutAndPaste p μ₀ μ₁ hdisj]

/-- Elementary variance inequality for squared Hellinger distance in `L²`: for any `κ`-indexed
family of distributions `P` and base distribution `P₀`,
`∑ x, ∑ y, h²(P x, P y) ≤ 2 * |κ| * ∑ x, h²(P₀, P x)`. -/
private lemma sum_sum_hellingerSq_le {κ α : Type*} [Fintype κ] [Finite α]
    (P₀ : PMF α) (P : κ → PMF α) :
    ∑ x : κ, ∑ y : κ, hellingerSq (P x) (P y) ≤
      2 * (Fintype.card κ : ℝ) * ∑ x : κ, hellingerSq P₀ (P x) := by
  let := Fintype.ofFinite α
  simp_rw [hellingerSq_eq_sum]
  rw [Finset.mul_sum]
  have hlhs : ∑ x : κ, ∑ y : κ,
        (∑ a : α, (Real.sqrt (P x a).toReal - Real.sqrt (P y a).toReal) ^ 2) / 2 =
      ∑ a : α, (∑ x : κ, ∑ y : κ,
        (Real.sqrt (P x a).toReal - Real.sqrt (P y a).toReal) ^ 2) / 2 := by
    sum_ring
  have hrhs : ∑ x : κ, 2 * (Fintype.card κ : ℝ) *
        ((∑ a : α, (Real.sqrt (P₀ a).toReal - Real.sqrt (P x a).toReal) ^ 2) / 2) =
      ∑ a : α, (Fintype.card κ : ℝ) *
        ∑ x : κ, (Real.sqrt (P₀ a).toReal - Real.sqrt (P x a).toReal) ^ 2 := by
    sum_ring
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun a _ => ?_
  let w : κ → ℝ := fun x => Real.sqrt (P x a).toReal - Real.sqrt (P₀ a).toReal
  have hvar : ∑ x : κ, ∑ y : κ, (w x - w y) ^ 2 =
      2 * (Fintype.card κ : ℝ) * ∑ x : κ, w x ^ 2 - 2 * (∑ x : κ, w x) ^ 2 := by
    sum_ring [sub_sq, Finset.card_univ]
  have hsub (x y : κ) : Real.sqrt (P x a).toReal - Real.sqrt (P y a).toReal = w x - w y := by
    simp only [w]
    ring
  have hsq (x : κ) : (Real.sqrt (P₀ a).toReal - Real.sqrt (P x a).toReal) ^ 2 = w x ^ 2 := by
    simp only [w]
    ring
  simp_rw [hsub, hsq, hvar]
  nlinarith [sq_nonneg (∑ x : κ, w x)]

/-- One halving step of Jayram's matching argument on `BitString (m + 1)`: averaging over the
`2 ^ (m + 1) - 1` XOR-induced perfect matchings produces a pairwise-disjoint family `B` indexed by
`BitString m` with the same total union and `(2 ^ (m + 1) - 1) * ∑ B ≤ 2 ^ (m + 1) * ∑ A`
[Jayram2009]. -/
private lemma exists_halved_family {t m : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i))
    (A : BitString (m + 1) → Finset (Fin t))
    (hdisj : Pairwise fun x y => Disjoint (A x) (A y)) :
    ∃ B : BitString m → Finset (Fin t),
      (Pairwise fun x y => Disjoint (B x) (B y)) ∧
      Finset.univ.biUnion B = Finset.univ.biUnion A ∧
      ((2 ^ (m + 1) : ℝ) - 1) *
          ∑ x : BitString m, hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (B x))) ≤
        (2 ^ (m + 1) : ℝ) *
          ∑ x : BitString (m + 1),
            hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A x))) := by
  let D : Finset (BitString (m + 1)) := Finset.univ.erase 0
  have hDcard : (D.card : ℝ) = (2 ^ (m + 1) : ℝ) - 1 := by
    have h1 : 1 ≤ Fintype.card (BitString (m + 1)) := by
      rw [BitString.card]
      exact Nat.one_le_pow _ _ (by norm_num)
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Nat.cast_sub h1,
      BitString.card]
    simp
  have hDne : D.Nonempty := ⟨fun _ => true, Finset.mem_erase.mpr
    ⟨fun h => Bool.noConfusion (congrFun h 0), Finset.mem_univ _⟩⟩
  let P : BitString (m + 1) → PMF (Fin p.leafCount) := fun x => leafDist p (mixDist μ₀ μ₁ (A x))
  have hvar := sum_sum_hellingerSq_le (leafDist p μ₀) P
  rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hvar
  have hreindex : ∑ x : BitString (m + 1), ∑ y : BitString (m + 1), hellingerSq (P x) (P y) =
      ∑ d ∈ D, ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) := by
    have hfull : ∑ x : BitString (m + 1), ∑ y : BitString (m + 1), hellingerSq (P x) (P y) =
        ∑ d : BitString (m + 1), ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) := by
      rw [Finset.sum_congr rfl fun x _ => (Fintype.sum_equiv (Equiv.addLeft x)
        (fun d => hellingerSq (P x) (P (x + d)))
        (fun y => hellingerSq (P x) (P y)) fun _ => rfl).symm, Finset.sum_comm]
    rw [hfull]
    symm
    refine Finset.sum_subset (Finset.erase_subset 0 Finset.univ) fun d _ hd => ?_
    have hd0 : d = 0 := by simpa [D] using hd
    subst hd0
    simp
  obtain ⟨d, hdD, hd_le⟩ := Finset.exists_le_of_sum_le hDne (show
      ∑ d ∈ D, (D.card : ℝ) * ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) ≤
        ∑ _d ∈ D, 2 * (2 ^ (m + 1) : ℝ) *
          ∑ x : BitString (m + 1), hellingerSq (leafDist p μ₀) (P x) by
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hreindex ▸ hvar) (Nat.cast_nonneg _))
  obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), d k = true := by
    obtain ⟨k, hne⟩ := Function.ne_iff.mp (Finset.mem_erase.mp hdD).1
    exact ⟨k, Bool.eq_true_of_not_eq_false hne⟩
  let emb : BitString m → BitString (m + 1) := Fin.insertNth (α := fun _ => Bool) k false
  have hxor_k (u : BitString m) : (emb u + d) k = true := by
    change (emb u k ^^ d k) = true
    simp [emb, hk]
  let ePair : BitString m × Bool ≃ BitString (m + 1) :=
    { toFun := fun ub => if ub.2 then emb ub.1 + d else emb ub.1
      invFun := fun x =>
        if x k then (Fin.removeNth k (x + d), true) else (Fin.removeNth k x, false)
      left_inv := fun ⟨u, b⟩ => by
        cases b
        · simp [emb]
        · simp [hxor_k u, BitString.add_cancel_right, emb]
      right_inv := fun x => by
        cases hxk : x k
        · have hx : emb (Fin.removeNth k x) = x := by
            simp [emb, ← hxk]
          simp [hxk, hx]
        · have hyk : (x + d) k = false := by
            change (x k ^^ d k) = false
            simp [hxk, hk]
          have hy : emb (Fin.removeNth k (x + d)) = x + d := by
            simp [emb, ← hyk]
          simp [hxk, hy, BitString.add_cancel_right] }
  let B : BitString m → Finset (Fin t) := fun u => A (ePair (u, false)) ∪ A (ePair (u, true))
  refine ⟨B, ?_, ?_, ?_⟩
  · intro u v huv
    simp only [B, Finset.disjoint_union_left, Finset.disjoint_union_right]
    refine ⟨⟨hdisj (ePair.injective.ne (by simp [huv])),
      hdisj (ePair.injective.ne (by simp [huv]))⟩,
      ⟨hdisj (ePair.injective.ne (by simp [huv])),
       hdisj (ePair.injective.ne (by simp [huv]))⟩⟩
  · ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_union]
    rw [ePair.surjective.exists, Prod.exists]
    simp only [Bool.exists_bool]
  · have hsplit : ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) =
        2 * ∑ u : BitString m, hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (B u))) := by
      rw [← Fintype.sum_equiv ePair _ _ fun _ => rfl, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_bool]
      have hcp : hellingerSq (P (ePair (u, false))) (P (ePair (u, true))) =
          hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (B u))) :=
        hellingerSq_leafDist_cutAndPaste p μ₀ μ₁ (hdisj (ePair.injective.ne (by simp)))
      have hadd : ePair (u, false) + d = ePair (u, true) := rfl
      have hadd' : ePair (u, true) + d = ePair (u, false) := BitString.add_cancel_right _ _
      rw [hadd, hadd', hellingerSq_comm (P (ePair (u, true))), hcp]
      ring
    rw [hDcard, hsplit] at hd_le
    linarith

private lemma prod_one_sub_inv_two_pow_ge (m : ℕ) :
    (1 : ℝ) / 4 ≤ ∏ k ∈ Finset.range m, (1 - ((2 : ℝ)⁻¹) ^ (k + 1)) := by
  cases m with
  | zero => norm_num
  | succ m =>
    have htail : ∀ r : ℕ, (1 : ℝ) / 2 + ((2 : ℝ)⁻¹) ^ (r + 1) ≤
        ∏ k ∈ Finset.range r, (1 - ((2 : ℝ)⁻¹) ^ (k + 2)) := by
      intro r
      induction r with
      | zero => norm_num
      | succ r ih =>
        rw [Finset.prod_range_succ]
        have hpos : 0 ≤ 1 - ((2 : ℝ)⁻¹) ^ (r + 2) := by
          have : ((2 : ℝ)⁻¹) ^ (r + 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          linarith
        have h1 : ((1 : ℝ) / 2 + ((2 : ℝ)⁻¹) ^ (r + 1)) * (1 - ((2 : ℝ)⁻¹) ^ (r + 2)) ≤
            (∏ k ∈ Finset.range r, (1 - ((2 : ℝ)⁻¹) ^ (k + 2))) *
              (1 - ((2 : ℝ)⁻¹) ^ (r + 2)) :=
          mul_le_mul_of_nonneg_right ih hpos
        have hpow : ((2 : ℝ)⁻¹) ^ (r + 1) = 2 * ((2 : ℝ)⁻¹) ^ (r + 2) := by
          rw [pow_succ]
          ring
        have hsq : ((2 : ℝ)⁻¹) ^ (r + 2) ≤ 1 / 4 := by
          have : ((2 : ℝ)⁻¹) ^ (r + 2) ≤ ((2 : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          linarith [show ((2 : ℝ)⁻¹) ^ 2 = (1 : ℝ) / 4 by norm_num]
        have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ (r + 2) := by positivity
        nlinarith
    rw [Finset.prod_range_succ']
    have h0 : 1 - ((2 : ℝ)⁻¹) ^ (0 + 1) = 1 / 2 := by norm_num
    rw [h0]
    have ht := htail m
    have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ (m + 1) := by positivity
    nlinarith

private lemma prod_mul_hellingerSq_biUnion_le {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) :
    ∀ m (A : BitString m → Finset (Fin t)),
      (Pairwise fun x y => Disjoint (A x) (A y)) →
      (∏ k ∈ Finset.range m, (1 - ((2 : ℝ)⁻¹) ^ (k + 1))) *
          hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (Finset.univ.biUnion A))) ≤
        ∑ x : BitString m, hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A x)))
  | 0, A, _ => by
    simp only [Finset.range_zero, Finset.prod_empty, one_mul]
    have hbi : Finset.univ.biUnion A = A Fin.elim0 := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx⟩ => by rwa [Subsingleton.elim x Fin.elim0] at hx, fun h => ⟨Fin.elim0, h⟩⟩
    rw [hbi, Fintype.sum_eq_single Fin.elim0 fun x hx => absurd (Subsingleton.elim x Fin.elim0) hx]
  | m + 1, A, hdisj => by
    obtain ⟨B, hBdisj, hBunion, hBstep⟩ := exists_halved_family p μ₀ μ₁ A hdisj
    have hih := prod_mul_hellingerSq_biUnion_le p μ₀ μ₁ m B hBdisj
    rw [hBunion] at hih
    rw [Finset.prod_range_succ]
    have hfac : 1 - ((2 : ℝ)⁻¹) ^ (m + 1) = ((2 ^ (m + 1) : ℝ) - 1) / (2 ^ (m + 1) : ℝ) := by
      have hpos : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      rw [inv_pow]
      field_simp
    have hfac_nn : 0 ≤ 1 - ((2 : ℝ)⁻¹) ^ (m + 1) := by
      have : ((2 : ℝ)⁻¹) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    have hpos : (0 : ℝ) < (2 ^ (m + 1) : ℝ) := by positivity
    calc (∏ k ∈ Finset.range m, (1 - ((2 : ℝ)⁻¹) ^ (k + 1))) * (1 - ((2 : ℝ)⁻¹) ^ (m + 1)) *
          hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (Finset.univ.biUnion A)))
        = (1 - ((2 : ℝ)⁻¹) ^ (m + 1)) *
            ((∏ k ∈ Finset.range m, (1 - ((2 : ℝ)⁻¹) ^ (k + 1))) *
              hellingerSq (leafDist p μ₀)
                (leafDist p (mixDist μ₀ μ₁ (Finset.univ.biUnion A)))) := by
          ring
      _ ≤ (1 - ((2 : ℝ)⁻¹) ^ (m + 1)) *
            ∑ x : BitString m, hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (B x))) :=
          mul_le_mul_of_nonneg_left hih hfac_nn
      _ ≤ ∑ x : BitString (m + 1),
            hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A x))) := by
          rw [hfac, div_mul_eq_mul_div, div_le_iff₀ hpos]
          linarith

private lemma prod_mul_hellingerSq_leafDist_le
    {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) :
    (∏ k ∈ Finset.range (Nat.clog 2 t), (1 - ((2 : ℝ)⁻¹) ^ (k + 1))) *
        hellingerSq (leafDist p μ₀) (leafDist p μ₁) ≤
      ∑ j : Fin t, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ j (μ₁ j))) := by
  let m : ℕ := Nat.clog 2 t
  have htm : t ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) t
  let e : BitString m ≃ Fin (2 ^ m) := BitString.equivFin m
  let A : BitString m → Finset (Fin t) := fun x =>
    if h : (e x).val < t then {⟨(e x).val, h⟩} else ∅
  have hdisj : Pairwise fun x y => Disjoint (A x) (A y) := by
    intro x y hxy
    simp only [A]
    split_ifs with hx hy
    · refine Finset.disjoint_singleton.mpr ?_
      intro heq
      exact hxy (e.injective (Fin.ext (congrArg (Fin.val (n := t)) heq)))
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_right _
  have hunion : Finset.univ.biUnion A = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, A]
    let x := e.symm ⟨j.val, j.isLt.trans_le htm⟩
    refine ⟨x, ?_⟩
    have hex : (e x).val = j.val := by simp [x]
    simp [hex, j.isLt]
  have hmain := prod_mul_hellingerSq_biUnion_le p μ₀ μ₁ m A hdisj
  rw [hunion, mixDist_univ] at hmain
  have hsum_eq :
      ∑ x : BitString m, hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A x))) =
        ∑ j : Fin t, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ j (μ₁ j))) := by
    have h1 := Fintype.sum_equiv e
      (fun x => hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A x))))
      (fun k : Fin (2 ^ m) => if h : k.val < t then
        hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ ⟨k.val, h⟩ (μ₁ ⟨k.val, h⟩)))
        else 0)
      (fun x => by
        by_cases h : (e x).val < t
        · simp only [A, h, ↓reduceDIte, mixDist_singleton]
        · simp only [A, h, ↓reduceDIte, mixDist_empty, hellingerSq_self])
    rw [h1]
    refine (Fintype.sum_of_injective (Fin.castLE htm) (Fin.castLE_injective htm) _ _
      (fun k hk => ?_) (fun j => ?_)).symm
    · have hnot : ¬ k.val < t := fun hlt => hk ⟨⟨k.val, hlt⟩, rfl⟩
      simp [hnot]
    · simp [j.isLt]
  rwa [hsum_eq] at hmain

/-- Quarter-factor form of Jayram's multiparty Hellinger inequality:
`(1 / 4) * h²(leafDist p μ₀, leafDist p μ₁) ≤
  ∑ j, h²(leafDist p μ₀, leafDist p (update μ₀ j (μ₁ j)))` [Jayram2009]. -/
theorem quarter_mul_hellingerSq_leafDist_le_sum
    {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) :
    (1 / 4 : ℝ) * hellingerSq (leafDist p μ₀) (leafDist p μ₁) ≤
      ∑ j : Fin t, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ j (μ₁ j))) :=
  (mul_le_mul_of_nonneg_right (prod_one_sub_inv_two_pow_ge (Nat.clog 2 t))
    (hellingerSq_nonneg (leafDist p μ₀) (leafDist p μ₁))).trans
    (prod_mul_hellingerSq_leafDist_le p μ₀ μ₁)

/-- **Two-party diagonal-to-axis Hellinger bound:** for every deterministic `2`-party NIH protocol
`p` and all product input distributions `μ₀, μ₁`,
`h²(leafDist p μ₀, leafDist p μ₁) ≤ 2 * ∑ j, h²(leafDist p μ₀, leafDist p (update μ₀ j (μ₁ j)))`
[BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.4]. -/
theorem hellingerSq_leafDist_le_two_mul_sum
    {X : Fin 2 → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) :
    hellingerSq (leafDist p μ₀) (leafDist p μ₁) ≤
      2 * ∑ j : Fin 2, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ j (μ₁ j))) := by
  have hmain := prod_mul_hellingerSq_leafDist_le p μ₀ μ₁
  rw [show Nat.clog 2 2 = 1 by decide, Finset.prod_range_one] at hmain
  linarith

end Cslib.Communication.NIH
