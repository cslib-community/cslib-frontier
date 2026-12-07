/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Scale Block-Label Sampling Lower Bound for Hadamard Spiky Rank

This module formalizes the elementary zero-`Real.log` (using only integer `Nat.log`),
zero-measure-theory multi-scale block-label sampling contradiction for `2 ^ n × 2 ^ n` real
Hadamard matrices:

1. Nonzero-filtered rank-1 family extraction from a canonical `Matrix.spikyRank` decomposition
   (`Matrix.exists_rankOne_of_spikyRank_le`), with total wire weight `≤ 2 * r * N`.
2. Dyadic scale partition, wire-weight identities, and division-free window averaging.
3. Row-degree pruning (`A₀`), two-stage finite product Bernoulli distribution on
   `Mid.powerset × A₀.powerset`, and an `E[|X| · |Y|]` lower bound.
4. Pointwise Hadamard submatrix rank upper bound `E[|X| · |Y|] ≤ N · (|Large| + α |Mid|)`.
5. Contradiction under the six finite parameter hypotheses
   (`Matrix.core_block_sampling_contradiction`).

## Main results

* `Matrix.exists_rankOne_of_spikyRank_le`: extracts a finite nonzero-filtered rank-1 family with
  total wire weight `≤ 2 * r * N` from a matrix of spiky rank `≤ r`.
* `Matrix.core_block_sampling_contradiction`: no `2 ^ n × 2 ^ n` real Hadamard matrix admits a
  finite nonzero-filtered rank-1 decomposition whose wire count satisfies the six block-sampling
  parameter hypotheses.

## References

* [L. Hambardzumyan, K. Myasnikov, A. Riazanov, M. Shirley, and A. Shraibman,
  *Spiky Rank and Its Applications to Rigidity and Circuits*]
  [HambardzumyanMyasnikovRiazanovShirleyShraibman2026]
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009]
-/

public section

namespace Matrix

open Finset

/-! ### Part 1: Finite product Bernoulli weights on `Finset.powerset` -/

section BernoulliPowerset

variable {γ : Type*} [DecidableEq γ]

/-- Product Bernoulli weight `∏_{i ∈ T} w i * ∏_{i ∈ U \ T} (1 - w i)` on subsets `T ⊆ U`. -/
private def bernoulliWeight (U : Finset γ) (w : γ → ℝ) (T : Finset γ) : ℝ :=
  (∏ i ∈ T, w i) * (∏ i ∈ U \ T, (1 - w i))

private theorem bernoulliWeight_nonneg {U : Finset γ} {w : γ → ℝ}
    (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) {T : Finset γ} (hT : T ⊆ U) :
    0 ≤ bernoulliWeight U w T := by
  refine mul_nonneg (Finset.prod_nonneg fun i hi => (hw i (hT hi)).1)
    (Finset.prod_nonneg fun i hi => ?_)
  have hiU : i ∈ U := (Finset.mem_sdiff.mp hi).1
  linarith [(hw i hiU).2]

private theorem sum_bernoulliWeight (U : Finset γ) (w : γ → ℝ) :
    ∑ T ∈ U.powerset, bernoulliWeight U w T = 1 := by
  induction U using Finset.induction_on with
  | empty =>
    simp [bernoulliWeight]
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ T ∈ s.powerset, bernoulliWeight (insert a s) w T =
          (1 - w a) * ∑ T ∈ s.powerset, bernoulliWeight s w T := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTs : T ⊆ s := Finset.mem_powerset.mp hT
        have haT : a ∉ T := fun h => ha (hTs h)
        have hsdiff : insert a s \ T = insert a (s \ T) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxs, hxT⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxs, hxT⟩
          · rintro (rfl | ⟨hxs, hxT⟩)
            · exact ⟨Or.inl rfl, haT⟩
            · exact ⟨Or.inr hxs, hxT⟩
        have ha_not_sdiff : a ∉ s \ T := fun h => ha (Finset.mem_sdiff.mp h).1
        simp only [bernoulliWeight, hsdiff, Finset.prod_insert ha_not_sdiff]
        ring
      have h2 : ∑ T ∈ s.powerset.image (insert a), bernoulliWeight (insert a s) w T =
          w a * ∑ T ∈ s.powerset, bernoulliWeight s w T := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun T hT => ?_
          have hTs : T ⊆ s := Finset.mem_powerset.mp hT
          have haT : a ∉ T := fun h => ha (hTs h)
          have hsdiff : insert a s \ insert a T = s \ T := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
            constructor
            · rintro ⟨rfl | hxs, hne, hxT⟩
              · exact absurd rfl hne
              · exact ⟨hxs, hxT⟩
            · rintro ⟨hxs, hxT⟩
              exact ⟨Or.inr hxs, fun h => ha (h ▸ hxs), hxT⟩
          simp only [bernoulliWeight, hsdiff, Finset.prod_insert haT]
          ring
        · intro T₁ hT₁ T₂ hT₂ hEq
          have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
          have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun X => X.erase a) hEq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro T hT hImg
      rw [Finset.mem_image] at hImg
      obtain ⟨T', _, rfl⟩ := hImg
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a T'))

private theorem sum_bernoulliWeight_subset (U S : Finset γ) (hSU : S ⊆ U) (w : γ → ℝ) :
    ∑ T ∈ U.powerset.filter (fun T => S ⊆ T), bernoulliWeight U w T = ∏ i ∈ S, w i := by
  have hbij : ∑ T ∈ U.powerset.filter (fun T => S ⊆ T), bernoulliWeight U w T =
      ∑ T' ∈ (U \ S).powerset, (∏ i ∈ S, w i) * bernoulliWeight (U \ S) w T' := by
    symm
    refine Finset.sum_bij (fun T' _ => S ∪ T') ?_ ?_ ?_ ?_
    · intro T' hT'
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.union_subset hSU
        ((Finset.mem_powerset.mp hT').trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hd₁ : Disjoint S T₁ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT₁)
      have hd₂ : Disjoint S T₂ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT₂)
      have h1 : (S ∪ T₁) \ S = T₁ := by rw [Finset.union_sdiff_cancel_left hd₁]
      have h2 : (S ∪ T₂) \ S = T₂ := by rw [Finset.union_sdiff_cancel_left hd₂]
      rw [← h1, ← h2, hEq]
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨T \ S,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hT.1 Subset.rfl), ?_⟩
      exact Finset.union_sdiff_of_subset hT.2
    · intro T' hT'
      have hd : Disjoint S T' :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT')
      have hsdiff : U \ (S ∪ T') = (U \ S) \ T' := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
      simp only [bernoulliWeight, Finset.prod_union hd, hsdiff, mul_assoc]
  rw [hbij, ← Finset.mul_sum, sum_bernoulliWeight, mul_one]

private theorem sum_bernoulliWeight_mul_card (U : Finset γ) (w : γ → ℝ) :
    ∑ T ∈ U.powerset, bernoulliWeight U w T * (T.card : ℝ) = ∑ i ∈ U, w i := by
  have hcard : ∀ T ∈ U.powerset,
      (T.card : ℝ) = ∑ i ∈ U, if i ∈ T then (1 : ℝ) else 0 := by
    intro T hT
    have hTU : T ⊆ U := Finset.mem_powerset.mp hT
    have hfilt : U.filter (fun i => i ∈ T) = T := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hTU h, h⟩⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfilt]
  calc ∑ T ∈ U.powerset, bernoulliWeight U w T * (T.card : ℝ)
      = ∑ T ∈ U.powerset, ∑ i ∈ U,
          bernoulliWeight U w T * (if i ∈ T then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [hcard T hT, Finset.mul_sum]
    _ = ∑ i ∈ U, ∑ T ∈ U.powerset,
          bernoulliWeight U w T * (if i ∈ T then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ i ∈ U, ∑ T ∈ U.powerset.filter (fun T => ({i} : Finset γ) ⊆ T),
          bernoulliWeight U w T := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        simp [Finset.singleton_subset_iff]
    _ = ∑ i ∈ U, w i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [sum_bernoulliWeight_subset U {i} (Finset.singleton_subset_iff.mpr hi) w,
          Finset.prod_singleton]

end BernoulliPowerset

/-! ### Part 2: Elementary dyadic summation helpers -/

private theorem sum_two_pow_range_le_nat (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), 2 ^ k ≤ 2 * 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem sum_inv_two_pow_Ico_le (j n : ℕ) :
    ∑ k ∈ Finset.Ico (j + 1) (n + 1), ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := by
  by_cases hjn : j ≤ n
  · have hexact : ∀ m : ℕ,
        (∑ k ∈ Finset.Ico (j + 1) (j + m + 1), ((2 : ℝ) ^ k)⁻¹) +
          ((2 : ℝ) ^ (j + m))⁻¹ = ((2 : ℝ) ^ j)⁻¹ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hIco : Finset.Ico (j + 1) (j + (m + 1) + 1) =
            insert (j + m + 1) (Finset.Ico (j + 1) (j + m + 1)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnotmem : j + m + 1 ∉ Finset.Ico (j + 1) (j + m + 1) := by simp
        rw [hIco, Finset.sum_insert hnotmem]
        have hhalf : ((2 : ℝ) ^ (j + (m + 1)))⁻¹ + ((2 : ℝ) ^ (j + m + 1))⁻¹ =
            ((2 : ℝ) ^ (j + m))⁻¹ := by
          have h1 : j + (m + 1) = j + m + 1 := by omega
          rw [h1, pow_succ]
          field_simp
          ring
        linarith
    have hnm : n = j + (n - j) := by omega
    have h0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (j + (n - j)))⁻¹ := by positivity
    have he := hexact (n - j)
    rw [hnm]
    linarith
  · have hemp : Finset.Ico (j + 1) (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

private theorem mul_le_two_pow_mul_add_of_max_lt {a b j : ℕ}
    (h : max a b < 2 ^ (j + 1)) : a * b ≤ 2 ^ j * (a + b) := by
  have h1 : 2 * min a b ≤ a + b := by omega
  have h2 : max a b ≤ 2 * 2 ^ j := by
    rw [pow_succ'] at h
    omega
  have hprod : a * b = min a b * max a b := by
    rcases le_total a b with hab | hba
    · simp [hab]
    · simp [hba, mul_comm]
  have h2mul : 2 * (a * b) ≤ 2 * (2 ^ j * (a + b)) := by
    calc 2 * (a * b)
        = (2 * min a b) * max a b := by rw [hprod]; ring
      _ ≤ (a + b) * (2 * 2 ^ j) := Nat.mul_le_mul h1 h2
      _ = 2 * (2 ^ j * (a + b)) := by ring
  omega

/-! ### Part 3: Extracting a nonzero-filtered rank-1 family from a spiky decomposition -/

/-- From a spiky decomposition of `H : Matrix (Fin N) (Fin N) ℝ` with `H.spikyRank ≤ r`,
extract a finite nonzero-filtered rank-1 family with total wire weight `≤ 2 * r * N`. -/
theorem exists_rankOne_of_spikyRank_le {N r : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hr : H.spikyRank ≤ r) :
    ∃ (I : Finset (Fin H.spikyRank × ℕ))
      (rowVec colVec : (Fin H.spikyRank × ℕ) → Fin N → ℝ),
      (∀ e ∈ I, (Finset.univ.filter fun i => rowVec e i ≠ 0).Nonempty) ∧
      (∀ e ∈ I, (Finset.univ.filter fun j => colVec e j ≠ 0).Nonempty) ∧
      (∀ i j, H i j = ∑ e ∈ I, rowVec e i * colVec e j) ∧
      (∑ e ∈ I, ((Finset.univ.filter fun i => rowVec e i ≠ 0).card +
                 (Finset.univ.filter fun j => colVec e j ≠ 0).card)) ≤ 2 * r * N := by
  classical
  obtain ⟨S, hsum⟩ := exists_spikyDecomp_of_spikyRank_eq H
  let I₀ : Finset (Fin H.spikyRank × ℕ) :=
    Finset.univ.biUnion fun t : Fin H.spikyRank =>
      (Finset.univ.image (S t).rowBlock).image (fun b => (t, b))
  let rowVec : (Fin H.spikyRank × ℕ) → Fin N → ℝ :=
    fun e i => if (S e.1).rowBlock i = e.2 then (S e.1).rowScale i else 0
  let colVec : (Fin H.spikyRank × ℕ) → Fin N → ℝ :=
    fun e j => if (S e.1).colBlock j = e.2 then (S e.1).colScale j else 0
  let A (e : Fin H.spikyRank × ℕ) : Finset (Fin N) :=
    Finset.univ.filter fun i => rowVec e i ≠ 0
  let B (e : Fin H.spikyRank × ℕ) : Finset (Fin N) :=
    Finset.univ.filter fun j => colVec e j ≠ 0
  let I : Finset (Fin H.spikyRank × ℕ) :=
    I₀.filter fun e => (A e).Nonempty ∧ (B e).Nonempty
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin H.spikyRank)) : Set (Fin H.spikyRank))
      (fun t => (Finset.univ.image (S t).rowBlock).image (fun b => (t, b))) := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_image] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁
    obtain ⟨_, _, hEq⟩ := hp₂
    exact hne (Prod.mk.inj hEq).1.symm
  refine ⟨I, rowVec, colVec,
    fun e he => (Finset.mem_filter.mp he).2.1,
    fun e he => (Finset.mem_filter.mp he).2.2, ?_, ?_⟩
  · intro i j
    have hH : H i j = ∑ t : Fin H.spikyRank, (S t).toMatrix i j := by
      have hij := congrFun (congrFun hsum.symm i) j
      simpa only [Matrix.sum_apply] using hij
    rw [hH]
    have hI_eq_I₀ : ∑ e ∈ I, rowVec e i * colVec e j = ∑ e ∈ I₀, rowVec e i * colVec e j := by
      rw [Finset.sum_subset (Finset.filter_subset _ _)]
      intro e he₀ heI
      have hnot : ¬ ((A e).Nonempty ∧ (B e).Nonempty) := fun h =>
        heI (Finset.mem_filter.mpr ⟨he₀, h⟩)
      by_cases hA : (A e).Nonempty
      · have hB : ¬ (B e).Nonempty := fun hb => hnot ⟨hA, hb⟩
        have hzero : colVec e j = 0 := by
          by_contra hne
          exact hB ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        rw [hzero, mul_zero]
      · have hzero : rowVec e i = 0 := by
          by_contra hne
          exact hA ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        rw [hzero, zero_mul]
    rw [hI_eq_I₀, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_image (fun b₁ _ b₂ _ hEq => (Prod.mk.inj hEq).2), SpikyMatrix.toMatrix_apply]
    have hmem : (S t).rowBlock i ∈ Finset.univ.image (S t).rowBlock :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [Finset.sum_eq_single ((S t).rowBlock i)]
    · simp only [rowVec, colVec, ite_true]
      by_cases hcc : (S t).rowBlock i = (S t).colBlock j
      · simp [hcc]
      · simp [hcc, Ne.symm hcc]
    · intro b _ hne
      simp [rowVec, Ne.symm hne]
    · intro hnot; exact absurd hmem hnot
  · have hsub : ∑ e ∈ I, ((A e).card + (B e).card) ≤ ∑ e ∈ I₀, ((A e).card + (B e).card) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hI₀_sum : ∑ e ∈ I₀, ((A e).card + (B e).card) ≤ 2 * H.spikyRank * N := by
      rw [Finset.sum_biUnion hdisj]
      calc ∑ t : Fin H.spikyRank,
            ∑ e ∈ (Finset.univ.image (S t).rowBlock).image (fun b => (t, b)),
              ((A e).card + (B e).card)
          = ∑ t : Fin H.spikyRank,
            ∑ b ∈ Finset.univ.image (S t).rowBlock, ((A (t, b)).card + (B (t, b)).card) := by
            refine Finset.sum_congr rfl fun t _ =>
              Finset.sum_image (fun b₁ _ b₂ _ hEq => (Prod.mk.inj hEq).2)
        _ ≤ ∑ _t : Fin H.spikyRank, (N + N) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [Finset.sum_add_distrib]
            have hA_disj : Set.PairwiseDisjoint
                ((Finset.univ.image (S t).rowBlock) : Set ℕ) (fun b => A (t, b)) := by
              intro b₁ _ b₂ _ hne
              rw [Function.onFun, Finset.disjoint_left]
              intro i hi₁ hi₂
              have h1 : rowVec (t, b₁) i ≠ 0 := (Finset.mem_filter.mp hi₁).2
              have h2 : rowVec (t, b₂) i ≠ 0 := (Finset.mem_filter.mp hi₂).2
              have hb₁ : (S t).rowBlock i = b₁ := by
                by_contra hc; exact h1 (by simp [rowVec, hc])
              have hb₂ : (S t).rowBlock i = b₂ := by
                by_contra hc; exact h2 (by simp [rowVec, hc])
              exact hne (hb₁.symm.trans hb₂)
            have hB_disj : Set.PairwiseDisjoint
                ((Finset.univ.image (S t).rowBlock) : Set ℕ) (fun b => B (t, b)) := by
              intro b₁ _ b₂ _ hne
              rw [Function.onFun, Finset.disjoint_left]
              intro j hj₁ hj₂
              have h1 : colVec (t, b₁) j ≠ 0 := (Finset.mem_filter.mp hj₁).2
              have h2 : colVec (t, b₂) j ≠ 0 := (Finset.mem_filter.mp hj₂).2
              have hb₁ : (S t).colBlock j = b₁ := by
                by_contra hc; exact h1 (by simp [colVec, hc])
              have hb₂ : (S t).colBlock j = b₂ := by
                by_contra hc; exact h2 (by simp [colVec, hc])
              exact hne (hb₁.symm.trans hb₂)
            have hA_le : ∑ b ∈ Finset.univ.image (S t).rowBlock, (A (t, b)).card ≤ N := by
              rw [← Finset.card_biUnion hA_disj]
              exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
            have hB_le : ∑ b ∈ Finset.univ.image (S t).rowBlock, (B (t, b)).card ≤ N := by
              rw [← Finset.card_biUnion hB_disj]
              exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
            exact Nat.add_le_add hA_le hB_le
        _ = 2 * H.spikyRank * N := by
            rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
            ring
    have hmul : 2 * H.spikyRank * N ≤ 2 * r * N :=
      Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 hr)
    exact hsub.trans (hI₀_sum.trans hmul)

/-! ### Part 4: Modular steps of the Core Block-Sampling Bound -/

/-- Steps 1 & 2: Dyadic scale partition, wire identities, and window averaging. -/
private theorem exists_good_scale_partition {ι : Type*} [DecidableEq ι]
    {n L : ℕ} {ρ' : ℝ}
    (I : Finset ι) (A B : ι → Finset (Fin (2 ^ n)))
    (hA_ne : ∀ e ∈ I, (A e).Nonempty)
    (hL : 1 ≤ L) (hHyp1 : n / 6 + L ≤ n / 3)
    (hHyp2 : ((∑ e ∈ I, ((A e).card + (B e).card) : ℕ) : ℝ) ≤
      ρ' * ((2 ^ n : ℕ) : ℝ) * (((n / 3 - L) - n / 6 + 1 : ℕ) : ℝ)) :
    ∃ (k : ℕ) (Small Mid Large : Finset ι),
      n / 6 ≤ k ∧ k ≤ n / 3 - L ∧
      I = Small ∪ (Mid ∪ Large) ∧
      Disjoint Small (Mid ∪ Large) ∧ Disjoint Mid Large ∧
      (2 : ℝ) ^ (k + L) * (Large.card : ℝ) ≤ 6 * ρ' * ((2 ^ n : ℕ) : ℝ) ∧
      ((∑ e ∈ Small, (A e).card * (B e).card : ℕ) : ℝ) ≤
        3 * ρ' * ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ k ∧
      ((∑ e ∈ Mid, ((A e).card + (B e).card) : ℕ) : ℝ) ≤
        3 * (L : ℝ) * ρ' * ((2 ^ n : ℕ) : ℝ) ∧
      (Mid.card : ℝ) * (2 : ℝ) ^ k ≤ 3 * (L : ℝ) * ρ' * ((2 ^ n : ℕ) : ℝ) ∧
      (∀ e ∈ Mid, (A e).card ≤ 2 ^ (k + L)) := by
  classical
  let N : ℕ := 2 ^ n
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let r (e : ι) : ℕ := (A e).card
  let c (e : ι) : ℕ := (B e).card
  let s (e : ι) : ℕ := max (r e) (c e)
  let sc (e : ι) : ℕ := Nat.log 2 (s e)
  let W : ℕ := ∑ e ∈ I, (r e + c e)
  have hs_pos : ∀ e ∈ I, 1 ≤ s e := fun e he =>
    le_trans (Finset.card_pos.mpr (hA_ne e he)) (le_max_left _ _)
  have hs_le : ∀ e ∈ I, s e ≤ N := fun e _ =>
    max_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
           ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
  have hsc_le : ∀ e ∈ I, sc e ≤ n := fun e he => by
    have hlog : Nat.log 2 (s e) ≤ Nat.log 2 N := Nat.log_mono_right (b := 2) (hs_le e he)
    rwa [show N = 2 ^ n from rfl, Nat.log_pow one_lt_two n] at hlog
  have hsc_mem : ∀ e ∈ I, sc e ∈ Finset.range (n + 1) := fun e he =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hsc_le e he))
  let Bj (j : ℕ) : Finset ι := I.filter fun e => sc e = j
  let wj (j : ℕ) : ℕ := ∑ e ∈ Bj j, (r e + c e)
  let mk (k : ℕ) : ℕ := ∑ j ∈ (Finset.range (n + 1)).filter (fun j => k ≤ j), (Bj j).card
  let Sk (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, ∑ e ∈ Bj j, r e * c e
  have hW_eq : ∑ j ∈ Finset.range (n + 1), wj j = W :=
    Finset.sum_fiberwise_of_maps_to hsc_mem (fun e => r e + c e)
  have hLem1a_nat : ∑ k ∈ Finset.range (n + 1), 2 ^ k * mk k ≤ 2 * W := by
    have hswap : ∑ k ∈ Finset.range (n + 1), 2 ^ k * mk k =
        ∑ j ∈ Finset.range (n + 1), (Bj j).card * ∑ k ∈ Finset.range (j + 1), 2 ^ k := by
      calc ∑ k ∈ Finset.range (n + 1), 2 ^ k * mk k
          = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              if k ≤ j then 2 ^ k * (Bj j).card else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [mk, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
        _ = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
              if k ≤ j then 2 ^ k * (Bj j).card else 0 := Finset.sum_comm
        _ = ∑ j ∈ Finset.range (n + 1), (Bj j).card * ∑ k ∈ Finset.range (j + 1), 2 ^ k := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hfilt : (Finset.range (n + 1)).filter (fun k => k ≤ j) =
                Finset.range (j + 1) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [← Finset.sum_filter, hfilt, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hswap, ← hW_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpow_le : 2 ^ j * (Bj j).card ≤ wj j := by
      calc 2 ^ j * (Bj j).card
          = ∑ _e ∈ Bj j, 2 ^ j := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ Bj j, (r e + c e) := by
            refine Finset.sum_le_sum fun e he => ?_
            have hmem := Finset.mem_filter.mp he
            have h2j : 2 ^ j ≤ s e :=
              hmem.2 ▸ Nat.pow_log_le_self 2 (by have := hs_pos e hmem.1; omega)
            have hs_add : s e ≤ r e + c e := by dsimp only [s]; omega
            exact h2j.trans hs_add
    calc (Bj j).card * ∑ k ∈ Finset.range (j + 1), 2 ^ k
        ≤ (Bj j).card * (2 * 2 ^ j) := Nat.mul_le_mul_left _ (sum_two_pow_range_le_nat j)
      _ = 2 * (2 ^ j * (Bj j).card) := by ring
      _ ≤ 2 * wj j := Nat.mul_le_mul_left 2 hpow_le
  have hLem1a : ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (mk k : ℝ) ≤ 2 * (W : ℝ) := by
    exact_mod_cast hLem1a_nat
  have hLem1b : ∑ k ∈ Finset.range (n + 1), (Sk k : ℝ) / (2 : ℝ) ^ k ≤ (W : ℝ) := by
    let aj (j : ℕ) : ℝ := ((∑ e ∈ Bj j, r e * c e : ℕ) : ℝ)
    have haj_le : ∀ j, aj j ≤ (2 : ℝ) ^ j * (wj j : ℝ) := fun j => by
      have hnat : ∑ e ∈ Bj j, r e * c e ≤ 2 ^ j * wj j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e he => ?_
        have hmem := Finset.mem_filter.mp he
        have hlt : max (r e) (c e) < 2 ^ (j + 1) :=
          hmem.2 ▸ Nat.lt_pow_succ_log_self one_lt_two (s e)
        exact mul_le_two_pow_mul_add_of_max_lt hlt
      dsimp only [aj]
      exact_mod_cast hnat
    have hswap : ∑ k ∈ Finset.range (n + 1), (Sk k : ℝ) / (2 : ℝ) ^ k =
        ∑ j ∈ Finset.range (n + 1),
          aj j * ∑ k ∈ Finset.Ico (j + 1) (n + 1), ((2 : ℝ) ^ k)⁻¹ := by
      calc ∑ k ∈ Finset.range (n + 1), (Sk k : ℝ) / (2 : ℝ) ^ k
          = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              if j < k then aj j * ((2 : ℝ) ^ k)⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hfilt : (Finset.range (n + 1)).filter (fun j => j < k) = Finset.range k := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, div_eq_mul_inv]
            congr 1
            simp only [Sk, aj, Nat.cast_sum]
        _ = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
              if j < k then aj j * ((2 : ℝ) ^ k)⁻¹ else 0 := Finset.sum_comm
        _ = ∑ j ∈ Finset.range (n + 1),
              aj j * ∑ k ∈ Finset.Ico (j + 1) (n + 1), ((2 : ℝ) ^ k)⁻¹ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hfilt : (Finset.range (n + 1)).filter (fun k => j < k) =
                Finset.Ico (j + 1) (n + 1) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
              omega
            rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum]
    rw [hswap]
    calc ∑ j ∈ Finset.range (n + 1),
          aj j * ∑ k ∈ Finset.Ico (j + 1) (n + 1), ((2 : ℝ) ^ k)⁻¹
        ≤ ∑ j ∈ Finset.range (n + 1), ((2 : ℝ) ^ j * (wj j : ℝ)) * ((2 : ℝ) ^ j)⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h2 : 0 ≤ ∑ k ∈ Finset.Ico (j + 1) (n + 1), ((2 : ℝ) ^ k)⁻¹ :=
            Finset.sum_nonneg fun _ _ => by positivity
          exact mul_le_mul (haj_le j) (sum_inv_two_pow_Ico_le j n) h2
            (mul_nonneg (by positivity) (Nat.cast_nonneg _))
      _ = ∑ j ∈ Finset.range (n + 1), (wj j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hne : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [hne]
      _ = (W : ℝ) := by exact_mod_cast hW_eq
  -- Window averaging on [k_min, k_max]
  let k_min : ℕ := n / 6
  let k_max : ℕ := n / 3 - L
  let K : ℕ := k_max - k_min + 1
  have hk_le : k_min ≤ k_max := by omega
  let win : Finset ℕ := Finset.Icc k_min k_max
  have hwin_card : win.card = K := by
    simp only [win, K, Nat.card_Icc]; omega
  have hwin_ne : win.Nonempty := ⟨k_min, Finset.mem_Icc.mpr ⟨le_rfl, hk_le⟩⟩
  let Ak (k : ℕ) : ℝ := (2 : ℝ) ^ (k + L) * (mk (k + L) : ℝ)
  let Bk (k : ℕ) : ℝ := (Sk k : ℝ) / (2 : ℝ) ^ k
  let Wmid (k : ℕ) : ℝ := ∑ j ∈ Finset.Ico k (k + L), (wj j : ℝ)
  let Ψ (k : ℕ) : ℝ := (L : ℝ) * Ak k + 2 * (L : ℝ) * Bk k + 2 * Wmid k
  have hsum_Ak : ∑ k ∈ win, Ak k ≤ 2 * (W : ℝ) := by
    have hinj : ∑ k ∈ win, Ak k = ∑ t ∈ win.image (· + L), (2 : ℝ) ^ t * (mk t : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
    rw [hinj]
    have hsub : win.image (· + L) ⊆ Finset.range (n + 1) := by
      intro t ht
      rw [Finset.mem_image] at ht
      obtain ⟨k, hk, rfl⟩ := ht
      have hk' := (Finset.mem_Icc.mp hk).2
      rw [Finset.mem_range]; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)).trans hLem1a
  have hsum_Bk : ∑ k ∈ win, Bk k ≤ (W : ℝ) := by
    have hsub : win ⊆ Finset.range (n + 1) := by
      intro k hk
      have hk' := (Finset.mem_Icc.mp hk).2
      rw [Finset.mem_range]; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)).trans hLem1b
  have hsum_Wmid : ∑ k ∈ win, Wmid k ≤ (L : ℝ) * (W : ℝ) := by
    have hshift : ∀ k ∈ win, Wmid k = ∑ t ∈ Finset.range L, (wj (k + t) : ℝ) := by
      intro k _
      dsimp only [Wmid]
      symm
      refine Finset.sum_bij (fun t _ => k + t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
      · intro t₁ _ t₂ _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    calc ∑ k ∈ win, Wmid k
        = ∑ k ∈ win, ∑ t ∈ Finset.range L, (wj (k + t) : ℝ) := Finset.sum_congr rfl hshift
      _ = ∑ t ∈ Finset.range L, ∑ k ∈ win, (wj (k + t) : ℝ) := Finset.sum_comm
      _ ≤ ∑ _t ∈ Finset.range L, (W : ℝ) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [Finset.mem_range] at ht
          have hinj : ∑ k ∈ win, (wj (k + t) : ℝ) = ∑ j ∈ win.image (· + t), (wj j : ℝ) := by
            rw [Finset.sum_image (fun a _ b _ h => by omega)]
          rw [hinj]
          have hsub : win.image (· + t) ⊆ Finset.range (n + 1) := by
            intro j hj
            rw [Finset.mem_image] at hj
            obtain ⟨k, hk, rfl⟩ := hj
            have hk' := (Finset.mem_Icc.mp hk).2
            rw [Finset.mem_range]; omega
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ => Nat.cast_nonneg _).trans (by exact_mod_cast hW_eq.le)
      _ = (L : ℝ) * (W : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_Ψ : ∑ k ∈ win, Ψ k ≤ ∑ _k ∈ win, (6 * (L : ℝ) * ρ' * (N : ℝ)) := by
    have h1 : ∑ k ∈ win, Ψ k =
        (L : ℝ) * (∑ k ∈ win, Ak k) + 2 * (L : ℝ) * (∑ k ∈ win, Bk k) +
          2 * (∑ k ∈ win, Wmid k) := by
      simp only [Ψ, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : (W : ℝ) ≤ ρ' * (N : ℝ) * (K : ℝ) := hHyp2
    have h3 : ∑ _k ∈ win, (6 * (L : ℝ) * ρ' * (N : ℝ)) =
        6 * (L : ℝ) * (ρ' * (N : ℝ) * (K : ℝ)) := by
      rw [Finset.sum_const, hwin_card, nsmul_eq_mul]; ring
    rw [h1, h3]
    nlinarith [hsum_Ak, hsum_Bk, hsum_Wmid, h2, hL_pos]
  obtain ⟨k, hk_win, hΨk⟩ := Finset.exists_le_of_sum_le hwin_ne hsum_Ψ
  have hk_lo : k_min ≤ k := (Finset.mem_Icc.mp hk_win).1
  have hk_hi : k ≤ k_max := (Finset.mem_Icc.mp hk_win).2
  have hAk_nn : 0 ≤ Ak k := mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
  have hBk_nn : 0 ≤ Bk k := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  have hWmid_nn : 0 ≤ Wmid k := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hAk_le : (2 : ℝ) ^ (k + L) * (mk (k + L) : ℝ) ≤ 6 * ρ' * (N : ℝ) := by
    have hmul : (L : ℝ) * Ak k ≤ (L : ℝ) * (6 * ρ' * (N : ℝ)) := by
      dsimp only [Ψ] at hΨk; nlinarith
    exact le_of_mul_le_mul_left hmul hL_pos
  have hSk_le : (Sk k : ℝ) ≤ 3 * ρ' * (N : ℝ) * (2 : ℝ) ^ k := by
    have hmul : (2 * (L : ℝ)) * Bk k ≤ (2 * (L : ℝ)) * (3 * ρ' * (N : ℝ)) := by
      dsimp only [Ψ] at hΨk; nlinarith
    have hBk_le : Bk k ≤ 3 * ρ' * (N : ℝ) := le_of_mul_le_mul_left hmul (by positivity)
    dsimp only [Bk] at hBk_le
    rwa [div_le_iff₀ (by positivity)] at hBk_le
  have hWmid_le : Wmid k ≤ 3 * (L : ℝ) * ρ' * (N : ℝ) := by
    dsimp only [Ψ] at hΨk; nlinarith
  let Small : Finset ι := I.filter fun e => sc e < k
  let Mid : Finset ι := I.filter fun e => k ≤ sc e ∧ sc e < k + L
  let Large : Finset ι := I.filter fun e => k + L ≤ sc e
  have hpartI : I = Small ∪ (Mid ∪ Large) := by
    ext e
    simp only [Small, Mid, Large, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      by_cases h1 : sc e < k
      · exact Or.inl ⟨he, h1⟩
      · by_cases h2 : sc e < k + L
        · exact Or.inr (Or.inl ⟨he, by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨he, by omega⟩)
    · rintro (⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hd1 : Disjoint Small (Mid ∪ Large) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hlt := (Finset.mem_filter.mp he1).2
    rcases Finset.mem_union.mp he2 with hM | hLg
    · have := (Finset.mem_filter.mp hM).2.1; omega
    · have := (Finset.mem_filter.mp hLg).2; omega
  have hd2 : Disjoint Mid Large := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := (Finset.mem_filter.mp he1).2.2
    have h2 := (Finset.mem_filter.mp he2).2
    omega
  have hLarge_card : Large.card = mk (k + L) := by
    dsimp only [Large, mk]
    have hmap : ∀ e ∈ I.filter (fun e => k + L ≤ sc e),
        sc e ∈ (Finset.range (n + 1)).filter (fun j => k + L ≤ j) := by
      intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨hsc_mem e he.1, he.2⟩
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap (fun _ => 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext e
    simp only [Bj, Finset.mem_filter]
    have hjL := (Finset.mem_filter.mp hj).2
    constructor
    · rintro ⟨⟨heI, _⟩, rfl⟩; exact ⟨heI, rfl⟩
    · rintro ⟨heI, rfl⟩; exact ⟨⟨heI, hjL⟩, rfl⟩
  have hSmall_sum : ∑ e ∈ Small, r e * c e = Sk k := by
    dsimp only [Small, Sk]
    have hmap : ∀ e ∈ I.filter (fun e => sc e < k), sc e ∈ Finset.range k := fun e he =>
      Finset.mem_range.mpr (Finset.mem_filter.mp he).2
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun e => r e * c e)]
    refine Finset.sum_congr rfl fun j hj => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Bj, Finset.mem_filter]
    have hjk : j < k := Finset.mem_range.mp hj
    constructor
    · rintro ⟨⟨heI, _⟩, rfl⟩; exact ⟨heI, rfl⟩
    · rintro ⟨heI, rfl⟩; exact ⟨⟨heI, hjk⟩, rfl⟩
  have hMid_wires : ((∑ e ∈ Mid, (r e + c e) : ℕ) : ℝ) = Wmid k := by
    dsimp only [Mid, Wmid]
    have hmap : ∀ e ∈ I.filter (fun e => k ≤ sc e ∧ sc e < k + L),
        sc e ∈ Finset.Ico k (k + L) := fun e he =>
      Finset.mem_Ico.mpr (Finset.mem_filter.mp he).2
    have hnat : ∑ e ∈ I.filter (fun e => k ≤ sc e ∧ sc e < k + L), (r e + c e) =
        ∑ j ∈ Finset.Ico k (k + L), wj j := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap (fun e => r e + c e)]
      refine Finset.sum_congr rfl fun j hj => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [Bj, Finset.mem_filter]
      have hjI := Finset.mem_Ico.mp hj
      constructor
      · rintro ⟨⟨heI, _⟩, rfl⟩; exact ⟨heI, rfl⟩
      · rintro ⟨heI, rfl⟩; exact ⟨⟨heI, hjI⟩, rfl⟩
    rw [hnat, Nat.cast_sum]
  have hMid_card_le : (Mid.card : ℝ) * (2 : ℝ) ^ k ≤ 3 * (L : ℝ) * ρ' * (N : ℝ) := by
    have hnat : Mid.card * 2 ^ k ≤ ∑ e ∈ Mid, (r e + c e) := by
      calc Mid.card * 2 ^ k
          = ∑ _e ∈ Mid, 2 ^ k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ e ∈ Mid, (r e + c e) := by
            refine Finset.sum_le_sum fun e he => ?_
            have hm := Finset.mem_filter.mp he
            have h1 : 2 ^ k ≤ 2 ^ (sc e) := Nat.pow_le_pow_right (by norm_num) hm.2.1
            have h2 : 2 ^ (sc e) ≤ s e :=
              Nat.pow_log_le_self 2 (by have := hs_pos e hm.1; omega)
            have h3 : s e ≤ r e + c e := by dsimp only [s]; omega
            exact h1.trans (h2.trans h3)
    have hR : (Mid.card : ℝ) * (2 : ℝ) ^ k ≤ ((∑ e ∈ Mid, (r e + c e) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith [hMid_wires, hWmid_le]
  have hMid_row_le : ∀ e ∈ Mid, r e ≤ 2 ^ (k + L) := by
    intro e he
    have hm := Finset.mem_filter.mp he
    have h1 : r e ≤ s e := le_max_left _ _
    have h2 : s e < 2 ^ (sc e + 1) := Nat.lt_pow_succ_log_self one_lt_two (s e)
    have h3 : 2 ^ (sc e + 1) ≤ 2 ^ (k + L) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨k, Small, Mid, Large, hk_lo, hk_hi, hpartI, hd1, hd2,
    hLarge_card.symm ▸ hAk_le, hSmall_sum.symm ▸ hSk_le,
    hMid_wires.symm ▸ hWmid_le, hMid_card_le, hMid_row_le⟩

/-- Step 3: Row-degree pruning produces `A₀ ⊆ Fin N` of size `≥ N / 2` with `d(x) ≤ D`. -/
private theorem row_degree_pruning {ι : Type*} {N L D : ℕ} {ρ' : ℝ}
    (Mid : Finset ι) (A B : ι → Finset (Fin N))
    (hN_pos : 0 < N)
    (hMid_wires : ((∑ e ∈ Mid, ((A e).card + (B e).card) : ℕ) : ℝ) ≤
      3 * (L : ℝ) * ρ' * (N : ℝ))
    (hHyp3 : 6 * (L : ℝ) * ρ' < (D : ℝ) + 1) :
    (N : ℝ) / 2 ≤ ((Finset.univ.filter fun x : Fin N =>
      (Mid.filter fun e => x ∈ A e).card ≤ D).card : ℝ) := by
  classical
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let d (x : Fin N) : ℕ := (Mid.filter fun e => x ∈ A e).card
  let A₀ : Finset (Fin N) := Finset.univ.filter fun x : Fin N => d x ≤ D
  have hsum_d : ∑ x : Fin N, d x ≤ ∑ e ∈ Mid, ((A e).card + (B e).card) := by
    have hdc : ∑ x : Fin N, d x = ∑ e ∈ Mid, (A e).card := by
      calc ∑ x : Fin N, d x
          = ∑ x : Fin N, ∑ e ∈ Mid, if x ∈ A e then 1 else 0 :=
            Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
        _ = ∑ e ∈ Mid, ∑ x : Fin N, if x ∈ A e then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ Mid, (A e).card := by
            refine Finset.sum_congr rfl fun e _ => ?_
            simp
    rw [hdc]
    exact Finset.sum_le_sum fun e _ => Nat.le_add_right _ _
  have hcompl_sum : (Finset.univ \ A₀).card * (D + 1) ≤ ∑ x : Fin N, d x := by
    calc (Finset.univ \ A₀).card * (D + 1)
        = ∑ _x ∈ Finset.univ \ A₀, (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ Finset.univ \ A₀, d x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hnot : ¬ d x ≤ D := fun hle =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          omega
      _ ≤ ∑ x : Fin N, d x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcompl_R : ((Finset.univ \ A₀).card : ℝ) * ((D : ℝ) + 1) ≤
      3 * (L : ℝ) * ρ' * (N : ℝ) := by
    have h1 : ((Finset.univ \ A₀).card : ℝ) * ((D : ℝ) + 1) ≤
        ((∑ e ∈ Mid, ((A e).card + (B e).card) : ℕ) : ℝ) := by
      exact_mod_cast hcompl_sum.trans hsum_d
    exact h1.trans hMid_wires
  have hcompl_lt : ((Finset.univ \ A₀).card : ℝ) < (N : ℝ) / 2 := by
    have h1 : ((Finset.univ \ A₀).card : ℝ) * ((D : ℝ) + 1) <
        ((N : ℝ) / 2) * ((D : ℝ) + 1) := by
      nlinarith [hHyp3, hNR_pos]
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have hpart : A₀.card + (Finset.univ \ A₀).card = N := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A₀)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hpartR : (A₀.card : ℝ) + ((Finset.univ \ A₀).card : ℝ) = (N : ℝ) := by
    exact_mod_cast hpart
  linarith

/-- Steps 4 & 5: Two-stage Bernoulli sampling lower bound on `E[|X| · |Y|]`. -/
private theorem expected_product_lower_bound {ι : Type*} [DecidableEq ι]
    {n k L D : ℕ} {ρ' p α : ℝ}
    (Small Mid : Finset ι) (A B : ι → Finset (Fin (2 ^ n)))
    (A₀ : Finset (Fin (2 ^ n)))
    (hA₀_deg : ∀ x ∈ A₀, (Mid.filter fun e => x ∈ A e).card ≤ D)
    (hA₀_card : ((2 ^ n : ℕ) : ℝ) / 2 ≤ (A₀.card : ℝ))
    (hSmall_le : ((∑ e ∈ Small, (A e).card * (B e).card : ℕ) : ℝ) ≤
      3 * ρ' * ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ k)
    (hMid_row_le : ∀ e ∈ Mid, (A e).card ≤ 2 ^ (k + L))
    (hk_exp : 2 * k + L ≤ 2 * (n / 3))
    (hHyp5 : 48 * ρ' * (1 + (D : ℝ)) * (2 : ℝ) ^ (2 * (n / 3)) ≤ (2 : ℝ) ^ n)
    (hp_def : p = 1 / (24 * ρ' * (2 : ℝ) ^ k))
    (hp_pos : 0 < p) (hα_pos : 0 < α) (hα_le_one : α ≤ 1) (hα_pow_D : α ^ D = p)
    (hρ_pos : 0 < ρ') :
    let M (x : Fin (2 ^ n)) : Finset ι := Mid.filter fun e => x ∈ A e
    let q (x : Fin (2 ^ n)) : ℝ := α ^ (D - (M x).card)
    let μZ (Z : Finset ι) : ℝ := bernoulliWeight Mid (fun _ => α) Z
    let μW (Wset : Finset (Fin (2 ^ n))) : ℝ := bernoulliWeight A₀ q Wset
    let X (Z : Finset ι) (Wset : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) :=
      Wset.filter fun x => M x ⊆ Z
    let Y (Z : Finset ι) (Wset : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun y => ∀ e ∈ Small, y ∈ B e → Disjoint (A e) (X Z Wset)
    ((2 ^ n : ℕ) : ℝ) ^ 2 / (64 * ρ' * (2 : ℝ) ^ k) ≤
      ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * ((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ) := by
  intro M q μZ μW X Y
  let N : ℕ := 2 ^ n
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNR_eq : (N : ℝ) = (2 : ℝ) ^ n := by simp [N]
  let T₁ : ℝ := (2 : ℝ) ^ k
  let T₂ : ℝ := (2 : ℝ) ^ (k + L)
  have hT₁_pos : 0 < T₁ := by positivity
  have hT₂_ge_one : 1 ≤ T₂ := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hq_bounds : ∀ x ∈ A₀, 0 ≤ q x ∧ q x ≤ 1 := fun _ _ =>
    ⟨pow_nonneg hα_pos.le _, pow_le_one₀ hα_pos.le hα_le_one⟩
  have hq_mul : ∀ x ∈ A₀, q x * α ^ (M x).card = p := fun x hx => by
    dsimp only [q]
    rw [← pow_add, Nat.sub_add_cancel (hA₀_deg x hx), hα_pow_D]
  have hμZ_nn : ∀ Z ∈ Mid.powerset, 0 ≤ μZ Z := fun Z hZ =>
    bernoulliWeight_nonneg (fun _ _ => ⟨hα_pos.le, hα_le_one⟩) (Finset.mem_powerset.mp hZ)
  have hμW_nn : ∀ Wset ∈ A₀.powerset, 0 ≤ μW Wset := fun Wset hW =>
    bernoulliWeight_nonneg hq_bounds (Finset.mem_powerset.mp hW)
  -- Marginal probability: Pr[x ∈ X] = p
  have hPr_single : ∀ x ∈ A₀,
      ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * (if x ∈ X Z Wset then (1 : ℝ) else 0) = p := by
    intro x hx
    have hfactor : ∀ Z ∈ Mid.powerset, ∀ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * (if x ∈ X Z Wset then (1 : ℝ) else 0) =
        (if M x ⊆ Z then μZ Z else 0) *
          (if ({x} : Finset (Fin N)) ⊆ Wset then μW Wset else 0) := by
      intro Z _ Wset _
      simp only [X, Finset.mem_filter, Finset.singleton_subset_iff]
      by_cases h1 : x ∈ Wset <;> by_cases h2 : M x ⊆ Z <;> simp [h1, h2]
    calc ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
          μZ Z * μW Wset * (if x ∈ X Z Wset then (1 : ℝ) else 0)
        = ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
          (if M x ⊆ Z then μZ Z else 0) *
            (if ({x} : Finset (Fin N)) ⊆ Wset then μW Wset else 0) :=
          Finset.sum_congr rfl fun Z hZ => Finset.sum_congr rfl fun Wset hW =>
            hfactor Z hZ Wset hW
      _ = (∑ Z ∈ Mid.powerset.filter (fun Z => M x ⊆ Z), μZ Z) *
          (∑ Wset ∈ A₀.powerset.filter (fun Wset => ({x} : Finset (Fin N)) ⊆ Wset),
            μW Wset) := by
          rw [← Finset.sum_mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
      _ = (∏ _e ∈ M x, α) * (∏ y ∈ ({x} : Finset (Fin N)), q y) := by
          rw [sum_bernoulliWeight_subset Mid (M x) (Finset.filter_subset _ _) _,
            sum_bernoulliWeight_subset A₀ {x} (Finset.singleton_subset_iff.mpr hx) q]
      _ = p := by
          rw [Finset.prod_const, Finset.prod_singleton, mul_comm]
          exact hq_mul x hx
  -- Pair probabilities
  let P2 (x x' : Fin N) : ℝ := ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
    μZ Z * μW Wset * (if x ∈ X Z Wset ∧ x' ∈ X Z Wset then (1 : ℝ) else 0)
  have hPr_pair_le : ∀ x ∈ A₀, ∀ x' ∈ A₀, P2 x x' ≤ p := by
    intro x _ x' hx'
    rw [← hPr_single x' hx']
    refine Finset.sum_le_sum fun Z hZ => Finset.sum_le_sum fun Wset hW => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμZ_nn Z hZ) (hμW_nn Wset hW))
    by_cases h1 : x ∈ X Z Wset <;> by_cases h2 : x' ∈ X Z Wset <;> simp [h1, h2]
  have hPr_pair_disj : ∀ x ∈ A₀, ∀ x' ∈ A₀, x ≠ x' → Disjoint (M x) (M x') →
      P2 x x' = p ^ 2 := by
    intro x hx x' hx' hne hdisj
    have hfactor : ∀ Z ∈ Mid.powerset, ∀ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * (if x ∈ X Z Wset ∧ x' ∈ X Z Wset then (1 : ℝ) else 0) =
        (if M x ∪ M x' ⊆ Z then μZ Z else 0) *
          (if ({x, x'} : Finset (Fin N)) ⊆ Wset then μW Wset else 0) := by
      intro Z _ Wset _
      simp only [X, Finset.mem_filter, Finset.union_subset_iff, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      by_cases h1 : x ∈ Wset <;> by_cases h2 : M x ⊆ Z <;>
        by_cases h3 : x' ∈ Wset <;> by_cases h4 : M x' ⊆ Z <;> simp [h1, h2, h3, h4]
    calc P2 x x'
        = ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
          (if M x ∪ M x' ⊆ Z then μZ Z else 0) *
            (if ({x, x'} : Finset (Fin N)) ⊆ Wset then μW Wset else 0) :=
          Finset.sum_congr rfl fun Z hZ => Finset.sum_congr rfl fun Wset hW =>
            hfactor Z hZ Wset hW
      _ = (∑ Z ∈ Mid.powerset.filter (fun Z => M x ∪ M x' ⊆ Z), μZ Z) *
          (∑ Wset ∈ A₀.powerset.filter (fun Wset => ({x, x'} : Finset (Fin N)) ⊆ Wset),
            μW Wset) := by
          rw [← Finset.sum_mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
      _ = (∏ _e ∈ M x ∪ M x', α) * (∏ y ∈ ({x, x'} : Finset (Fin N)), q y) := by
          rw [sum_bernoulliWeight_subset Mid (M x ∪ M x')
              (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) _,
            sum_bernoulliWeight_subset A₀ {x, x'}
              (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hx'⟩) q]
      _ = p ^ 2 := by
          rw [Finset.prod_const, Finset.card_union_of_disjoint hdisj, pow_add,
            Finset.prod_pair hne]
          have hqx := hq_mul x hx
          have hqx' := hq_mul x' hx'
          calc α ^ (M x).card * α ^ (M x').card * (q x * q x')
              = (q x * α ^ (M x).card) * (q x' * α ^ (M x').card) := by ring
            _ = p * p := by rw [hqx, hqx']
            _ = p ^ 2 := (sq p).symm
  -- Step 5: Expand E[|X| * |Y|] = p |A₀| N - badSum
  let E_XY : ℝ := ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
    μZ Z * μW Wset * ((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ)
  have hE_XY_eq : E_XY =
      p * (A₀.card : ℝ) * (N : ℝ) -
      ∑ x ∈ A₀, ∑ y : Fin N, ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0) := by
    have hcard_prod : ∀ Z ∈ Mid.powerset, ∀ Wset ∈ A₀.powerset,
        ((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ) =
        ∑ x ∈ A₀, ∑ y : Fin N,
          ((if x ∈ X Z Wset then (1 : ℝ) else 0) -
           (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0)) := by
      intro Z _ Wset hW
      have hXA₀ : X Z Wset ⊆ A₀ :=
        (Finset.filter_subset _ _).trans (Finset.mem_powerset.mp hW)
      have hXcard :
          ((X Z Wset).card : ℝ) = ∑ x ∈ A₀, if x ∈ X Z Wset then (1 : ℝ) else 0 := by
        have hfilt : A₀.filter (fun x => x ∈ X Z Wset) = X Z Wset := by
          ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hXA₀ h, h⟩⟩
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfilt]
      have hYcard :
          ((Y Z Wset).card : ℝ) = ∑ y : Fin N, if y ∈ Y Z Wset then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext y; simp
      rw [hXcard, hYcard, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : x ∈ X Z Wset <;> by_cases hy : y ∈ Y Z Wset <;> simp [hx, hy]
    have hswap4 : ∀ (f : Finset ι → Finset (Fin N) → Fin N → Fin N → ℝ),
        (∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset, ∑ x ∈ A₀, ∑ y : Fin N, f Z Wset x y) =
        ∑ x ∈ A₀, ∑ y : Fin N, ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset, f Z Wset x y := by
      intro f
      have hs1 : ∀ Z,
          (∑ Wset ∈ A₀.powerset, ∑ x ∈ A₀, ∑ y : Fin N, f Z Wset x y) =
          ∑ x ∈ A₀, ∑ y : Fin N, ∑ Wset ∈ A₀.powerset, f Z Wset x y := fun Z => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      simp_rw [hs1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    calc E_XY
        = (∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset, ∑ x ∈ A₀, ∑ _y : Fin N,
            μZ Z * μW Wset * (if x ∈ X Z Wset then (1 : ℝ) else 0)) -
          (∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset, ∑ x ∈ A₀, ∑ y : Fin N,
            μZ Z * μW Wset * (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0)) := by
          calc E_XY
              = ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset, ∑ x ∈ A₀, ∑ y : Fin N,
                  (μZ Z * μW Wset * (if x ∈ X Z Wset then (1 : ℝ) else 0) -
                   μZ Z * μW Wset * (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0)) := by
                refine Finset.sum_congr rfl fun Z hZ => Finset.sum_congr rfl fun Wset hW => ?_
                rw [mul_assoc, hcard_prod Z hZ Wset hW, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by ring
            _ = _ := by simp only [Finset.sum_sub_distrib]
      _ = (∑ x ∈ A₀, ∑ _y : Fin N, ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
            μZ Z * μW Wset * (if x ∈ X Z Wset then (1 : ℝ) else 0)) -
          (∑ x ∈ A₀, ∑ y : Fin N, ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
            μZ Z * μW Wset * (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0)) := by
          rw [hswap4 (fun Z Wset x _ => μZ Z * μW Wset * (if x ∈ X Z Wset then (1 : ℝ) else 0)),
            hswap4 (fun Z Wset x y =>
              μZ Z * μW Wset * (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0))]
      _ = _ := by
          congr 1
          calc ∑ x ∈ A₀, ∑ _y : Fin N, ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
                μZ Z * μW Wset * (if x ∈ X Z Wset then (1 : ℝ) else 0)
              = ∑ x ∈ A₀, ∑ _y : Fin N, p :=
                Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun _ _ => hPr_single x hx
            _ = p * (A₀.card : ℝ) * (N : ℝ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
  -- Bound the bad-pair sum
  let Sk_val : ℕ := ∑ e ∈ Small, (A e).card * (B e).card
  have hbad_bound :
      (∑ x ∈ A₀, ∑ y : Fin N, ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0)) ≤
      (Sk_val : ℝ) * ((A₀.card : ℝ) * p ^ 2 + (1 + (D : ℝ) * T₂) * p) := by
    have hpt : ∀ x ∈ A₀, ∀ y : Fin N, ∀ Z ∈ Mid.powerset, ∀ Wset ∈ A₀.powerset,
        (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0) ≤
        ∑ e ∈ Small.filter (fun e => y ∈ B e), ∑ x' ∈ A e ∩ A₀,
          (if x ∈ X Z Wset ∧ x' ∈ X Z Wset then (1 : ℝ) else 0) := by
      intro x _ y Z _ Wset hW
      by_cases hxy : x ∈ X Z Wset ∧ y ∉ Y Z Wset
      · have hlhs : (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0) = 1 := by
          simp [hxy]
        rw [hlhs]
        have hnotY : ¬ (∀ e ∈ Small, y ∈ B e → Disjoint (A e) (X Z Wset)) := fun hall =>
          hxy.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        push Not at hnotY
        obtain ⟨e, heS, hyB, hnotDisj⟩ := hnotY
        rw [Finset.not_disjoint_iff] at hnotDisj
        obtain ⟨x', hx'A, hx'X⟩ := hnotDisj
        have hx'A₀ : x' ∈ A₀ :=
          Finset.mem_powerset.mp hW (Finset.mem_filter.mp hx'X).1
        have h1 : (1 : ℝ) ≤ ∑ x'' ∈ A e ∩ A₀,
            (if x ∈ X Z Wset ∧ x'' ∈ X Z Wset then (1 : ℝ) else 0) := by
          have hterm : (if x ∈ X Z Wset ∧ x' ∈ X Z Wset then (1 : ℝ) else 0) = 1 := by
            simp only [hxy.1, hx'X, and_self, ite_true]
          calc (1 : ℝ)
              = (if x ∈ X Z Wset ∧ x' ∈ X Z Wset then (1 : ℝ) else 0) := hterm.symm
            _ ≤ ∑ x'' ∈ A e ∩ A₀,
                (if x ∈ X Z Wset ∧ x'' ∈ X Z Wset then (1 : ℝ) else 0) :=
              Finset.single_le_sum
                (f := fun x'' => if x ∈ X Z Wset ∧ x'' ∈ X Z Wset then (1 : ℝ) else 0)
                (fun x'' _ => by split_ifs <;> norm_num)
                (Finset.mem_inter.mpr ⟨hx'A, hx'A₀⟩)
        exact h1.trans (Finset.single_le_sum
          (f := fun e' => ∑ x'' ∈ A e' ∩ A₀,
            if x ∈ X Z Wset ∧ x'' ∈ X Z Wset then (1 : ℝ) else 0)
          (fun e' _ => Finset.sum_nonneg fun x'' _ => by split_ifs <;> norm_num)
          (Finset.mem_filter.mpr ⟨heS, hyB⟩))
      · have hlhs : (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0) = 0 := by
          simp only [hxy, ite_false]
        rw [hlhs]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> norm_num
    have hinner : ∀ x' ∈ A₀, ∑ x ∈ A₀, P2 x x' ≤
        (A₀.card : ℝ) * p ^ 2 + (1 + (D : ℝ) * T₂) * p := by
      intro x' hx'
      let Bad : Finset (Fin N) := insert x' ((M x').biUnion A)
      have hBad_card : (Bad.card : ℝ) ≤ 1 + (D : ℝ) * T₂ := by
        have hnat : Bad.card ≤ 1 + D * 2 ^ (k + L) := by
          calc Bad.card
              ≤ ((M x').biUnion A).card + 1 := Finset.card_insert_le _ _
            _ ≤ (∑ e ∈ M x', (A e).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
            _ ≤ (∑ _e ∈ M x', 2 ^ (k + L)) + 1 :=
                Nat.add_le_add_right (Finset.sum_le_sum fun e he =>
                  hMid_row_le e (Finset.mem_filter.mp he).1) 1
            _ = (M x').card * 2 ^ (k + L) + 1 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ D * 2 ^ (k + L) + 1 :=
                Nat.add_le_add_right (Nat.mul_le_mul_right _ (hA₀_deg x' hx')) 1
            _ = 1 + D * 2 ^ (k + L) := by ring
        dsimp only [T₂]
        exact_mod_cast hnat
      rw [← Finset.sum_filter_add_sum_filter_not A₀ (fun x => x ∈ Bad)]
      have h1 : ∑ x ∈ A₀.filter (fun x => x ∈ Bad), P2 x x' ≤ (1 + (D : ℝ) * T₂) * p := by
        calc _ ≤ ∑ _x ∈ A₀.filter (fun x => x ∈ Bad), p :=
              Finset.sum_le_sum fun x hx => hPr_pair_le x (Finset.mem_filter.mp hx).1 x' hx'
          _ = ((A₀.filter (fun x => x ∈ Bad)).card : ℝ) * p := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Bad.card : ℝ) * p := by
              have hsub : A₀.filter (fun x => x ∈ Bad) ⊆ Bad := fun x hx =>
                (Finset.mem_filter.mp hx).2
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast Finset.card_le_card hsub) hp_pos.le
          _ ≤ (1 + (D : ℝ) * T₂) * p := mul_le_mul_of_nonneg_right hBad_card hp_pos.le
      have h2 : ∑ x ∈ A₀.filter (fun x => x ∉ Bad), P2 x x' ≤ (A₀.card : ℝ) * p ^ 2 := by
        calc _ = ∑ _x ∈ A₀.filter (fun x => x ∉ Bad), p ^ 2 := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxA₀ : x ∈ A₀ := (Finset.mem_filter.mp hx).1
              have hxBad : x ∉ Bad := (Finset.mem_filter.mp hx).2
              have hne : x ≠ x' := fun h => hxBad (h ▸ Finset.mem_insert_self x' _)
              have hdisj : Disjoint (M x) (M x') := by
                rw [Finset.disjoint_left]
                intro e he₁ he₂
                exact hxBad (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                  ⟨e, he₂, (Finset.mem_filter.mp he₁).2⟩))
              exact hPr_pair_disj x hxA₀ x' hx' hne hdisj
          _ = ((A₀.filter (fun x => x ∉ Bad)).card : ℝ) * p ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (A₀.card : ℝ) * p ^ 2 :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast Finset.card_filter_le A₀ _) (sq_nonneg p)
      linarith
    have hstep1 :
        (∑ x ∈ A₀, ∑ y : Fin N, ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
          μZ Z * μW Wset * (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0)) ≤
        ∑ x ∈ A₀, ∑ y : Fin N, ∑ e ∈ Small.filter (fun e => y ∈ B e), ∑ x' ∈ A e ∩ A₀,
          P2 x x' := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y _ => ?_
      calc ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
            μZ Z * μW Wset * (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0)
          ≤ ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
            μZ Z * μW Wset * ∑ e ∈ Small.filter (fun e => y ∈ B e), ∑ x' ∈ A e ∩ A₀,
              (if x ∈ X Z Wset ∧ x' ∈ X Z Wset then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun Z hZ => Finset.sum_le_sum fun Wset hW =>
              mul_le_mul_of_nonneg_left (hpt x hx y Z hZ Wset hW)
                (mul_nonneg (hμZ_nn Z hZ) (hμW_nn Wset hW))
        _ = ∑ e ∈ Small.filter (fun e => y ∈ B e), ∑ x' ∈ A e ∩ A₀, P2 x x' := by
            simp_rw [Finset.mul_sum]
            have hswapW : ∀ Z,
                (∑ Wset ∈ A₀.powerset, ∑ e ∈ Small.filter (fun e => y ∈ B e),
                  ∑ x' ∈ A e ∩ A₀,
                    μZ Z * μW Wset *
                      (if x ∈ X Z Wset ∧ x' ∈ X Z Wset then (1 : ℝ) else 0)) =
                ∑ e ∈ Small.filter (fun e => y ∈ B e), ∑ x' ∈ A e ∩ A₀,
                  ∑ Wset ∈ A₀.powerset,
                    μZ Z * μW Wset *
                      (if x ∈ X Z Wset ∧ x' ∈ X Z Wset then (1 : ℝ) else 0) :=
              fun Z => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
            simp_rw [hswapW]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
    have hstep2 :
        (∑ x ∈ A₀, ∑ y : Fin N, ∑ e ∈ Small.filter (fun e => y ∈ B e), ∑ x' ∈ A e ∩ A₀,
          P2 x x') =
        ∑ e ∈ Small, ((B e).card : ℝ) * ∑ x' ∈ A e ∩ A₀, ∑ x ∈ A₀, P2 x x' := by
      have h1 : ∀ x,
          (∑ y : Fin N, ∑ e ∈ Small.filter (fun e => y ∈ B e), ∑ x' ∈ A e ∩ A₀, P2 x x') =
          ∑ e ∈ Small, ((B e).card : ℝ) * ∑ x' ∈ A e ∩ A₀, P2 x x' := fun x => by
        calc ∑ y : Fin N, ∑ e ∈ Small.filter (fun e => y ∈ B e), ∑ x' ∈ A e ∩ A₀, P2 x x'
            = ∑ y : Fin N, ∑ e ∈ Small,
                if y ∈ B e then ∑ x' ∈ A e ∩ A₀, P2 x x' else 0 :=
              Finset.sum_congr rfl fun y _ => Finset.sum_filter _ _
          _ = ∑ e ∈ Small, ∑ y : Fin N,
                if y ∈ B e then ∑ x' ∈ A e ∩ A₀, P2 x x' else 0 := Finset.sum_comm
          _ = ∑ e ∈ Small, ((B e).card : ℝ) * ∑ x' ∈ A e ∩ A₀, P2 x x' := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              congr 3; ext y; simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    refine hstep1.trans ?_
    rw [hstep2]
    calc ∑ e ∈ Small, ((B e).card : ℝ) * ∑ x' ∈ A e ∩ A₀, ∑ x ∈ A₀, P2 x x'
        ≤ ∑ e ∈ Small, ((B e).card : ℝ) * ∑ _x' ∈ A e ∩ A₀,
            ((A₀.card : ℝ) * p ^ 2 + (1 + (D : ℝ) * T₂) * p) := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum fun x' hx' => hinner x' (Finset.mem_inter.mp hx').2
      _ ≤ ∑ e ∈ Small, ((B e).card : ℝ) *
            (((A e).card : ℝ) * ((A₀.card : ℝ) * p ^ 2 + (1 + (D : ℝ) * T₂) * p)) := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      _ = (Sk_val : ℝ) * ((A₀.card : ℝ) * p ^ 2 + (1 + (D : ℝ) * T₂) * p) := by
          dsimp only [Sk_val]
          rw [Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          push_cast; ring
  have hterm1 : (Sk_val : ℝ) * ((A₀.card : ℝ) * p ^ 2) ≤ p * (A₀.card : ℝ) * ((N : ℝ) / 8) := by
    have hSp : (Sk_val : ℝ) * p ≤ (N : ℝ) / 8 := by
      rw [hp_def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [hSmall_le]
    calc (Sk_val : ℝ) * ((A₀.card : ℝ) * p ^ 2)
        = (p * (A₀.card : ℝ)) * ((Sk_val : ℝ) * p) := by ring
      _ ≤ (p * (A₀.card : ℝ)) * ((N : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left hSp (by positivity)
  have hterm2 :
      (Sk_val : ℝ) * ((1 + (D : ℝ) * T₂) * p) ≤ p * (A₀.card : ℝ) * ((N : ℝ) / 8) := by
    have h1DT₂ : 1 + (D : ℝ) * T₂ ≤ (1 + (D : ℝ)) * T₂ := by nlinarith [hT₂_ge_one]
    have hpow_le : T₁ * T₂ ≤ (2 : ℝ) ^ (2 * (n / 3)) := by
      dsimp only [T₁, T₂]
      rw [← pow_add, show k + (k + L) = 2 * k + L by omega]
      exact pow_le_pow_right₀ (by norm_num) hk_exp
    have hS_bound : (Sk_val : ℝ) * (1 + (D : ℝ) * T₂) ≤ (N : ℝ) * ((N : ℝ) / 16) := by
      calc (Sk_val : ℝ) * (1 + (D : ℝ) * T₂)
          ≤ (3 * ρ' * (N : ℝ) * T₁) * ((1 + (D : ℝ)) * T₂) :=
            mul_le_mul hSmall_le h1DT₂ (by positivity) (by positivity)
        _ = (N : ℝ) * (3 * ρ' * (1 + (D : ℝ)) * (T₁ * T₂)) := by ring
        _ ≤ (N : ℝ) * (3 * ρ' * (1 + (D : ℝ)) * (2 : ℝ) ^ (2 * (n / 3))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hNR_pos.le
        _ ≤ (N : ℝ) * ((N : ℝ) / 16) := by
            refine mul_le_mul_of_nonneg_left ?_ hNR_pos.le
            rw [hNR_eq]; linarith [hHyp5]
    have hNN : (N : ℝ) * ((N : ℝ) / 16) ≤ (A₀.card : ℝ) * ((N : ℝ) / 8) := by
      nlinarith [hA₀_card, hNR_pos]
    calc (Sk_val : ℝ) * ((1 + (D : ℝ) * T₂) * p)
        = p * ((Sk_val : ℝ) * (1 + (D : ℝ) * T₂)) := by ring
      _ ≤ p * ((A₀.card : ℝ) * ((N : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left (hS_bound.trans hNN) hp_pos.le
      _ = p * (A₀.card : ℝ) * ((N : ℝ) / 8) := by ring
  have h1 : p * (A₀.card : ℝ) * (3 * (N : ℝ) / 4) ≤ E_XY := by
    rw [hE_XY_eq]; linarith [hbad_bound, hterm1, hterm2]
  have h2 : (3 / 8 : ℝ) * p * (N : ℝ) ^ 2 ≤ p * (A₀.card : ℝ) * (3 * (N : ℝ) / 4) := by
    calc (3 / 8 : ℝ) * p * (N : ℝ) ^ 2
        = p * ((N : ℝ) / 2) * (3 * (N : ℝ) / 4) := by ring
      _ ≤ p * (A₀.card : ℝ) * (3 * (N : ℝ) / 4) := by gcongr
  have h3 : (N : ℝ) ^ 2 / (64 * ρ' * T₁) = (3 / 8 : ℝ) * p * (N : ℝ) ^ 2 := by
    rw [hp_def]; field_simp [hρ_pos.ne', hT₁_pos.ne']; ring
  linarith

/-- Step 6: Pointwise Hadamard submatrix rank bound averaged over `(Z, W)`. -/
private theorem expected_product_upper_bound {ι : Type*} [DecidableEq ι]
    {N : ℕ} {α : ℝ}
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHadamard)
    (I Small Mid Large : Finset ι)
    (rowVec colVec : ι → Fin N → ℝ)
    (hH_eq : ∀ i j, H i j = ∑ e ∈ I, rowVec e i * colVec e j)
    (hpartI : I = Small ∪ (Mid ∪ Large))
    (hd1 : Disjoint Small (Mid ∪ Large)) (hd2 : Disjoint Mid Large)
    (A₀ : Finset (Fin N)) (q : Fin N → ℝ)
    (hα_pos : 0 ≤ α) (hα_le_one : α ≤ 1)
    (hq_bounds : ∀ x ∈ A₀, 0 ≤ q x ∧ q x ≤ 1) :
    let A (e : ι) : Finset (Fin N) := Finset.univ.filter fun i => rowVec e i ≠ 0
    let B (e : ι) : Finset (Fin N) := Finset.univ.filter fun j => colVec e j ≠ 0
    let M (x : Fin N) : Finset ι := Mid.filter fun e => x ∈ A e
    let μZ (Z : Finset ι) : ℝ := bernoulliWeight Mid (fun _ => α) Z
    let μW (Wset : Finset (Fin N)) : ℝ := bernoulliWeight A₀ q Wset
    let X (Z : Finset ι) (Wset : Finset (Fin N)) : Finset (Fin N) :=
      Wset.filter fun x => M x ⊆ Z
    let Y (Z : Finset ι) (Wset : Finset (Fin N)) : Finset (Fin N) :=
      Finset.univ.filter fun y => ∀ e ∈ Small, y ∈ B e → Disjoint (A e) (X Z Wset)
    ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * ((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ) ≤
      (N : ℝ) * ((Large.card : ℝ) + α * (Mid.card : ℝ)) := by
  intro A B M μZ μW X Y
  have hμZ_nn : ∀ Z ∈ Mid.powerset, 0 ≤ μZ Z := fun Z hZ =>
    bernoulliWeight_nonneg (fun _ _ => ⟨hα_pos, hα_le_one⟩) (Finset.mem_powerset.mp hZ)
  have hμW_nn : ∀ Wset ∈ A₀.powerset, 0 ≤ μW Wset := fun Wset hW =>
    bernoulliWeight_nonneg hq_bounds (Finset.mem_powerset.mp hW)
  have hpt_rank : ∀ Z ∈ Mid.powerset, ∀ Wset ∈ A₀.powerset,
      ((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ) ≤
        (N : ℝ) * ((Large.card : ℝ) + (Z.card : ℝ)) := by
    intro Z hZ Wset _
    have hZMid : Z ⊆ Mid := Finset.mem_powerset.mp hZ
    let Msub : Matrix (X Z Wset) (Y Z Wset) ℝ := H.submatrix Subtype.val Subtype.val
    let R_e (e : ι) : Matrix (X Z Wset) (Y Z Wset) ℝ :=
      Matrix.of fun i j => rowVec e i.val * colVec e j.val
    have hMsub_eq : Msub = (∑ e ∈ Large, R_e e) + (∑ e ∈ Z, R_e e) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Msub, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply, R_e,
        Matrix.of_apply, hH_eq i j]
      rw [hpartI, Finset.sum_union hd1, Finset.sum_union hd2]
      have hSmall_zero : ∑ e ∈ Small, rowVec e i * colVec e j = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        by_cases hjB : j ∈ B e
        · have hdisj := (Finset.mem_filter.mp hj).2 e he hjB
          have hiA : i ∉ A e := Finset.disjoint_right.mp hdisj hi
          have h0 : rowVec e i = 0 := by
            by_contra hne
            exact hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          rw [h0, zero_mul]
        · have h0 : colVec e j = 0 := by
            by_contra hne
            exact hjB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          rw [h0, mul_zero]
      have hMid_eq_Z : ∑ e ∈ Mid, rowVec e i * colVec e j =
          ∑ e ∈ Z, rowVec e i * colVec e j := by
        symm
        refine Finset.sum_subset hZMid fun e heM heZ => ?_
        have hMxZ : M i ⊆ Z := (Finset.mem_filter.mp hi).2
        have hiA : i ∉ A e := fun h => heZ (hMxZ (Finset.mem_filter.mpr ⟨heM, h⟩))
        have h0 : rowVec e i = 0 := by
          by_contra hne
          exact hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [h0, zero_mul]
      rw [hSmall_zero, zero_add, hMid_eq_Z, add_comm]
    have hrank_le : Msub.rank ≤ Large.card + Z.card := by
      rw [hMsub_eq]
      refine (Matrix.rank_add_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine (Matrix.rank_finset_sum_le _ _).trans ?_
        calc ∑ e ∈ Large, (R_e e).rank
            ≤ ∑ _e ∈ Large, 1 := Finset.sum_le_sum fun e _ =>
              Matrix.rank_outer_le_one (fun i : X Z Wset => rowVec e i.val)
                (fun j : Y Z Wset => colVec e j.val)
          _ = Large.card := by simp
      · refine (Matrix.rank_finset_sum_le _ _).trans ?_
        calc ∑ e ∈ Z, (R_e e).rank
            ≤ ∑ _e ∈ Z, 1 := Finset.sum_le_sum fun e _ =>
              Matrix.rank_outer_le_one (fun i : X Z Wset => rowVec e i.val)
                (fun j : Y Z Wset => colVec e j.val)
          _ = Z.card := by simp
    have hHad := hH.card_mul_le_rank_submatrix
      (f := (Subtype.val : X Z Wset → Fin N))
      (g := (Subtype.val : Y Z Wset → Fin N))
      Subtype.val_injective Subtype.val_injective
    simp only [Fintype.card_coe, Fintype.card_fin] at hHad
    have hnat : (X Z Wset).card * (Y Z Wset).card ≤ N * (Large.card + Z.card) :=
      hHad.trans (Nat.mul_le_mul_left N hrank_le)
    exact_mod_cast hnat
  calc ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * ((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ)
      = ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
          (μZ Z * μW Wset) * (((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
          (μZ Z * μW Wset) * ((N : ℝ) * ((Large.card : ℝ) + (Z.card : ℝ))) :=
        Finset.sum_le_sum fun Z hZ => Finset.sum_le_sum fun Wset hW =>
          mul_le_mul_of_nonneg_left (hpt_rank Z hZ Wset hW)
            (mul_nonneg (hμZ_nn Z hZ) (hμW_nn Wset hW))
    _ = (N : ℝ) * ((∑ Z ∈ Mid.powerset, μZ Z * ((Large.card : ℝ) + (Z.card : ℝ))) *
          (∑ Wset ∈ A₀.powerset, μW Wset)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Wset _ => by ring
    _ = (N : ℝ) * ((Large.card : ℝ) * (∑ Z ∈ Mid.powerset, μZ Z) +
          ∑ Z ∈ Mid.powerset, μZ Z * (Z.card : ℝ)) := by
        rw [sum_bernoulliWeight A₀ q, mul_one]
        congr 1
        simp only [mul_add, Finset.sum_add_distrib, mul_comm _ (Large.card : ℝ)]
        rw [← Finset.mul_sum]
    _ = (N : ℝ) * ((Large.card : ℝ) + α * (Mid.card : ℝ)) := by
        rw [sum_bernoulliWeight Mid _, mul_one,
          sum_bernoulliWeight_mul_card Mid (fun _ => α)]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Core Block-Sampling Bound.** No `2 ^ n × 2 ^ n` real Hadamard matrix `H` admits a finite
nonzero-filtered rank-1 decomposition of wire count `W ≤ ρ' * 2 ^ n * K` under the six parameter
hypotheses (with `n / 6 + L ≤ n / 3`). -/
theorem core_block_sampling_contradiction {ι : Type*}
    {n L D : ℕ} {ρ' : ℝ}
    {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ} (hH : H.IsHadamard)
    (I : Finset ι) (rowVec colVec : ι → Fin (2 ^ n) → ℝ)
    (hA_ne : ∀ e ∈ I, (Finset.univ.filter fun i => rowVec e i ≠ 0).Nonempty)
    (hH_eq : ∀ i j, H i j = ∑ e ∈ I, rowVec e i * colVec e j)
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hρ : 1 ≤ ρ')
    (hHyp1 : n / 6 + L ≤ n / 3)
    (hHyp2 : ((∑ e ∈ I, ((Finset.univ.filter fun i => rowVec e i ≠ 0).card +
                         (Finset.univ.filter fun j => colVec e j ≠ 0).card) : ℕ) : ℝ) ≤
      ρ' * ((2 ^ n : ℕ) : ℝ) * (((n / 3 - L) - n / 6 + 1 : ℕ) : ℝ))
    (hHyp3 : 6 * (L : ℝ) * ρ' < (D : ℝ) + 1)
    (hHyp4 : 768 * ρ' ^ 2 ≤ (2 : ℝ) ^ L)
    (hHyp5 : 48 * ρ' * (1 + (D : ℝ)) * (2 : ℝ) ^ (2 * (n / 3)) ≤ (2 : ℝ) ^ n)
    (hHyp6 : (384 * (L : ℝ) * ρ' ^ 2) ^ D < 24 * ρ' * (2 : ℝ) ^ (n / 6)) :
    False := by
  classical
  let N : ℕ := 2 ^ n
  have hN_pos : 0 < N := pow_pos (by norm_num) n
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hρ_pos : (0 : ℝ) < ρ' := by linarith
  let A (e : ι) : Finset (Fin N) := Finset.univ.filter fun i => rowVec e i ≠ 0
  let B (e : ι) : Finset (Fin N) := Finset.univ.filter fun j => colVec e j ≠ 0
  obtain ⟨k, Small, Mid, Large, hk_lo, hk_hi, hpartI, hd1, hd2,
      hLarge_le, hSmall_le, hMid_wires, hMid_card_le, hMid_row_le⟩ :=
    exists_good_scale_partition I A B hA_ne hL hHyp1 hHyp2
  let M (x : Fin N) : Finset ι := Mid.filter fun e => x ∈ A e
  let A₀ : Finset (Fin N) := Finset.univ.filter fun x : Fin N => (M x).card ≤ D
  have hA₀_card : (N : ℝ) / 2 ≤ (A₀.card : ℝ) :=
    row_degree_pruning Mid A B hN_pos hMid_wires hHyp3
  let T₁ : ℝ := (2 : ℝ) ^ k
  let T₂ : ℝ := (2 : ℝ) ^ (k + L)
  have hT₁_pos : 0 < T₁ := by positivity
  have hT₂_pos : 0 < T₂ := by positivity
  have hT₁_ge_one : 1 ≤ T₁ := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  let p : ℝ := 1 / (24 * ρ' * T₁)
  have hp_pos : 0 < p := by positivity
  have hp_lt_one : p < 1 := by
    dsimp only [p]; rw [div_lt_one (by positivity)]; nlinarith [hρ, hT₁_ge_one]
  let α : ℝ := p ^ (1 / (D : ℝ))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hp_pos _
  have hα_lt_one : α < 1 := Real.rpow_lt_one hp_pos.le hp_lt_one (by positivity)
  have hα_pow_D : α ^ D = p := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, one_div_mul_cancel hD_pos.ne',
      Real.rpow_one]
  let q (x : Fin N) : ℝ := α ^ (D - (M x).card)
  have hq_bounds : ∀ x ∈ A₀, 0 ≤ q x ∧ q x ≤ 1 := fun _ _ =>
    ⟨pow_nonneg hα_pos.le _, pow_le_one₀ hα_pos.le hα_lt_one.le⟩
  have hk_exp : 2 * k + L ≤ 2 * (n / 3) := by omega
  have hE_LB := expected_product_lower_bound Small Mid A B A₀
    (fun x hx => (Finset.mem_filter.mp hx).2) hA₀_card hSmall_le hMid_row_le hk_exp hHyp5
    rfl hp_pos hα_pos hα_lt_one.le hα_pow_D hρ_pos
  have hE_UB := expected_product_upper_bound hH I Small Mid Large rowVec colVec hH_eq
    hpartI hd1 hd2 A₀ q hα_pos.le hα_lt_one.le hq_bounds
  -- Step 7: Combine LB and UB to contradict Hyp 6
  have hcomb : (N : ℝ) / (64 * ρ' * T₁) ≤ (Large.card : ℝ) + α * (Mid.card : ℝ) := by
    have hle : (N : ℝ) * ((N : ℝ) / (64 * ρ' * T₁)) ≤
        (N : ℝ) * ((Large.card : ℝ) + α * (Mid.card : ℝ)) := by
      have h1 : (N : ℝ) * ((N : ℝ) / (64 * ρ' * T₁)) = (N : ℝ) ^ 2 / (64 * ρ' * T₁) := by ring
      rw [h1]
      exact hE_LB.trans hE_UB
    exact le_of_mul_le_mul_left hle hNR_pos
  have hLarge_div : (Large.card : ℝ) ≤ (6 * ρ' / (2 : ℝ) ^ L) * ((N : ℝ) / T₁) := by
    have hT₂_eq : T₂ = (2 : ℝ) ^ L * T₁ := by
      dsimp only [T₁, T₂]; rw [pow_add, mul_comm]
    rw [show (6 * ρ' / (2 : ℝ) ^ L) * ((N : ℝ) / T₁) = (6 * ρ' * (N : ℝ)) / T₂ by
      rw [hT₂_eq]; field_simp [hT₁_pos.ne']]
    rw [le_div_iff₀ hT₂_pos, mul_comm]
    exact hLarge_le
  have hMid_div : (Mid.card : ℝ) ≤ 3 * (L : ℝ) * ρ' * ((N : ℝ) / T₁) := by
    rw [show 3 * (L : ℝ) * ρ' * ((N : ℝ) / T₁) = (3 * (L : ℝ) * ρ' * (N : ℝ)) / T₁ by ring]
    rw [le_div_iff₀ hT₁_pos]
    exact hMid_card_le
  have hstep7a : 1 / (64 * ρ') ≤ 6 * ρ' / (2 : ℝ) ^ L + 3 * (L : ℝ) * ρ' * α := by
    have hNT₁ : 0 < (N : ℝ) / T₁ := div_pos hNR_pos hT₁_pos
    have hmul : (1 / (64 * ρ')) * ((N : ℝ) / T₁) ≤
        (6 * ρ' / (2 : ℝ) ^ L + 3 * (L : ℝ) * ρ' * α) * ((N : ℝ) / T₁) := by
      calc (1 / (64 * ρ')) * ((N : ℝ) / T₁)
          = (N : ℝ) / (64 * ρ' * T₁) := by field_simp [hρ_pos.ne', hT₁_pos.ne']
        _ ≤ (Large.card : ℝ) + α * (Mid.card : ℝ) := hcomb
        _ ≤ (6 * ρ' / (2 : ℝ) ^ L) * ((N : ℝ) / T₁) +
              α * (3 * (L : ℝ) * ρ' * ((N : ℝ) / T₁)) :=
            add_le_add hLarge_div (mul_le_mul_of_nonneg_left hMid_div hα_pos.le)
        _ = (6 * ρ' / (2 : ℝ) ^ L + 3 * (L : ℝ) * ρ' * α) * ((N : ℝ) / T₁) := by ring
    exact le_of_mul_le_mul_right hmul hNT₁
  have h6L : 6 * ρ' / (2 : ℝ) ^ L ≤ 1 / (128 * ρ') := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hHyp4]
  have hα_lb : 1 / (384 * (L : ℝ) * ρ' ^ 2) ≤ α := by
    have h1 : 1 / (128 * ρ') ≤ 3 * (L : ℝ) * ρ' * α := by
      have hdiff : 1 / (64 * ρ') - 1 / (128 * ρ') = 1 / (128 * ρ') := by
        field_simp [hρ_pos.ne']; ring
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h2 : (1 / (128 * ρ')) * (128 * ρ') ≤ (3 * (L : ℝ) * ρ' * α) * (128 * ρ') :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [one_div_mul_cancel (by positivity)] at h2
    linarith
  have hpowD : (1 / (384 * (L : ℝ) * ρ' ^ 2)) ^ D ≤ p := by
    rw [← hα_pow_D]
    exact pow_le_pow_left₀ (by positivity) hα_lb D
  have hfinal : 24 * ρ' * T₁ ≤ (384 * (L : ℝ) * ρ' ^ 2) ^ D := by
    rw [one_div_pow] at hpowD
    dsimp only [p] at hpowD
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hpowD
    linarith
  have hkmin_le_T₁ : (2 : ℝ) ^ (n / 6) ≤ T₁ :=
    pow_le_pow_right₀ (by norm_num) hk_lo
  have hcontra : 24 * ρ' * (2 : ℝ) ^ (n / 6) ≤ (384 * (L : ℝ) * ρ' ^ 2) ^ D :=
    (mul_le_mul_of_nonneg_left hkmin_le_T₁ (by positivity)).trans hfinal
  linarith [hHyp6, hcontra]

end Matrix

end
