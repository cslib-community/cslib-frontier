/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matroid.Greedy
public import CslibFrontier.Algorithms.Lean.Matroid.Intersection.Konig
public import CslibFrontier.Probability.OptimalStopping.Secretary
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Combinatorics.Matroid.Rank.ENat
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matroid secretary problems: threshold-price and partition algorithms

In the **matroid secretary problem** ([BabaioffImmorlicaKleinberg2007], Section 2), elements of a
finite matroid `M : Matroid α` with nonnegative weights `w : α → ℝ` arrive in uniformly random
order `σ : Fin (Fintype.card α) ≃ α`. Upon each arrival the algorithm makes an irrevocable
accept/reject decision maintaining matroid independence (`M.Indep`), seeking to maximize the total
weight of selected elements relative to an offline maximum-weight independent set.

## Main definitions

* `Cslib.Probability.OptimalStopping.MatroidSecretary.sampleSet`,
  `.postSampleList`: the first `s` elements observed during sampling and the remaining arrival
  stream.
* `Cslib.Probability.OptimalStopping.MatroidSecretary.sampleMax`: maximum weight of a sample
  (`0` on empty samples).
* `Cslib.Probability.OptimalStopping.MatroidSecretary.partitionSelect`,
  `.partitionSecretaryPMF`, `.expectedPartitionSecretary`: independent per-block execution of
  the optimal classical secretary cutoff rule on a unit-capacity partition matroid
  ([BabaioffImmorlicaKleinberg2007], Section 6).
* `Cslib.Probability.OptimalStopping.MatroidSecretary.thresholdPriceRun`,
  `.thresholdPricePMF`, `.expectedThresholdPrice`: the **Threshold Price Algorithm** of
  [BabaioffImmorlicaKleinberg2007], Section 3.2 (filtering `0`-weight items as in Section 6 so
  `0`-weight ties cannot block the maximum element).

## Main results

* `Cslib.Probability.OptimalStopping.MatroidSecretary.card_filter_mem_sample_not_mem_sample`,
  `.one_fourth_le_prob_split`: exact count `s * (n - s) * (n - 2)!` and `≥ 1/4` half-sampling
  split probability for any two distinct elements.
* `Cslib.Probability.OptimalStopping.MatroidSecretary.exp_neg_one_le_successProb_optimalCutoff`:
  for all `n ≥ 1`, `Secretary.successProb (cutoffRule (optimalCutoff n)) n` decreases monotonically
  to `exp (-1)` and hence is at least `exp (-1)`.
* `Cslib.Probability.OptimalStopping.MatroidSecretary.partitionSelect_indep`,
  `.exp_neg_one_mul_sum_le_expectedPartitionSecretary`: `partitionSelect` always produces an
  independent set in `unitPartitionMatroid part` and achieves expected weight at least
  `(1 / e) · w(I)` for every independent set `I` ([BabaioffImmorlicaKleinberg2007], Section 6).
* `Cslib.Probability.OptimalStopping.MatroidSecretary.thresholdPriceRun_indep`,
  `.sum_le_mul_expectedThresholdPrice`, `.sum_le_sixtyFour_clog_mul_expectedThresholdPrice`:
  **Theorem 3.2** of [BabaioffImmorlicaKleinberg2007] (Section 3.2): on well-behaved nonnegative
  weights (`w x = w y → w x = 0` for `x ≠ y`) over a loopless finite matroid (`∀ x, M.Indep {x}`)
  of size `n ≥ 2` and rank `k = M.eRank.toNat`, `Threshold Price` outputs an independent set with
  expected weight at least `OPT / (32 * (⌈log₂ k⌉ + 1))` (and `OPT / (64 * ⌈log₂ k⌉)` for
  `k ≥ 2`). BIK07 states `32 ⌈log₂ k⌉` by writing `1 / log k` for the probability of picking an
  exponent in `{0, …, ⌈log₂ k⌉}`; keeping the exact uniform count `⌈log₂ k⌉ + 1` covers `k = 1`
  as well (`1/32` of `OPT`). Requiring `2 ≤ Fintype.card α` is sharp because `s = ⌈n/2⌉ = 1`
  leaves an empty suffix when `n = 1`.

## References

* [M. Babaioff, N. Immorlica, and R. Kleinberg, *Matroids, Secretary Problems, and Online
  Mechanisms*][BabaioffImmorlicaKleinberg2007], Sections 2, 3.2, and 6
* [E. B. Dynkin, *The optimum choice of the instant for stopping a Markov process*][Dynkin1963]
-/

public section

namespace Cslib.Probability.OptimalStopping.MatroidSecretary

open Cslib.Algorithms.Lean.Matroid
open Cslib.Probability.OptimalStopping
open Cslib.Probability.PMF
open scoped ENNReal

/-- Every finite type admits an arrival order `Fin (Fintype.card α) ≃ α`. Scoped because both
`Nonempty` and `Equiv` are core/Mathlib declarations. -/
scoped instance instNonemptyPermCard (α : Type*) [Fintype α] :
    Nonempty (Fin (Fintype.card α) ≃ α) :=
  ⟨(Fintype.equivFin α).symm⟩

/-! ### Sampling splits under uniform arrival orders -/

section Sampling

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The sample set consisting of the first `s` elements in the arrival order `σ`. -/
@[expose] def sampleSet (σ : Fin (Fintype.card α) ≃ α) (s : ℕ) : Finset α :=
  (Finset.univ.filter fun t : Fin (Fintype.card α) => t.val < s).image σ

/-- The post-sample arrival sequence (elements arriving at times `s, …, n - 1` in order). -/
@[expose] def postSampleList (σ : Fin (Fintype.card α) ≃ α) (s : ℕ) : List α :=
  ((List.finRange (Fintype.card α)).drop s).map σ

@[simp]
theorem mem_sampleSet_iff (σ : Fin (Fintype.card α) ≃ α) (s : ℕ) (x : α) :
    x ∈ sampleSet σ s ↔ (σ.symm x).val < s := by
  simp only [sampleSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨t, ht, rfl⟩; simpa using ht, fun h => ⟨σ.symm x, h, by simp⟩⟩

omit [DecidableEq α] in
@[simp]
theorem mem_postSampleList_iff (σ : Fin (Fintype.card α) ≃ α) (s : ℕ) (x : α) :
    x ∈ postSampleList σ s ↔ s ≤ (σ.symm x).val := by
  simp only [postSampleList, List.mem_map, List.mem_drop_iff_getElem, List.length_finRange,
    List.getElem_finRange]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    simp only [Equiv.symm_apply_apply, Fin.val_cast]; omega
  · intro h
    refine ⟨σ.symm x, ⟨(σ.symm x).val - s, by omega, ?_⟩, by simp⟩
    ext; simp only [Fin.val_cast]; omega

theorem mem_postSampleList_iff_notMem_sampleSet (σ : Fin (Fintype.card α) ≃ α) (s : ℕ) (x : α) :
    x ∈ postSampleList σ s ↔ x ∉ sampleSet σ s := by
  rw [mem_postSampleList_iff, mem_sampleSet_iff, not_lt]

omit [DecidableEq α] in
theorem postSampleList_nodup (σ : Fin (Fintype.card α) ≃ α) (s : ℕ) :
    (postSampleList σ s).Nodup :=
  List.Nodup.map σ.injective ((List.nodup_finRange _).drop)

theorem sampleSet_nonempty {σ : Fin (Fintype.card α) ≃ α} {s : ℕ}
    (hs : 1 ≤ s) (hn : 1 ≤ Fintype.card α) : (sampleSet σ s).Nonempty :=
  ⟨σ ⟨0, hn⟩, (mem_sampleSet_iff σ s (σ ⟨0, hn⟩)).mpr (by simp; omega)⟩

private theorem card_filter_perm_eq_two {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {p q : Fin n} (hpq : p ≠ q) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => τ i = p ∧ τ j = q).card =
      Nat.factorial (n - 2) := by
  let U : Finset (Fin n) := {i, j}
  let f : Fin n → Fin n := fun x => if x = i then p else q
  have hf : Set.InjOn f U := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, U] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp_all [f, hij.symm, hpq.symm]
  have hset : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => τ i = p ∧ τ j = q) =
      Finset.univ.filter fun τ : Equiv.Perm (Fin n) => ∀ u ∈ U, τ u = f u := by
    ext τ; simp [U, f, hij.symm]
  have hres := Equiv.Perm.card_filter_forall_eq_of_injOn U f hf
  rw [Fintype.card_fin, Finset.card_pair hij] at hres
  rw [hset]
  convert hres

/-- For any two distinct elements `a ≠ b` and sample size `s ≤ |α|`, exactly
`s * (|α| - s) * (|α| - 2)!` arrival orders place `a` in the sample and `b` after the sample. -/
theorem card_filter_mem_sample_not_mem_sample {a b : α} (hab : a ≠ b) {s : ℕ}
    (hs : s ≤ Fintype.card α) :
    (Finset.univ.filter fun σ : Fin (Fintype.card α) ≃ α =>
      a ∈ sampleSet σ s ∧ b ∉ sampleSet σ s).card =
      s * (Fintype.card α - s) * Nat.factorial (Fintype.card α - 2) := by
  set n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  let conv : (Fin n ≃ α) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun σ => e.symm.trans σ.symm
      invFun := fun τ => τ.symm.trans e.symm
      left_inv := fun σ => by ext x; simp
      right_inv := fun τ => by ext x; simp }
  have hbij : (Finset.univ.filter fun σ : Fin n ≃ α =>
      a ∈ sampleSet σ s ∧ b ∉ sampleSet σ s).card =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
        (τ (e a)).val < s ∧ s ≤ (τ (e b)).val).card :=
    Finset.card_equiv conv fun σ => by
      simp [conv, Equiv.trans_apply, mem_sampleSet_iff, not_lt]
  let P : Finset (Fin n) := Finset.univ.filter fun p : Fin n => p.val < s
  let Q : Finset (Fin n) := Finset.univ.filter fun q : Fin n => s ≤ q.val
  rw [hbij, Finset.card_eq_sum_card_fiberwise (t := P ×ˢ Q)
    (f := fun τ : Equiv.Perm (Fin n) => (τ (e a), τ (e b))) fun τ hτ => by
      simpa [P, Q] using hτ]
  have hfib : ∀ pq ∈ P ×ˢ Q,
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
        (τ (e a)).val < s ∧ s ≤ (τ (e b)).val).filter fun τ =>
        (τ (e a), τ (e b)) = pq).card = Nat.factorial (n - 2) := by
    rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, P, Q] at hpq
    have hfilt : ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
        (τ (e a)).val < s ∧ s ≤ (τ (e b)).val).filter fun τ =>
        (τ (e a), τ (e b)) = (p, q)) =
        Finset.univ.filter fun τ : Equiv.Perm (Fin n) => τ (e a) = p ∧ τ (e b) = q := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun h => h.2, fun ⟨h1, h2⟩ => ⟨⟨h1 ▸ hpq.1, h2 ▸ hpq.2⟩, h1, h2⟩⟩
    rw [hfilt]
    exact card_filter_perm_eq_two (e.injective.ne hab) (by rintro rfl; omega)
  have hP : P.card = s := by rw [Fin.card_filter_val_lt, min_eq_right hs]
  have hQ : P.card + Q.card = n := by
    simpa [P, Q, not_lt] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun q : Fin n => q.val < s)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product, smul_eq_mul, hP,
    show Q.card = n - s by omega]

/-- Under a uniformly random arrival order of `n ≥ 2` elements, observing `s = (n + 1) / 2`
elements puts any chosen `a` in the sample and any distinct `b` after the sample with probability
at least `1 / 4`. -/
theorem one_fourth_le_prob_split {a b : α} (hab : a ≠ b) (hn : 2 ≤ Fintype.card α) :
    (1 / 4 : ℝ) ≤
      ((uniformOfFintype (Fin (Fintype.card α) ≃ α)).toOuterMeasure
        {σ | a ∈ sampleSet σ ((Fintype.card α + 1) / 2) ∧
          b ∉ sampleSet σ ((Fintype.card α + 1) / 2)}).toReal := by
  classical
  set n := Fintype.card α
  set s := (n + 1) / 2
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hcard : Fintype.card (Fin n ≃ α) = Nat.factorial n := by
    rw [Fintype.card_equiv (Fintype.equivFin α).symm, Fintype.card_fin]
  have hfact : Nat.factorial n = n * (n - 1) * Nat.factorial (n - 2) := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [hm]; simp [Nat.factorial_succ, mul_assoc]
  have hnum : n * (n - 1) ≤ 4 * (s * (n - s)) := by
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · rw [show s = m by omega, hm, show 2 * m - m = m by omega]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring)
    · rw [show s = m + 1 by omega, hm, show 2 * m + 1 - (m + 1) = m by omega,
        show 2 * m + 1 - 1 = 2 * m by omega]
      calc (2 * m + 1) * (2 * m) = 4 * m * m + 2 * m := by ring
        _ ≤ 4 * m * m + 4 * m := by omega
        _ = 4 * ((m + 1) * m) := by ring
  have hle_nat : Fintype.card (Fin n ≃ α) ≤
      4 * (Finset.univ.filter fun σ : Fin n ≃ α =>
        a ∈ sampleSet σ s ∧ b ∉ sampleSet σ s).card := by
    rw [hcard, card_filter_mem_sample_not_mem_sample hab (by omega), hfact, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hnum
  have hden : (0 : ℝ) < (Fintype.card (Fin n ≃ α) : ℝ) := by
    rw [hcard]; exact_mod_cast Nat.factorial_pos n
  have hle_real : (Fintype.card (Fin n ≃ α) : ℝ) ≤
      4 * ((Finset.univ.filter fun σ : Fin n ≃ α =>
        a ∈ sampleSet σ s ∧ b ∉ sampleSet σ s).card : ℝ) := by exact_mod_cast hle_nat
  simp only [Set.mem_ofPred_eq]
  rw [le_div_iff₀ hden]
  linarith

/-- Under a uniformly random arrival order of `n ≥ 2` elements with `s = (n + 1) / 2`, the expected
number of elements of `B` arriving after the sample, counted only when `a ∉ B` is sampled, is at
least `|B| / 4`. -/
private theorem card_div_four_le_sum_sample {a : α} {B : Finset α} (ha : a ∉ B)
    (hn : 2 ≤ Fintype.card α) :
    (B.card : ℝ) / 4 ≤ ∑ σ : Fin (Fintype.card α) ≃ α,
      (uniformOfFintype (Fin (Fintype.card α) ≃ α) σ).toReal *
        if a ∈ sampleSet σ ((Fintype.card α + 1) / 2) then
          ((B.filter fun b => b ∉ sampleSet σ ((Fintype.card α + 1) / 2)).card : ℝ)
        else 0 := by
  classical
  have hsplit (σ : Fin (Fintype.card α) ≃ α) :
      (if a ∈ sampleSet σ ((Fintype.card α + 1) / 2) then
          ((B.filter fun b => b ∉ sampleSet σ ((Fintype.card α + 1) / 2)).card : ℝ) else 0) =
        ∑ b ∈ B, if a ∈ sampleSet σ ((Fintype.card α + 1) / 2) ∧
          b ∉ sampleSet σ ((Fintype.card α + 1) / 2) then 1 else 0 := by
    split_ifs with haS <;> simp [haS, Finset.sum_boole]
  simp_rw [hsplit, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc (B.card : ℝ) / 4 = ∑ _b ∈ B, (1 / 4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun b hb =>
      (one_fourth_le_prob_split (fun h => ha (by rwa [h])) hn).trans_eq
        (toOuterMeasure_toReal_eq_sum_ite _ _)

end Sampling

/-! ### Lower bound for optimal classical secretary cutoff -/

section OptimalCutoff

open Cslib.Probability.OptimalStopping.Secretary

private theorem cutoffValue_eq_of_pos {n s : ℕ} (hs : 0 < s) :
    cutoffValue n s = (s : ℝ) / n * ∑ i ∈ Finset.Ico s n, (1 : ℝ) / i := by
  have h := (successProb_cutoffRule_succ s n).symm.trans
    (successProb_cutoffRule (r := s + 1) (n := n) (by omega))
  rw [h, ← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_add']
  push_cast
  rw [add_sub_cancel_right]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

private theorem successProb_optimalCutoff_antitone_step {n : ℕ} (hn : 1 ≤ n) :
    successProb (cutoffRule (optimalCutoff (n + 1))) (n + 1) ≤
      successProb (cutoffRule (optimalCutoff n)) n := by
  set c := optimalCutoff (n + 1) - 1
  have hc1 : optimalCutoff (n + 1) = c + 1 := by
    have := one_le_optimalCutoff (n + 1); omega
  have hc_le : c ≤ n := by
    have := optimalCutoff_le (n := n + 1) (r := n + 1) (by omega) (by simp); omega
  have hbound (k : ℕ) : cutoffValue n k ≤ successProb (cutoffRule (optimalCutoff n)) n :=
    (successProb_cutoffRule_succ k n).symm ▸ successProb_le_successProb_optimalCutoff _ n
  rw [hc1, successProb_cutoffRule_succ]
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · refine le_trans ?_ (hbound 0)
    rw [hc0, ← successProb_cutoffRule_succ 0 (n + 1), ← successProb_cutoffRule_succ 0 n, zero_add,
      successProb_cutoffRule_one, successProb_cutoffRule_one]
    gcongr
    exact_mod_cast Nat.le_succ n
  · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hcr : (0 : ℝ) < c := by exact_mod_cast hcpos
    have hstep : cutoffValue (n + 1) c =
        (n : ℝ) / (n + 1 : ℝ) * cutoffValue n c + (c : ℝ) / ((n : ℝ) * (n + 1 : ℝ)) := by
      rw [cutoffValue_eq_of_pos hcpos, cutoffValue_eq_of_pos hcpos, Finset.sum_Ico_succ_top hc_le]
      push_cast
      field_simp
    rcases le_total ((c : ℝ) / n) (cutoffValue n c) with hle | hle
    · refine le_trans ?_ (hbound c)
      rw [div_le_iff₀ hnr] at hle
      rw [hstep]
      field_simp
      linarith
    · refine le_trans ?_ (hbound (c - 1))
      have hsucc := cutoffValue_succ (n := n) (k := c - 1) (by omega)
      have hcm : ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) := by
        exact_mod_cast show c - 1 + 1 = c by omega
      rw [show c - 1 + 1 = c by omega, hcm, Nat.cast_sub hcpos, Nat.cast_one] at hsucc
      rw [le_div_iff₀ hnr] at hle
      have hcn : (c : ℝ) ≤ n := by exact_mod_cast hc_le
      rw [hstep, hsucc]
      field_simp
      have hprod : 0 ≤ ((n : ℝ) + 1 - c) * ((c : ℝ) - cutoffValue n c * n) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hle)
      linarith

/-- **Non-asymptotic `1/e` bound for the optimal secretary cutoff**: for every `n ≥ 1`, the
optimal cutoff rule selects the best of `n` candidates with probability at least `1/e` (without an
`O(1/n)` slack, because the optimal success probability decreases monotonically to `1/e`). -/
theorem exp_neg_one_le_successProb_optimalCutoff {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-1) ≤ successProb (cutoffRule (optimalCutoff n)) n := by
  have hle_all : ∀ k, successProb (cutoffRule (optimalCutoff (n + k))) (n + k) ≤
      successProb (cutoffRule (optimalCutoff n)) n := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact (successProb_optimalCutoff_antitone_step (n := n + k) (by omega)).trans ih
  have htend :
      Filter.Tendsto (fun k : ℕ => successProb (cutoffRule (optimalCutoff (n + k))) (n + k))
        Filter.atTop (nhds (Real.exp (-1))) := by
    simpa [Function.comp_def, Nat.add_comm] using
      tendsto_successProb_optimalCutoff.comp (Filter.tendsto_add_atTop_nat n)
  exact le_of_tendsto htend (Filter.Eventually.of_forall hle_all)

end OptimalCutoff

/-! ### Partition matroids: `e`-competitive independent secretary copies -/

section PartitionMatroid

open Cslib.Probability.OptimalStopping.Secretary

private def blockKey {α : Type*} (w : α → ℝ) (a : α) : ℝ ×ₗ α := toLex (w a, a)

private theorem blockKey_injective {α : Type*} (w : α → ℝ) : Function.Injective (blockKey w) :=
  fun _ _ h => (Prod.ext_iff.mp (ofLex.injective h)).2

/-- Relative arrival sequence within block `i` under arrival order `σ`. -/
private noncomputable def blockArrivalList {α ι : Type*} [Fintype α] [DecidableEq ι]
    (part : α → ι) (σ : Fin (Fintype.card α) ≃ α) (i : ι) : List α :=
  ((List.finRange (Fintype.card α)).map σ).filter fun a => decide (part a = i)

private theorem blockArrivalList_nodup {α ι : Type*} [Fintype α] [DecidableEq ι]
    (part : α → ι) (σ : Fin (Fintype.card α) ≃ α) (i : ι) :
    (blockArrivalList part σ i).Nodup :=
  ((List.nodup_finRange (Fintype.card α)).map σ.injective).filter _

private theorem mem_blockArrivalList_iff {α ι : Type*} [Fintype α] [DecidableEq ι]
    (part : α → ι) (σ : Fin (Fintype.card α) ≃ α) (i : ι) (a : α) :
    a ∈ blockArrivalList part σ i ↔ part a = i := by
  simp only [blockArrivalList, List.mem_filter, List.mem_map, List.mem_finRange,
    decide_eq_true_eq, true_and]
  exact ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨⟨σ.symm a, by simp⟩, hp⟩⟩

/-- Block size `|{a | part a = i}|`. -/
@[expose] def partitionBlockSize {α ι : Type*} [Fintype α] [DecidableEq ι]
    (part : α → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun a : α => part a = i).card

private theorem blockArrivalList_length {α ι : Type*} [Fintype α] [DecidableEq ι]
    (part : α → ι) (σ : Fin (Fintype.card α) ≃ α) (i : ι) :
    (blockArrivalList part σ i).length = partitionBlockSize part i := by
  classical
  rw [← List.toFinset_card_of_nodup (blockArrivalList_nodup part σ i), partitionBlockSize]
  congr 1; ext a; simp [mem_blockArrivalList_iff]

variable {α ι : Type*} [Fintype α] [DecidableEq α] [LinearOrder α] [DecidableEq ι]

/-- Online selection on a unit-capacity partition matroid `unitPartitionMatroid part`: runs
`Secretary.cutoffRule (Secretary.optimalCutoff m)` independently on each block of size `m`, using
`toLex (w a, a)` for tie-breaking independent of `σ`. -/
noncomputable def partitionSelect (part : α → ι) (w : α → ℝ)
    (σ : Fin (Fintype.card α) ≃ α) : Finset α :=
  Finset.univ.filter fun a =>
    let seq := blockArrivalList part σ (part a)
    let ranks := List.ofFn fun k : Fin seq.length =>
      ((seq.take k.val).filter fun y => decide (blockKey w seq[k.val] < blockKey w y)).length
    ∃ k : Fin seq.length, seq[k.val] = a ∧
      stopIndex (cutoffRule (optimalCutoff seq.length)) [] ranks = some k.val

private theorem mem_partitionSelect_iff (part : α → ι) (w : α → ℝ)
    (σ : Fin (Fintype.card α) ≃ α) {a : α} {i : ι} (ha : part a = i) :
    a ∈ partitionSelect part w σ ↔
      let seq := blockArrivalList part σ i
      ∃ k : Fin seq.length, seq[k.val] = a ∧
        stopIndex (cutoffRule (optimalCutoff seq.length)) []
          (List.ofFn fun k : Fin seq.length =>
            ((seq.take k.val).filter fun y =>
              decide (blockKey w seq[k.val] < blockKey w y)).length) = some k.val := by
  subst ha; simp [partitionSelect]

/-- Every set selected by `partitionSelect` is independent in `unitPartitionMatroid part` (at most
one element per block). -/
theorem partitionSelect_indep (part : α → ι) (w : α → ℝ)
    (σ : Fin (Fintype.card α) ≃ α) :
    (unitPartitionMatroid part).Indep ((partitionSelect part w σ : Finset α) : Set α) := by
  rw [unitPartitionMatroid_indep_iff]
  intro a ha b hb hab
  obtain ⟨k₁, hk₁_eq, hk₁_stop⟩ := (mem_partitionSelect_iff part w σ hab).mp ha
  obtain ⟨k₂, hk₂_eq, hk₂_stop⟩ := (mem_partitionSelect_iff part w σ rfl).mp hb
  have hk : k₁ = k₂ := Fin.ext (Option.some.inj (hk₁_stop.symm.trans hk₂_stop))
  exact hk₁_eq.symm.trans (hk ▸ hk₂_eq)

/-- The PMF of the independent set selected by `partitionSelect` under a uniformly random arrival
order. -/
noncomputable def partitionSecretaryPMF (part : α → ι) (w : α → ℝ) :
    PMF (Finset α) :=
  (uniformOfFintype (Fin (Fintype.card α) ≃ α)).map (partitionSelect part w)

/-- Expected weight collected by `partitionSelect` under a uniformly random arrival order. -/
noncomputable def expectedPartitionSecretary (part : α → ι) (w : α → ℝ) : ℝ :=
  ∑ σ : Fin (Fintype.card α) ≃ α,
    ((uniformOfFintype (Fin (Fintype.card α) ≃ α) σ).toReal) * ∑ x ∈ partitionSelect part w σ, w x

open scoped Classical in
private noncomputable def blockOrderEquiv {α : Type*} [LinearOrder α]
    (w : α → ℝ) (B : Finset α) : B ≃ Fin B.card :=
  let eB : B ≃ B.image (blockKey w) :=
    Equiv.ofBijective (fun x => ⟨blockKey w x.val, Finset.mem_image_of_mem _ x.property⟩)
      ⟨fun _ _ h => Subtype.ext (blockKey_injective w (congrArg Subtype.val h)), fun ⟨_, hy⟩ =>
        let ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy; ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  eB.trans ((B.image (blockKey w)).orderIsoOfFin
    (Finset.card_image_of_injective B (blockKey_injective w))).symm.toEquiv

open scoped Classical in
private theorem blockOrderEquiv_lt_iff {α : Type*} [LinearOrder α]
    (w : α → ℝ) (B : Finset α) (a b : B) :
    blockOrderEquiv w B a < blockOrderEquiv w B b ↔ blockKey w a.val < blockKey w b.val :=
  ((B.image (blockKey w)).orderIsoOfFin
    (Finset.card_image_of_injective B (blockKey_injective w))).symm.lt_iff_lt

omit [LinearOrder α] in
private theorem perm_ofSubtype_preserves_block (part : α → ι) (i : ι)
    (τ : Equiv.Perm {a : α // a ∈ Finset.univ.filter fun x => part x = i}) (a : α) :
    part ((Equiv.Perm.ofSubtype τ) a) = i ↔ part a = i := by
  by_cases ha : part a = i
  · have hm : a ∈ Finset.univ.filter fun x => part x = i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    rw [Equiv.Perm.ofSubtype_apply_of_mem τ hm]
    exact ⟨fun _ => ha, fun _ => (Finset.mem_filter.mp (τ ⟨a, hm⟩).property).2⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa using ha)]

omit [LinearOrder α] in
private theorem blockArrivalList_comp_ofSubtype (part : α → ι) (σ : Fin (Fintype.card α) ≃ α)
    (i : ι) (τ : Equiv.Perm {a : α // a ∈ Finset.univ.filter fun x => part x = i}) :
    blockArrivalList part (σ.trans (Equiv.Perm.ofSubtype τ)) i =
      (blockArrivalList part σ i).map (Equiv.Perm.ofSubtype τ) := by
  unfold blockArrivalList
  rw [show (List.finRange (Fintype.card α)).map (⇑(σ.trans (Equiv.Perm.ofSubtype τ))) =
      ((List.finRange (Fintype.card α)).map σ).map (Equiv.Perm.ofSubtype τ) by
        simp [List.map_map, Function.comp_def], List.filter_map]
  congr 2; funext a; simp [Function.comp_apply, perm_ofSubtype_preserves_block]

private noncomputable def blockArrivalEquiv (part : α → ι) (σ : Fin (Fintype.card α) ≃ α)
    (i : ι) :
    Fin (partitionBlockSize part i) ≃ {a : α // a ∈ Finset.univ.filter fun x => part x = i} :=
  let seq := blockArrivalList part σ i
  have hlen : seq.length = partitionBlockSize part i := blockArrivalList_length part σ i
  let f : Fin (partitionBlockSize part i) → {a : α // a ∈ Finset.univ.filter fun x => part x = i} :=
    fun k => ⟨seq[k.val]'(by rw [hlen]; exact k.isLt), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_blockArrivalList_iff part σ i _).mp (List.getElem_mem _)⟩⟩
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => Fin.ext ((blockArrivalList_nodup part σ i).getElem_inj_iff.mp
      (congrArg Subtype.val h)), by rw [Fintype.card_fin, Fintype.card_coe, partitionBlockSize]⟩

private theorem block_prob_max_eq_successProb (part : α → ι) (w : α → ℝ) (i : ι)
    (hi : (Finset.univ.filter fun a : α => part a = i).Nonempty) :
    let B := Finset.univ.filter fun a : α => part a = i
    let xStar := (blockOrderEquiv w B).symm ⟨B.card - 1, Nat.sub_lt hi.card_pos one_pos⟩
    ((uniformOfFintype (Fin (Fintype.card α) ≃ α)).toOuterMeasure
      {σ | xStar.val ∈ partitionSelect part w σ}).toReal =
      Secretary.successProb (cutoffRule (optimalCutoff B.card)) B.card := by
  classical
  intro B xStar
  set m := B.card
  let q := blockOrderEquiv w B
  have htop (y : B) : q y ≤ q xStar := by
    simpa [xStar, q, m, Fin.le_def] using Nat.le_pred_of_lt (q y).isLt
  let act : (Fin (Fintype.card α) ≃ α) × Equiv.Perm B ≃
      (Fin (Fintype.card α) ≃ α) × Equiv.Perm B :=
    { toFun := fun p => (p.1.trans (Equiv.Perm.ofSubtype p.2), p.2)
      invFun := fun p => (p.1.trans (Equiv.Perm.ofSubtype p.2⁻¹), p.2)
      left_inv := fun ⟨σ, τ⟩ => Prod.ext (by ext x; simp [map_inv]) rfl
      right_inv := fun ⟨σ, τ⟩ => Prod.ext (by ext x; simp [map_inv]) rfl }
  congr 1
  rw [← uniformOfFintype_bind_map_fst_equiv act, PMF.toOuterMeasure_bind_apply]
  refine (tsum_congr fun σ =>
    congrArg ((uniformOfFintype (Fin (Fintype.card α) ≃ α)) σ * ·) ?_).trans
    (tsum_mul_const _ _)
  let pσ : Fin m ≃ B := blockArrivalEquiv part σ i
  let eτ : Equiv.Perm B ≃ Equiv.Perm (Fin m) :=
    { toFun := fun τ => pσ.trans (τ.trans q)
      invFun := fun π => (pσ.symm.trans π).trans q.symm
      left_inv := fun τ => by ext y; simp
      right_inv := fun π => by ext k; simp }
  rw [← uniformOfFintype_map_equiv eτ, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  congr 1
  ext τ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, act, Equiv.coe_fn_mk]
  set σ' := σ.trans (Equiv.Perm.ofSubtype τ)
  set seq' := blockArrivalList part σ' i
  have hlen' : seq'.length = m := blockArrivalList_length part σ' i
  have hseq_eq : seq' = (blockArrivalList part σ i).map (Equiv.Perm.ofSubtype τ) :=
    blockArrivalList_comp_ofSubtype part σ i τ
  have hseq_map : seq' = (List.finRange m).map fun j => (τ (pσ j)).val := by
    refine List.ext_getElem (by simp [hlen']) fun k hk₁ hk₂ => ?_
    simp only [List.length_map, List.length_finRange] at hk₂
    simp only [hseq_eq, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hget0 : (blockArrivalList part σ i)[k]'(by
        rw [blockArrivalList_length part σ i]; exact hk₂) = (pσ ⟨k, hk₂⟩).val := rfl
    rw [hget0, Equiv.Perm.ofSubtype_apply_of_mem τ (pσ ⟨k, hk₂⟩).property]
  have hranks_eq : (List.ofFn fun k : Fin seq'.length =>
        ((seq'.take k.val).filter fun y =>
          decide (blockKey w seq'[k.val] < blockKey w y)).length) =
      Secretary.relRanks (eτ τ) := by
    rw [Secretary.relRanks, List.ext_getElem_iff]
    refine ⟨by simp [hlen'], fun k hk₁ _ => ?_⟩
    simp only [List.length_ofFn, hlen'] at hk₁
    simp only [List.getElem_ofFn, Secretary.relRank]
    have htake : ((seq'.take k).filter fun y =>
        decide (blockKey w seq'[k] < blockKey w y)) =
        (((List.finRange m).take k).filter fun j : Fin m =>
          decide (eτ τ ⟨k, hk₁⟩ < eτ τ j)).map fun j => (τ (pσ j)).val := by
      simp only [hseq_map, ← List.map_take, List.filter_map, List.getElem_map,
        List.getElem_finRange, Fin.cast_mk]
      congr 1
      refine List.filter_congr fun j _ => ?_
      simp only [Function.comp_apply, decide_eq_decide]
      exact (blockOrderEquiv_lt_iff w B (τ (pσ ⟨k, hk₁⟩)) (τ (pσ j))).symm
    rw [htake, List.length_map,
      ← List.toFinset_card_of_nodup (((List.nodup_finRange m).take).filter _)]
    congr 1; ext j
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, List.mem_take_iff_getElem, List.length_finRange, List.getElem_finRange]
    refine and_congr_left fun _ => ⟨?_, fun hj => ⟨j.val, by simp [Fin.lt_def.mp hj, j.isLt],
      Fin.ext rfl⟩⟩
    rintro ⟨r, hr, rfl⟩
    exact (Nat.lt_min.mp hr).1
  have hget (k : Fin m) : seq'[k.val]'(by rw [hlen']; exact k.isLt) = (τ (pσ k)).val := by
    simp [hseq_map]
  rw [mem_partitionSelect_iff part w σ' (Finset.mem_filter.mp xStar.property).2]
  dsimp only
  rw [hranks_eq, show optimalCutoff seq'.length = optimalCutoff m by rw [hlen'], Secretary.Wins]
  refine ⟨fun ⟨k, hk1, hk2⟩ => ⟨⟨k.val, hlen' ▸ k.isLt⟩, hk2, fun j => ?_⟩,
    fun ⟨k, hk1, hk2⟩ => ⟨⟨k.val, by rw [hlen']; exact k.isLt⟩, ?_, hk1⟩⟩
  · have hxk : τ (pσ ⟨k.val, hlen' ▸ k.isLt⟩) = xStar :=
      Subtype.ext ((hget ⟨k.val, hlen' ▸ k.isLt⟩).symm.trans hk1)
    change q (τ (pσ j)) ≤ q (τ (pσ ⟨k.val, hlen' ▸ k.isLt⟩))
    rw [hxk]; exact htop _
  · have hmax : q xStar ≤ q (τ (pσ k)) := by simpa [eτ] using hk2 ((eτ τ).symm (q xStar))
    have hxk : τ (pσ k) = xStar := q.injective (le_antisymm (htop _) hmax)
    exact (hget k).trans (congrArg Subtype.val hxk)

omit [DecidableEq α] in
private noncomputable def blockMaxElem (part : α → ι) (w : α → ℝ) (i : ι)
    (hi : (Finset.univ.filter fun a : α => part a = i).Nonempty) : α :=
  ((blockOrderEquiv w (Finset.univ.filter fun a : α => part a = i)).symm
    ⟨(Finset.univ.filter fun a : α => part a = i).card - 1, Nat.sub_lt hi.card_pos one_pos⟩).val

omit [DecidableEq α] in
private theorem mem_block_le_blockMaxElem (part : α → ι) (w : α → ℝ) (i : ι)
    (hi : (Finset.univ.filter fun a : α => part a = i).Nonempty) {a : α}
    (ha : a ∈ Finset.univ.filter fun x : α => part x = i) :
    w a ≤ w (blockMaxElem part w i hi) := by
  let B := Finset.univ.filter fun x : α => part x = i
  let xStar : B := (blockOrderEquiv w B).symm ⟨B.card - 1, Nat.sub_lt hi.card_pos one_pos⟩
  by_contra hlt
  push Not at hlt
  have hq := (blockOrderEquiv_lt_iff w B xStar ⟨a, ha⟩).mpr (Prod.Lex.toLex_lt_toLex.mpr (.inl hlt))
  have hx : (blockOrderEquiv w B xStar).val = B.card - 1 := by simp [xStar]
  have ha_lt := (blockOrderEquiv w B ⟨a, ha⟩).isLt
  change (blockOrderEquiv w B xStar).val < (blockOrderEquiv w B ⟨a, ha⟩).val at hq
  omega

/-- **Partition matroid secretary theorem** ([BabaioffImmorlicaKleinberg2007], Section 6, p. 9):
running independent copies of the optimal classical secretary cutoff rule on each part of a
unit-capacity partition matroid `unitPartitionMatroid part` achieves expected weight at least
`(1 / e) · ∑ x ∈ I, w x` for every independent set `I` and nonnegative weight function `w`. -/
theorem exp_neg_one_mul_sum_le_expectedPartitionSecretary (part : α → ι) (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) {I : Finset α}
    (hI : (unitPartitionMatroid part).Indep (I : Set α)) :
    Real.exp (-1) * ∑ x ∈ I, w x ≤ expectedPartitionSecretary part w := by
  classical
  have hinj : Set.InjOn part (I : Set α) := unitPartitionMatroid_indep_iff.mp hI
  let B : ι → Finset α := fun i => Finset.univ.filter fun a : α => part a = i
  let μ := uniformOfFintype (Fin (Fintype.card α) ≃ α)
  have hstep : ∀ x ∈ I, Real.exp (-1) * w x ≤
      ∑ σ : Fin (Fintype.card α) ≃ α, (μ σ).toReal *
        ∑ y ∈ partitionSelect part w σ ∩ B (part x), w y := by
    intro x _
    have hxB : x ∈ B (part x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    set xStar := blockMaxElem part w (part x) ⟨x, hxB⟩
    have hxStar_mem : xStar ∈ B (part x) := Subtype.prop _
    calc Real.exp (-1) * w x
        ≤ Real.exp (-1) * w xStar :=
          mul_le_mul_of_nonneg_left (mem_block_le_blockMaxElem part w (part x) ⟨x, hxB⟩ hxB)
            (Real.exp_pos (-1)).le
      _ ≤ (μ.toOuterMeasure {σ | xStar ∈ partitionSelect part w σ}).toReal * w xStar :=
          mul_le_mul_of_nonneg_right ((exp_neg_one_le_successProb_optimalCutoff
            (Finset.Nonempty.card_pos ⟨x, hxB⟩)).trans_eq
            (block_prob_max_eq_successProb part w (part x) ⟨x, hxB⟩).symm) (hw xStar)
      _ = ∑ σ : Fin (Fintype.card α) ≃ α, (μ σ).toReal *
            (if xStar ∈ partitionSelect part w σ then w xStar else 0) := by
          rw [toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
          exact Finset.sum_congr rfl fun σ _ => by simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
      _ ≤ ∑ σ : Fin (Fintype.card α) ≃ α, (μ σ).toReal *
            ∑ y ∈ partitionSelect part w σ ∩ B (part x), w y := by
          refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          split_ifs with hs
          · exact Finset.single_le_sum (fun y _ => hw y) (Finset.mem_inter.mpr ⟨hs, hxStar_mem⟩)
          · exact Finset.sum_nonneg fun y _ => hw y
  calc Real.exp (-1) * ∑ x ∈ I, w x
      = ∑ x ∈ I, Real.exp (-1) * w x := Finset.mul_sum _ _ _
    _ ≤ ∑ x ∈ I, ∑ σ : Fin (Fintype.card α) ≃ α, (μ σ).toReal *
          ∑ y ∈ partitionSelect part w σ ∩ B (part x), w y := Finset.sum_le_sum hstep
    _ = ∑ σ : Fin (Fintype.card α) ≃ α, (μ σ).toReal *
          ∑ x ∈ I, ∑ y ∈ partitionSelect part w σ ∩ B (part x), w y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ ≤ expectedPartitionSecretary part w := by
        refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hdisj : (I : Set α).PairwiseDisjoint fun x =>
            partitionSelect part w σ ∩ B (part x) := fun x₁ hx₁ x₂ hx₂ hne =>
          Finset.disjoint_left.mpr fun y h₁ h₂ => hne <| hinj hx₁ hx₂ <|
            (Finset.mem_filter.mp (Finset.mem_inter.mp h₁).2).2.symm.trans
              (Finset.mem_filter.mp (Finset.mem_inter.mp h₂).2).2
        rw [← Finset.sum_biUnion hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left) fun y _ _ => hw y

end PartitionMatroid

/-! ### General matroids: `O(log k)` Threshold Price algorithm -/

section ThresholdPrice

/-- Maximum weight of a sample `S`, or `0` when empty. -/
@[expose] def sampleMax {α : Type*} (w : α → ℝ) (S : Finset α) : ℝ :=
  if h : S.Nonempty then S.sup' h w else 0

theorem sampleMax_nonempty {α : Type*} {w : α → ℝ} {S : Finset α} (hS : S.Nonempty) :
    sampleMax w S = S.sup' hS w := by
  classical
  simp [sampleMax, hS]

theorem le_sampleMax_of_mem {α : Type*} {w : α → ℝ} {S : Finset α} {x : α} (hx : x ∈ S) :
    w x ≤ sampleMax w S := by
  have hS : S.Nonempty := ⟨x, hx⟩
  rw [sampleMax_nonempty hS]
  exact Finset.le_sup' w hx

theorem sampleMax_le {α : Type*} {w : α → ℝ} {S : Finset α} {b : ℝ} (hS : S.Nonempty)
    (hb : ∀ x ∈ S, w x ≤ b) : sampleMax w S ≤ b := by
  rw [sampleMax_nonempty hS]
  exact Finset.sup'_le hS w hb

theorem exists_mem_sampleMax {α : Type*} {w : α → ℝ} {S : Finset α} (hS : S.Nonempty) :
    ∃ x ∈ S, sampleMax w S = w x := by
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image w hS
  refine ⟨x, hx, le_antisymm (sampleMax_le hS fun y hy => hmax y hy) (le_sampleMax_of_mem hx)⟩

private theorem card_indep_le_eRank_toNat {α : Type*} [Finite α] (M : Matroid α) {I : Finset α}
    (hI : M.Indep (I : Set α)) : I.card ≤ M.eRank.toNat := by
  have : M.Finite := ⟨Set.toFinite _⟩
  have hc : (I.card : ℕ∞) ≤ M.eRank := by
    simpa [hI.eRk_eq_encard] using M.eRk_le_eRank (I : Set α)
  exact_mod_cast (ENat.natCast_toNat (M.eRank_ne_top_iff.mpr inferInstance) ▸ hc)

private def layerGap {q : ℕ} (v : Fin q → ℝ) (i : Fin q) : ℝ :=
  v i - if h : i.val + 1 < q then v ⟨i.val + 1, h⟩ else 0

private theorem sum_layerGap_ge {q : ℕ} {v : Fin q → ℝ} (j : Fin q) :
    ∑ i : Fin q, (if j ≤ i then layerGap v i else 0) = v j := by
  let f : ℕ → ℝ := fun k => if h : k < q then v ⟨k, h⟩ else 0
  have hgap (i : Fin q) : layerGap v i = f i.val - f (i.val + 1) := by
    simp [layerGap, f, i.isLt]
  simp_rw [hgap]
  rw [show (∑ i : Fin q, if j ≤ i then f i.val - f (i.val + 1) else 0) =
      ∑ k ∈ Finset.range q, if j.val ≤ k then f k - f (k + 1) else 0 from
    Fin.sum_univ_eq_sum_range (fun k => if j.val ≤ k then f k - f (k + 1) else 0) q,
    ← Finset.sum_filter,
    show (Finset.range q).filter (j.val ≤ ·) = Finset.Ico j.val q by
      ext k; simp [Finset.mem_Ico, and_comm]]
  simpa only [neg_sub_neg, f, j.isLt, ↓reduceDIte, lt_irrefl, neg_zero, zero_sub, neg_neg] using
    Finset.sum_Ico_sub (fun k => -f k) j.isLt.le

private theorem sum_layerGap_mul_succ {q : ℕ} {v : Fin q → ℝ} :
    ∑ i : Fin q, layerGap v i * ((i.val + 1 : ℕ) : ℝ) = ∑ j : Fin q, v j := by
  have hcard (i : Fin q) : ((i.val + 1 : ℕ) : ℝ) = ∑ j : Fin q, if j ≤ i then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      show (Finset.univ.filter fun j : Fin q => j ≤ i) = Finset.Iic i by ext j; simp,
      Fin.card_Iic]
  simp_rw [hcard, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => sum_layerGap_ge j

open scoped Classical in
private theorem sum_layerGap_mul_countHalf {α : Type*} (w : α → ℝ) {q : ℕ} {v : Fin q → ℝ}
    (hv_anti : Antitone v) {S : Finset α} (hS : ∀ y ∈ S, 0 ≤ w y) :
    ∑ i : Fin q, layerGap v i *
        (((S.filter fun y => v i / 2 ≤ w y).card : ℕ) : ℝ) ≤
      2 * ∑ y ∈ S, w y := by
  simp_rw [← Finset.sum_boole (s := S), Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases hex : ∃ i : Fin q, v i / 2 ≤ w y
  · let F : Finset (Fin q) := Finset.univ.filter fun i : Fin q => v i / 2 ≤ w y
    have hFne : F.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i0 := F.min' hFne
    have hi0_mem : v i0 / 2 ≤ w y := (Finset.mem_filter.mp (F.min'_mem hFne)).2
    have hiff (i : Fin q) : v i / 2 ≤ w y ↔ i0 ≤ i :=
      ⟨fun hi => Finset.min'_le F i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
        fun hi => by linarith [hv_anti hi]⟩
    simp_rw [hiff]
    linarith [sum_layerGap_ge (v := v) i0]
  · push Not at hex
    rw [Finset.sum_eq_zero fun i _ => by simp [not_le.mpr (hex i)]]
    linarith [hS y hy]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Threshold Price Algorithm ([BabaioffImmorlicaKleinberg2007], Section 3.2) for fixed arrival
order `σ` and log-scale exponent `j`: observes `s = ⌈n/2⌉` elements (`sampleSet σ s`), sets
threshold `τ = sampleMax w S / 2^j`, and greedily selects positive-weight elements above `τ` in
the remaining stream while maintaining matroid independence (`M.Indep`). Filtering `0`-weight
elements (Section 6) ensures zero-weight ties cannot block the maximum element when `sampleMax = 0`.
-/
@[expose] noncomputable def thresholdPriceRun (M : Matroid α)
    [DecidablePred fun S : Finset α => M.Indep (S : Set α)]
    (w : α → ℝ) (σ : Fin (Fintype.card α) ≃ α)
    (j : Fin (Nat.clog 2 M.eRank.toNat + 1)) : Finset α :=
  let s := (Fintype.card α + 1) / 2
  let τ := sampleMax w (sampleSet σ s) / (2 : ℝ) ^ (j : ℕ)
  greedySelect (fun S => decide (M.Indep (S : Set α)))
    ((postSampleList σ s).filter fun x => decide (0 < w x ∧ τ ≤ w x))

/-- Every run of `thresholdPriceRun` outputs an independent set of `M`. -/
theorem thresholdPriceRun_indep (M : Matroid α)
    [DecidablePred fun S : Finset α => M.Indep (S : Set α)]
    (w : α → ℝ) (σ : Fin (Fintype.card α) ≃ α)
    (j : Fin (Nat.clog 2 M.eRank.toNat + 1)) :
    M.Indep ((thresholdPriceRun M w σ j : Finset α) : Set α) :=
  greedySelect_indep (fun _ => decide_eq_true_iff) _

/-- The randomized Threshold Price experiment drawing `σ` and `j` uniformly and independently. -/
noncomputable def thresholdPricePMF (M : Matroid α)
    [DecidablePred fun S : Finset α => M.Indep (S : Set α)] (w : α → ℝ) : PMF (Finset α) :=
  (uniformOfFintype (Fin (Fintype.card α) ≃ α)).bind fun σ =>
    (uniformOfFintype (Fin (Nat.clog 2 M.eRank.toNat + 1))).map fun j =>
      thresholdPriceRun M w σ j

/-- Every set in the support of `thresholdPricePMF M w` is independent in `M`. -/
theorem thresholdPricePMF_indep (M : Matroid α)
    [DecidablePred fun S : Finset α => M.Indep (S : Set α)] (w : α → ℝ)
    {B : Finset α} (hB : B ∈ (thresholdPricePMF M w).support) :
    M.Indep (B : Set α) := by
  simp only [thresholdPricePMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hB
  obtain ⟨σ, _, j, _, rfl⟩ := hB
  exact thresholdPriceRun_indep M w σ j

/-- Expected weight collected by the Threshold Price Algorithm under uniform random arrival order
and uniform random threshold exponent `j : Fin (Nat.clog 2 M.eRank.toNat + 1)`. -/
@[expose] noncomputable def expectedThresholdPrice (M : Matroid α)
    [DecidablePred fun S : Finset α => M.Indep (S : Set α)] (w : α → ℝ) : ℝ :=
  ∑ σ : Fin (Fintype.card α) ≃ α, ∑ j : Fin (Nat.clog 2 M.eRank.toNat + 1),
    ((uniformOfFintype (Fin (Fintype.card α) ≃ α) σ).toReal) *
      ((uniformOfFintype (Fin (Nat.clog 2 M.eRank.toNat + 1)) j).toReal) *
      ∑ x ∈ thresholdPriceRun M w σ j, w x

/-- Expectation over the uniformly random arrival order and threshold exponent. -/
private noncomputable def tpExp (M : Matroid α)
    (f : (Fin (Fintype.card α) ≃ α) → Fin (Nat.clog 2 M.eRank.toNat + 1) → ℝ) : ℝ :=
  ∑ σ : Fin (Fintype.card α) ≃ α, ∑ j : Fin (Nat.clog 2 M.eRank.toNat + 1),
    ((uniformOfFintype (Fin (Fintype.card α) ≃ α) σ).toReal) *
      ((uniformOfFintype (Fin (Nat.clog 2 M.eRank.toNat + 1)) j).toReal) * f σ j

private theorem expectedThresholdPrice_eq_tpExp (M : Matroid α)
    [DecidablePred fun S : Finset α => M.Indep (S : Set α)] (w : α → ℝ) :
    expectedThresholdPrice M w = tpExp M fun σ j => ∑ x ∈ thresholdPriceRun M w σ j, w x := rfl

private theorem tpExp_mono (M : Matroid α) {f g : (Fin (Fintype.card α) ≃ α) →
    Fin (Nat.clog 2 M.eRank.toNat + 1) → ℝ} (h : ∀ σ j, f σ j ≤ g σ j) :
    tpExp M f ≤ tpExp M g :=
  Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h σ j) (by positivity)

private theorem tpExp_mul_left (M : Matroid α) (c : ℝ)
    (f : (Fin (Fintype.card α) ≃ α) → Fin (Nat.clog 2 M.eRank.toNat + 1) → ℝ) :
    tpExp M (fun σ j => c * f σ j) = c * tpExp M f := by
  simp only [tpExp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem tpExp_sum (M : Matroid α) {ι : Type*} (S : Finset ι)
    (f : ι → (Fin (Fintype.card α) ≃ α) → Fin (Nat.clog 2 M.eRank.toNat + 1) → ℝ) :
    tpExp M (fun σ j => ∑ i ∈ S, f i σ j) = ∑ i ∈ S, tpExp M (f i) := by
  simp only [tpExp, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The expectation of a nonnegative quantity is at least its average over arrival orders at one
fixed exponent `j₀`, weighted by the probability `1 / (⌈log₂ k⌉ + 1)` of drawing `j₀`. -/
private theorem inv_mul_sum_le_tpExp (M : Matroid α)
    {f : (Fin (Fintype.card α) ≃ α) → Fin (Nat.clog 2 M.eRank.toNat + 1) → ℝ}
    (hf : ∀ σ j, 0 ≤ f σ j) (j₀ : Fin (Nat.clog 2 M.eRank.toNat + 1)) :
    ((Nat.clog 2 M.eRank.toNat + 1 : ℕ) : ℝ)⁻¹ *
        ∑ σ, (uniformOfFintype (Fin (Fintype.card α) ≃ α) σ).toReal * f σ j₀ ≤ tpExp M f := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => le_of_eq_of_le ?_ (Finset.single_le_sum
    (fun j _ => mul_nonneg (by positivity) (hf σ j)) (Finset.mem_univ j₀))
  simp only [uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  ring

private theorem expectedThresholdPrice_nonneg (M : Matroid α)
    [DecidablePred fun S : Finset α => M.Indep (S : Set α)] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) :
    0 ≤ expectedThresholdPrice M w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hw x)

theorem expectedThresholdPrice_eq_tsum (M : Matroid α)
    [DecidablePred fun S : Finset α => M.Indep (S : Set α)] (w : α → ℝ) :
    expectedThresholdPrice M w =
      ∑ B : Finset α, ((thresholdPricePMF M w B).toReal) * ∑ x ∈ B, w x := by
  classical
  simp only [thresholdPricePMF, sum_bind_mul, sum_map_mul]
  simp only [expectedThresholdPrice, Finset.mul_sum, mul_assoc]

/-- Every element chosen by `thresholdPriceRun` arrived after the sample, has strictly positive
weight, and exceeds or equals the sampled threshold `τ = sampleMax w S / 2 ^ j`. -/
theorem thresholdPriceRun_subset_post (M : Matroid α)
    [DecidablePred fun S : Finset α => M.Indep (S : Set α)]
    (w : α → ℝ) (σ : Fin (Fintype.card α) ≃ α)
    (j : Fin (Nat.clog 2 M.eRank.toNat + 1)) {x : α}
    (hx : x ∈ thresholdPriceRun M w σ j) :
    x ∈ postSampleList σ ((Fintype.card α + 1) / 2) ∧ 0 < w x ∧
      sampleMax w (sampleSet σ ((Fintype.card α + 1) / 2)) / (2 : ℝ) ^ (j : ℕ) ≤ w x := by
  have hmem := mem_of_mem_greedySelect hx
  simpa only [List.mem_filter, decide_eq_true_eq] using hmem

/-- Any independent set of post-sample candidates clearing the sampled threshold has cardinality at
most the threshold-price output, which matches its `c ≤ w ·` filter once all selected elements have
weight at least `c`. -/
private theorem card_le_card_thresholdPriceRun_filter (M : Matroid α)
    [DecidablePred fun S : Finset α => M.Indep (S : Set α)]
    (w : α → ℝ) (σ : Fin (Fintype.card α) ≃ α)
    (j : Fin (Nat.clog 2 M.eRank.toNat + 1)) {T : Finset α} {c : ℝ}
    (hT_indep : M.Indep (T : Set α))
    (hT_elig : ∀ t ∈ T, t ∉ sampleSet σ ((Fintype.card α + 1) / 2) ∧ 0 < w t ∧
      sampleMax w (sampleSet σ ((Fintype.card α + 1) / 2)) / (2 : ℝ) ^ (j : ℕ) ≤ w t)
    (hfilter : ∀ y ∈ thresholdPriceRun M w σ j, c ≤ w y) :
    T.card ≤ ((thresholdPriceRun M w σ j).filter fun y => c ≤ w y).card := by
  rw [Finset.filter_true_of_mem hfilter]
  refine card_le_greedySelect_card (fun _ => decide_eq_true_iff) _ hT_indep fun t ht => ?_
  obtain ⟨hpost, hpos, htau⟩ := hT_elig t ht
  exact List.mem_filter.mpr
    ⟨(mem_postSampleList_iff_notMem_sampleSet σ _ t).mpr hpost, decide_eq_true ⟨hpos, htau⟩⟩

private theorem le_half_pow_clog_find {v₁ vi : ℝ} (hv₁ : 0 < v₁) {k : ℕ}
    (hlow : v₁ / (2 : ℝ) ^ Nat.clog 2 k ≤ vi) (hupper : vi ≤ v₁) :
    ∃ j : Fin (Nat.clog 2 k + 1), vi / 2 ≤ v₁ / (2 : ℝ) ^ (j : ℕ) ∧
      v₁ / (2 : ℝ) ^ (j : ℕ) ≤ vi := by
  classical
  have hex : ∃ j : ℕ, v₁ / (2 : ℝ) ^ j ≤ vi := ⟨Nat.clog 2 k, hlow⟩
  let j0 := Nat.find hex
  refine ⟨⟨j0, Nat.lt_succ_of_le (Nat.find_min' hex hlow)⟩, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos j0 with hj0 | hj0pos
  · simp only [hj0, pow_zero, div_one]
    linarith [le_trans (by positivity) hlow]
  · have hlt : vi < v₁ / (2 : ℝ) ^ (j0 - 1) := not_le.mp (Nat.find_min hex (by omega))
    have hpow : (2 : ℝ) ^ j0 = 2 * (2 : ℝ) ^ (j0 - 1) := by
      conv_lhs => rw [show j0 = j0 - 1 + 1 by omega, pow_succ']
    rw [hpow, show v₁ / (2 * (2 : ℝ) ^ (j0 - 1)) = (v₁ / (2 : ℝ) ^ (j0 - 1)) / 2 by ring]
    linarith

/-- **Theorem 3.2 (Threshold Price Algorithm)** of [BabaioffImmorlicaKleinberg2007] (Section 3.2,
p. 5): on well-behaved nonnegative weights (`w x = w y → w x = 0` for `x ≠ y`) over a loopless
finite matroid (`∀ x, M.Indep {x}`) with `2 ≤ |α|`, the expected weight output by
`thresholdPriceRun` is at least `1 / (32 * (⌈log₂ k⌉ + 1))` of the weight of any independent set
`I`, where `k = M.eRank.toNat`. -/
theorem sum_le_mul_expectedThresholdPrice (M : Matroid α)
    [DecidablePred fun S : Finset α => M.Indep (S : Set α)]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hwb : ∀ x y, x ≠ y → w x = w y → w x = 0)
    (hnl : ∀ x, M.Indep ({x} : Set α))
    (hn : 2 ≤ Fintype.card α)
    {I : Finset α} (hI : M.Indep (I : Set α)) :
    ∑ x ∈ I, w x ≤
      32 * ((Nat.clog 2 M.eRank.toNat + 1 : ℕ) : ℝ) * expectedThresholdPrice M w := by
  classical
  set n := Fintype.card α
  set s := (n + 1) / 2
  set k := M.eRank.toNat
  set d := Nat.clog 2 k
  set indepB : Finset α → Bool := fun S => decide (M.Indep (S : Set α))
  have : Std.Total (fun a b : α => w b ≤ w a) := ⟨fun a b => le_total (w b) (w a)⟩
  have : IsTrans α (fun a b : α => w b ≤ w a) := ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
  have : Std.Refl (fun a b : α => w b ≤ w a) := ⟨fun _ => le_rfl⟩
  let L : List α := Finset.univ.toList.insertionSort (fun a b => w b ≤ w a)
  have hL_perm : L.Perm Finset.univ.toList := List.perm_insertionSort _ _
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr Finset.univ.nodup_toList
  have hL_sorted : L.Pairwise (fun a b => w b ≤ w a) := List.pairwise_insertionSort _ _
  let BStar := greedySelect indepB L
  have hBStar_indep : M.Indep (BStar : Set α) := greedySelect_indep (fun _ => decide_eq_true_iff) L
  have hI_le_BStar : ∑ x ∈ I, w x ≤ ∑ x ∈ BStar, w x :=
    sum_le_greedySelect_of_indep (M := M) (fun _ => decide_eq_true_iff) w hL_sorted
      (fun x _ => hw x) hI fun x _ => hL_perm.mem_iff.mpr (by simp)
  by_cases hzero : ∑ x ∈ BStar, w x = 0
  · rw [hzero] at hI_le_BStar
    exact hI_le_BStar.trans (mul_nonneg (by positivity) (expectedThresholdPrice_nonneg M hw))
  -- `xs`: elements of `BStar` in descending weight order, filtered from the sorted universe.
  let xs : List α := L.filter (· ∈ BStar)
  have hxs_nodup : xs.Nodup := hL_nodup.filter _
  have hxs_sorted : xs.Pairwise (fun a b => w b ≤ w a) := hL_sorted.filter _
  have hxs_toFinset : xs.toFinset = BStar := by ext x; simp [xs, hL_perm.mem_iff]
  have hxs_len_le_k : xs.length ≤ k := by
    rw [← List.toFinset_card_of_nodup hxs_nodup, hxs_toFinset]
    exact card_indep_le_eRank_toNat M hBStar_indep
  -- By Gale dominance against `{xMax}`, `xs` is nonempty and `xs[0]` attains the global maximum.
  obtain ⟨xMax, _, hxMax⟩ := Finset.univ.exists_max_image w
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)))
  obtain ⟨hdom_len, hdom⟩ := gale_dominance_nodup (M := M) (fun _ => decide_eq_true_iff)
    hL_nodup hL_sorted (I := {xMax}) (by simpa using hnl xMax)
    fun _ _ => hL_perm.mem_iff.mpr (by simp)
  have hI_pos : 0 < (L.filter (· ∈ ({xMax} : Finset α))).length :=
    List.length_pos_of_mem <| List.mem_filter.mpr
      ⟨hL_perm.mem_iff.mpr (by simp), decide_eq_true (Finset.mem_singleton_self _)⟩
  have hxs_len_pos : 0 < xs.length := hI_pos.trans_le hdom_len
  have hk_pos : 1 ≤ k := Nat.le_trans hxs_len_pos hxs_len_le_k
  rcases hxs_cons : xs with _ | ⟨x1, rest⟩
  · simp [hxs_cons] at hxs_len_pos
  have hx1_max : ∀ y : α, w y ≤ w x1 := fun y => by
    have hI0 : (L.filter (· ∈ ({xMax} : Finset α)))[0]'hI_pos = xMax := by
      simpa using (List.mem_filter.mp (List.getElem_mem hI_pos)).2
    have hdom0 : w xMax ≤ w (xs[0]'hxs_len_pos) := hI0 ▸ hdom 0 hI_pos
    exact (hxMax y (Finset.mem_univ y)).trans (by simpa [hxs_cons] using hdom0)
  have hv1_pos : 0 < w x1 := (hw x1).lt_of_ne fun h => hzero <|
    Finset.sum_eq_zero fun y _ => le_antisymm ((hx1_max y).trans h.ge) (hw y)
  have hx1_ge : w x1 / (k : ℝ) ≤ w x1 := div_le_self hv1_pos.le (by exact_mod_cast hk_pos)
  -- `xsTop`: elements of `BStar` with weight at least `w x1 / k`, in descending order.
  let xsTop : List α := xs.filter fun x => decide (w x1 / (k : ℝ) ≤ w x)
  have hxsTop_cons : xsTop = x1 :: rest.filter fun x => decide (w x1 / (k : ℝ) ≤ w x) := by
    simp [xsTop, hxs_cons, hx1_ge]
  have hxsTop_nodup : xsTop.Nodup := hxs_nodup.filter _
  have hxsTop_sorted : xsTop.Pairwise (fun a b => w b ≤ w a) := hxs_sorted.filter _
  let v : Fin xsTop.length → ℝ := fun i => w xsTop[i]
  have hv_anti : Antitone v := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | halt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hxsTop_sorted) a.val b.val a.isLt b.isLt halt
  -- `BStar` total weight is at most `2 * ∑ j, v j`: dropped items weigh `< w x1 / k` each.
  have hsum_top_half : ∑ x ∈ BStar, w x ≤ 2 * ∑ j : Fin xsTop.length, v j := by
    have htop_sum : ∑ x ∈ BStar.filter (fun x => w x1 / (k : ℝ) ≤ w x), w x =
        ∑ j : Fin xsTop.length, v j := by
      rw [show BStar.filter (fun x => w x1 / (k : ℝ) ≤ w x) = xsTop.toFinset by
          ext x; simp [xsTop, ← hxs_toFinset],
        List.sum_toFinset w hxsTop_nodup, ← List.ofFn_getElem_eq_map, List.sum_ofFn]; rfl
    have htail : ∑ x ∈ BStar.filter (fun x => ¬ w x1 / (k : ℝ) ≤ w x), w x ≤ w x1 := by
      calc ∑ x ∈ BStar.filter (fun x => ¬ w x1 / (k : ℝ) ≤ w x), w x
          ≤ (BStar.filter fun x => ¬ w x1 / (k : ℝ) ≤ w x).card • (w x1 / (k : ℝ)) :=
            Finset.sum_le_card_nsmul _ _ _ fun x hx => (not_le.mp (Finset.mem_filter.mp hx).2).le
        _ ≤ (k : ℝ) * (w x1 / (k : ℝ)) := by
            rw [nsmul_eq_mul]; gcongr
            exact_mod_cast
              (Finset.card_filter_le _ _).trans (card_indep_le_eRank_toNat M hBStar_indep)
        _ = w x1 := mul_div_cancel₀ _ (by exact_mod_cast (show k ≠ 0 by omega))
    have hx1_BStar : x1 ∈ BStar := hxs_toFinset ▸ List.mem_toFinset.mpr (by simp [hxs_cons])
    have hhead : w x1 ≤ ∑ x ∈ BStar.filter (fun x => w x1 / (k : ℝ) ≤ w x), w x :=
      Finset.single_le_sum (fun x _ => hw x) (Finset.mem_filter.mpr ⟨hx1_BStar, hx1_ge⟩)
    rw [← Finset.sum_filter_add_sum_filter_not BStar (fun x => w x1 / (k : ℝ) ≤ w x)]
    linarith
  -- Layer expectation bound: for every `i : Fin xsTop.length`, `i + 1 ≤ 8 * (d + 1) * E[cnt i]`.
  let cnt (i : Fin xsTop.length) (σ : Fin n ≃ α) (j : Fin (d + 1)) : ℝ :=
    (((thresholdPriceRun M w σ j).filter fun y => v i / 2 ≤ w y).card : ℝ)
  have hlayer_prob (i : Fin xsTop.length) :
      ((i.val + 1 : ℕ) : ℝ) ≤ 8 * ((d + 1 : ℕ) : ℝ) * tpExp M (cnt i) := by
    obtain ⟨a, B, j₀, haB, hB, hcount⟩ : ∃ (a : α) (B : Finset α) (j₀ : Fin (d + 1)),
        a ∉ B ∧ i.val + 1 ≤ 2 * B.card ∧ ∀ σ : Fin n ≃ α, a ∈ sampleSet σ s →
          (B.filter fun b => b ∉ sampleSet σ s).card ≤
            ((thresholdPriceRun M w σ j₀).filter fun y => v i / 2 ≤ w y).card := by
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · -- `i = 0`: runner-up `x2` is sampled and `x1` is not, with `j = 0`.
        have hne_erase : (Finset.univ.erase x1).Nonempty := Finset.card_pos.mp <| by
          rw [Finset.card_erase_of_mem (Finset.mem_univ x1), Finset.card_univ]; omega
        obtain ⟨x2, hx2_mem, hx2_max⟩ := (Finset.univ.erase x1).exists_max_image w hne_erase
        refine ⟨x2, {x1}, 0, by simpa using (Finset.mem_erase.mp hx2_mem).1, by simp [hi0],
          fun σ hx2S => ?_⟩
        by_cases hx1S : x1 ∈ sampleSet σ s
        · simp only [Finset.filter_singleton, hx1S, not_true_eq_false, ↓reduceIte,
            Finset.card_empty, Nat.zero_le]
        have hSmax : sampleMax w (sampleSet σ s) = w x2 :=
          le_antisymm (sampleMax_le ⟨x2, hx2S⟩ fun y hy => hx2_max y
            (Finset.mem_erase.mpr ⟨fun h => hx1S (h ▸ hy), Finset.mem_univ y⟩))
            (le_sampleMax_of_mem hx2S)
        refine card_le_card_thresholdPriceRun_filter M w σ 0
          ((hnl x1).subset (by simp)) (fun t ht => ?_) fun y hy => ?_
        · obtain ⟨rfl, htS⟩ : t = x1 ∧ t ∉ sampleSet σ s := by simpa using ht
          exact ⟨htS, hv1_pos, by simpa using hSmax ▸ hx1_max x2⟩
        · obtain ⟨hy_post, hy_pos, hy_tau⟩ := thresholdPriceRun_subset_post M w σ 0 hy
          have hy_eq : y = x1 := by_contra fun hy1 =>
            (mem_postSampleList_iff_notMem_sampleSet σ s x2).mp (by
              have hy2 : y = x2 := by_contra fun hy2 => hy_pos.ne' (hwb y x2 hy2 (le_antisymm
                (hx2_max y (Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ _⟩))
                (hSmax ▸ by simpa using hy_tau)))
              rwa [← hy2]) hx2S
          have hvi : v i = w x1 := by simp [v, hi0, hxsTop_cons]
          rw [hy_eq, hvi]; linarith
      · -- `0 < i`: `x1` is sampled; the threshold bucket `j₀` of `v i` sees the top `i + 1`.
        have hvi_ge : w x1 / (k : ℝ) ≤ v i :=
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
        have hlow : w x1 / (2 : ℝ) ^ d ≤ v i :=
          (div_le_div_of_nonneg_left hv1_pos.le (by exact_mod_cast hk_pos)
            (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) k)).trans hvi_ge
        obtain ⟨j0, hj0_half, hj0_le⟩ := le_half_pow_clog_find hv1_pos hlow (hx1_max _)
        let A := (xsTop.take (i.val + 1)).toFinset
        have hA_card : A.card = i.val + 1 := by
          rw [List.toFinset_card_of_nodup hxsTop_nodup.take, List.length_take_of_le (by omega)]
        have hx1A : x1 ∈ A := List.mem_toFinset.mpr (by simp [hxsTop_cons])
        refine ⟨x1, A.erase x1, j0, Finset.notMem_erase _ _, by
          rw [Finset.card_erase_of_mem hx1A, hA_card]; omega, fun σ hx1S => ?_⟩
        have hSmax : sampleMax w (sampleSet σ s) = w x1 :=
          le_antisymm (sampleMax_le ⟨x1, hx1S⟩ fun y _ => hx1_max y) (le_sampleMax_of_mem hx1S)
        refine card_le_card_thresholdPriceRun_filter M w σ j0
          (hBStar_indep.subset fun t ht => by
            have := List.mem_of_mem_filter <| List.mem_of_mem_take
              (List.mem_toFinset.mp (Finset.erase_subset _ _ (Finset.mem_filter.mp ht).1))
            simpa [hxs_toFinset] using List.mem_toFinset.mpr this)
          (fun t ht => ?_)
          fun y hy => hj0_half.trans (hSmax ▸ (thresholdPriceRun_subset_post M w σ j0 hy).2.2)
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp
          (List.mem_toFinset.mp (Finset.erase_subset _ _ (Finset.mem_filter.mp ht).1))
        have hri : r ≤ i.val := by simp at hr; omega
        have htau : w x1 / (2 : ℝ) ^ (j0 : ℕ) ≤ w (xsTop.take (i.val + 1))[r] :=
          hj0_le.trans (by
            simpa [v] using hv_anti (show (⟨r, hri.trans_lt i.isLt⟩ : Fin _) ≤ i from hri))
        exact ⟨(Finset.mem_filter.mp ht).2, lt_of_lt_of_le (by positivity) htau, hSmax ▸ htau⟩
    have htp : ((d + 1 : ℕ) : ℝ)⁻¹ * ((B.card : ℝ) / 4) ≤ tpExp M (cnt i) :=
      (mul_le_mul_of_nonneg_left ((card_div_four_le_sum_sample haB hn).trans
        (Finset.sum_le_sum fun σ _ => by
          gcongr; split_ifs with haS
          · exact Nat.cast_le.mpr (hcount σ haS)
          · positivity)) (by positivity)).trans
        (inv_mul_sum_le_tpExp M (fun _ _ => by positivity) j₀)
    have hBi : ((i.val + 1 : ℕ) : ℝ) ≤ 2 * B.card := by exact_mod_cast hB
    have hmul := mul_le_mul_of_nonneg_left htp (show (0 : ℝ) ≤ 8 * ((d + 1 : ℕ) : ℝ) by positivity)
    rw [← mul_assoc, mul_assoc 8, mul_inv_cancel₀ (by positivity)] at hmul
    linarith
  have hgap_nonneg (i : Fin xsTop.length) : 0 ≤ layerGap v i := by
    unfold layerGap; split_ifs with hi
    · exact sub_nonneg.mpr (hv_anti (Nat.le_succ i.val))
    · rw [sub_zero]; exact hw _
  calc ∑ x ∈ I, w x ≤ ∑ x ∈ BStar, w x := hI_le_BStar
    _ ≤ 2 * ∑ j : Fin xsTop.length, v j := hsum_top_half
    _ = 2 * ∑ i : Fin xsTop.length, layerGap v i * ((i.val + 1 : ℕ) : ℝ) := by
        rw [sum_layerGap_mul_succ]
    _ ≤ 2 * ∑ i : Fin xsTop.length, layerGap v i * (8 * ((d + 1 : ℕ) : ℝ) * tpExp M (cnt i)) := by
        gcongr with i; exacts [hgap_nonneg i, hlayer_prob i]
    _ = 16 * ((d + 1 : ℕ) : ℝ) *
          tpExp M (fun σ j => ∑ i : Fin xsTop.length, layerGap v i * cnt i σ j) := by
        simp only [tpExp_sum, tpExp_mul_left, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 16 * ((d + 1 : ℕ) : ℝ) *
          tpExp M (fun σ j => 2 * ∑ y ∈ thresholdPriceRun M w σ j, w y) := by
        gcongr
        exact tpExp_mono M fun σ j => sum_layerGap_mul_countHalf w hv_anti fun y _ => hw y
    _ = 32 * ((d + 1 : ℕ) : ℝ) * expectedThresholdPrice M w := by
        rw [tpExp_mul_left, ← mul_assoc, ← expectedThresholdPrice_eq_tpExp]; ring

/-- `O(log k)` form of **Theorem 3.2** for rank `k = M.eRank.toNat ≥ 2`: since
`⌈log₂ k⌉ + 1 ≤ 2 * ⌈log₂ k⌉`, `Threshold Price` is `(64 * ⌈log₂ k⌉)`-competitive. -/
theorem sum_le_sixtyFour_clog_mul_expectedThresholdPrice (M : Matroid α)
    [DecidablePred fun S : Finset α => M.Indep (S : Set α)]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hwb : ∀ x y, x ≠ y → w x = w y → w x = 0)
    (hnl : ∀ x, M.Indep ({x} : Set α))
    (hn : 2 ≤ Fintype.card α) (hr : 2 ≤ M.eRank.toNat)
    {I : Finset α} (hI : M.Indep (I : Set α)) :
    ∑ x ∈ I, w x ≤
      64 * (Nat.clog 2 M.eRank.toNat : ℝ) * expectedThresholdPrice M w := by
  have hclog : 1 ≤ Nat.clog 2 M.eRank.toNat := Nat.clog_pos (by decide) hr
  have hcoef : ((Nat.clog 2 M.eRank.toNat + 1 : ℕ) : ℝ) ≤ 2 * (Nat.clog 2 M.eRank.toNat : ℝ) := by
    exact_mod_cast show Nat.clog 2 M.eRank.toNat + 1 ≤ 2 * Nat.clog 2 M.eRank.toNat by omega
  have hexp_nonneg := expectedThresholdPrice_nonneg M hw
  calc ∑ x ∈ I, w x
      ≤ 32 * ((Nat.clog 2 M.eRank.toNat + 1 : ℕ) : ℝ) * expectedThresholdPrice M w :=
        sum_le_mul_expectedThresholdPrice M w hw hwb hnl hn hI
    _ ≤ 32 * (2 * (Nat.clog 2 M.eRank.toNat : ℝ)) * expectedThresholdPrice M w := by gcongr
    _ = 64 * (Nat.clog 2 M.eRank.toNat : ℝ) * expectedThresholdPrice M w := by ring

end ThresholdPrice

end Cslib.Probability.OptimalStopping.MatroidSecretary
