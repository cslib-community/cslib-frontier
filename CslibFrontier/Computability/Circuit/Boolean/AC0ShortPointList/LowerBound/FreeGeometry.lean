/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.TrilinearHardness
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Free-Coordinate Geometry of Merged Random Restrictions

This module analyzes the free-coordinate geometry of the two-stage merged random restriction
`mergePA ρ₁ ρ₂` on `Fin (2 * a)`, where `ρ₁` is drawn uniformly from
`PartialAssignment.withFree (Fin (2 * a)) N` (exact-size restriction leaving `N` coordinates free)
and `ρ₂` is drawn independently from the product distribution `rpWeight p`.

It establishes negative-correlation subset inclusion bounds for `withFree`, first- and
second-moment Chebyshev concentration for the `x`- and `y`-half free sets `freeX` and `freeY`,
and a parity-class disjoint-pair union bound controlling the difference multiplicity
`diffMult (freeY (mergePA ρ₁ ρ₂)) Δ` across all positive shifts `1 ≤ Δ < a`.

## Main definitions

* `Cslib.Circuits.Boolean.AC0ShortPointList.GoodGeom`: `Prop`-valued structure packaging balanced
  `freeX`/`freeY` cardinalities around `m / 2` and bounded difference multiplicity `≤ 2 * D₀`.

## Main results

* `Cslib.Circuits.Boolean.AC0ShortPointList.free_mergePA`:
  `(mergePA ρ₁ ρ₂).free = ρ₁.free ∩ ρ₂.free`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.joint_prob_not_goodGeom_le`:
  under uniform `ρ₁ ∈ withFree (Fin (2 * a)) N` and independent `ρ₂ ~ R_p`, the probability that
  `mergePA ρ₁ ρ₂` fails `GoodGeom (p * N) D₀` is at most `1 / 100`.

## Implementation notes

* `GoodGeom` is a `Prop`-valued `structure` rather than a nested conjunction so callers access
  its three components via named fields (`freeX_close`, `freeY_close`, `diffMult_le`).
* For a fixed shift `Δ ≥ 1`, coordinates `j : Fin a` with `j + Δ < a` are partitioned into two
  parity classes `parityClass a Δ 0` and `parityClass a Δ 1` by `(j / Δ) % 2`, ensuring that the
  associated shifted pairs `shiftPair a Δ j = {a + j, a + j + Δ}` are pairwise disjoint within each
  class so negative correlation applies directly to every `D₀`-subset union.

## References

* [N. Chukhin, X. Li, I. Mihajlin, Y. Zhong, *Breaking the Parity Barrier for Constant-Depth
  Circuits*][Chukhin2026]
* [X. Li, Y. Zhong, *Short Point Lists for CNFs and Stronger Constant-Depth Circuit
  Hardness*][LiZhong2026]
-/

public section

namespace Cslib.Circuits.Boolean.AC0ShortPointList

open Cslib.BitString Finset

/-- A coordinate is left free by `mergePA ρ₁ ρ₂` iff it is left free by both `ρ₁` and `ρ₂`. -/
theorem free_mergePA {m : ℕ} (ρ₁ ρ₂ : PartialAssignment (Fin m)) :
    (mergePA ρ₁ ρ₂).free = ρ₁.free ∩ ρ₂.free := by
  ext i
  simp only [PartialAssignment.mem_free, mem_inter, mergePA]
  cases h : ρ₁ i <;> simp

/-! ### Negative-correlation subset inclusion and moment concentration -/

section SubsetInclusion

variable {M N : ℕ} {p : ℝ}

/-- Exact marginal probability under `R_p` that all coordinates in `S` remain free. -/
private theorem sum_rpWeight_subset (S : Finset (Fin M)) :
    ∑ ρ ∈ univ.filter (fun ρ : PartialAssignment (Fin M) => S ⊆ ρ.free),
        rpWeight p ρ = p ^ #S := by
  have hfilt : (univ.filter fun ρ : PartialAssignment (Fin M) => S ⊆ ρ.free) =
      univ.filter fun ρ : PartialAssignment (Fin M) => ∀ i ∈ S, ρ i = none := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, subset_iff, PartialAssignment.mem_free]
  simpa only [rpProb, hfilt] using rpProb_all_free_eq_pow p S

/-- Counting restrictions in `withFree (Fin M) N` leaving a given subset `S` free. -/
private theorem card_filter_withFree_subset (S : Finset (Fin M)) (hSN : #S ≤ N) :
    #{ρ ∈ PartialAssignment.withFree (Fin M) N | S ⊆ ρ.free} =
      (M - #S).choose (N - #S) * 2 ^ (M - N) := by
  let T : Finset (Finset (Fin M)) := ((univ : Finset (Fin M)).powersetCard N).filter (S ⊆ ·)
  rw [card_eq_sum_card_fiberwise (f := PartialAssignment.free) (t := T) fun ρ hρ => by
    obtain ⟨hW, hS⟩ := mem_filter.1 hρ
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, PartialAssignment.mem_withFree.1 hW⟩,
      hS⟩]
  have hfib (F : Finset (Fin M)) (hF : F ∈ T) :
      #{ρ ∈ (PartialAssignment.withFree (Fin M) N).filter (fun ρ => S ⊆ ρ.free) | ρ.free = F} =
        2 ^ (M - N) := by
    obtain ⟨hFp, hSF⟩ := mem_filter.1 hF
    have heq : {ρ ∈ (PartialAssignment.withFree (Fin M) N).filter (fun ρ => S ⊆ ρ.free) |
        ρ.free = F} = {ρ ∈ PartialAssignment.withFree (Fin M) N | ρ.free = F} := by
      ext ρ
      simp only [mem_filter]
      exact ⟨fun ⟨⟨hW, _⟩, hfree⟩ => ⟨hW, hfree⟩, fun ⟨hW, hfree⟩ => ⟨⟨hW, hfree ▸ hSF⟩, hfree⟩⟩
    rw [heq]
    have hcard := PartialAssignment.card_filter_extensions_free_eq
      (PartialAssignment.empty : PartialAssignment (Fin M)) N
      (by rwa [PartialAssignment.free_empty])
    simpa only [PartialAssignment.free_empty, card_univ, Fintype.card_fin] using hcard
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
  have hT : #T = (M - #S).choose (N - #S) := by
    have h := card_filter_powersetCard_subset S (univ : Finset (Fin M)) N (subset_univ S) hSN
    simpa [T, card_univ, Fintype.card_fin] using h
  rw [hT]

/-- Exact `k = 1` inclusion probability for `withFree (Fin M) N`. -/
private theorem card_filter_withFree_singleton_div (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hNM : N ≤ M) (i : Fin M) :
    (#{ρ ∈ PartialAssignment.withFree (Fin M) N | ({i} : Finset (Fin M)) ⊆ ρ.free} : ℝ) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) = (N : ℝ) / (M : ℝ) := by
  rw [card_filter_withFree_subset {i} (by simpa using hN),
    PartialAssignment.card_withFree, Fintype.card_fin, card_singleton]
  have hstep : M * (M - 1).choose (N - 1) = N * M.choose N := by
    have h := Nat.add_one_mul_choose_eq (M - 1) (N - 1)
    rw [Nat.sub_add_cancel hM, Nat.sub_add_cancel hN] at h
    linarith
  have hstepR : (M : ℝ) * ((M - 1).choose (N - 1) : ℝ) = (N : ℝ) * (M.choose N : ℝ) := by
    exact_mod_cast hstep
  push_cast
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hC0 : (M.choose N : ℝ) ≠ 0 := by
    have : 0 < M.choose N := Nat.choose_pos hNM
    positivity
  have h20 : (2 : ℝ) ^ (M - N) ≠ 0 := by positivity
  field_simp [hM0, hC0, h20]
  linarith

/-- Hypergeometric falling-factorial ratio bound: for `k ≤ N ≤ M`,
`C(M - k, N - k) / C(M, N) ≤ (N / M) ^ k`. -/
private theorem choose_sub_div_choose_le_pow (hM : 1 ≤ M) (hNM : N ≤ M) (k : ℕ) (hkN : k ≤ N) :
    (((M - k).choose (N - k) : ℕ) : ℝ) / (M.choose N : ℝ) ≤ ((N : ℝ) / (M : ℝ)) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero, pow_zero]
    have hC : (0 : ℝ) < (M.choose N : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hNM)
    rw [div_self hC.ne']
  | succ k ih =>
    have hstep : (M - k) * (M - (k + 1)).choose (N - (k + 1)) =
        (N - k) * (M - k).choose (N - k) := by
      have h := Nat.add_one_mul_choose_eq (M - (k + 1)) (N - (k + 1))
      have h1 : M - (k + 1) + 1 = M - k := by omega
      have h2 : N - (k + 1) + 1 = N - k := by omega
      rw [h1, h2] at h
      linarith
    have hstepR : ((M - k : ℕ) : ℝ) * ((M - (k + 1)).choose (N - (k + 1)) : ℝ) =
        ((N - k : ℕ) : ℝ) * ((M - k).choose (N - k) : ℝ) := by
      exact_mod_cast hstep
    have hratio : ((N - k : ℕ) : ℝ) / ((M - k : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
      have hMk_pos : (0 : ℝ) < ((M - k : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
      rw [div_le_div_iff₀ hMk_pos hM_pos]
      have hnat : (N - k) * M ≤ N * (M - k) := by
        have hkM : k ≤ M := by omega
        have h1 : (N - k) * M + k * M = N * M := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : N * (M - k) + N * k = N * M := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hkM]
        have h3 : N * k ≤ k * M := by
          rw [mul_comm N k]
          exact Nat.mul_le_mul_left k hNM
        omega
      exact_mod_cast hnat
    have hMk_pos : (0 : ℝ) < ((M - k : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hC_pos : (0 : ℝ) < (M.choose N : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hNM)
    have heq : (((M - (k + 1)).choose (N - (k + 1)) : ℕ) : ℝ) / (M.choose N : ℝ) =
        (((N - k : ℕ) : ℝ) / ((M - k : ℕ) : ℝ)) *
          ((((M - k).choose (N - k) : ℕ) : ℝ) / (M.choose N : ℝ)) := by
      field_simp [hMk_pos.ne', hC_pos.ne']
      linarith
    rw [heq, pow_succ']
    exact mul_le_mul hratio (ih (by omega)) (by positivity) (by positivity)

/-- Negative-correlation upper bound on subset inclusion probability in `withFree (Fin M) N`:
for every `S : Finset (Fin M)`, `Pr[S ⊆ ρ.free] ≤ (N / M) ^ #S`. -/
private theorem card_filter_withFree_subset_div_le (hM : 1 ≤ M) (hNM : N ≤ M)
    (S : Finset (Fin M)) :
    (#{ρ ∈ PartialAssignment.withFree (Fin M) N | S ⊆ ρ.free} : ℝ) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) ≤ ((N : ℝ) / (M : ℝ)) ^ #S := by
  by_cases hSN : #S ≤ N
  · rw [card_filter_withFree_subset S hSN, PartialAssignment.card_withFree, Fintype.card_fin]
    push_cast
    have h20 : (2 : ℝ) ^ (M - N) ≠ 0 := by positivity
    rw [mul_div_mul_right _ _ h20]
    exact choose_sub_div_choose_le_pow hM hNM #S hSN
  · have hempty : {ρ ∈ PartialAssignment.withFree (Fin M) N | S ⊆ ρ.free} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro ρ hρ
      obtain ⟨hW, hS⟩ := mem_filter.1 hρ
      have hle : #S ≤ #ρ.free := card_le_card hS
      rw [PartialAssignment.mem_withFree.1 hW] at hle
      omega
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    positivity

private theorem joint_prob_subset_eq (S : Finset (Fin M)) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N,
      ∑ ρ₂ : PartialAssignment (Fin M),
        if S ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) =
      (#{ρ₁ ∈ PartialAssignment.withFree (Fin M) N | S ⊆ ρ₁.free} : ℝ) * p ^ #S := by
  have hinner (ρ₁ : PartialAssignment (Fin M)) :
      (∑ ρ₂ : PartialAssignment (Fin M),
        if S ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) =
      if S ⊆ ρ₁.free then p ^ #S else 0 := by
    by_cases h1 : S ⊆ ρ₁.free
    · simp only [free_mergePA, subset_inter_iff, h1, true_and, ↓reduceIte,
        ← Finset.sum_filter, sum_rpWeight_subset]
    · simp only [free_mergePA, subset_inter_iff, h1, false_and, ↓reduceIte, sum_const_zero]
  simp_rw [hinner, ← Finset.sum_filter, sum_const, nsmul_eq_mul]

/-- Joint marginal probability for `S ⊆ (mergePA ρ₁ ρ₂).free` under uniform `ρ₁ ∈ withFree M N`
and `ρ₂ ~ R_p`: at most `(p * N / M) ^ #S`. -/
private theorem joint_prob_subset_le (hM : 1 ≤ M) (hNM : N ≤ M) (hp0 : 0 ≤ p)
    (S : Finset (Fin M)) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N,
      ∑ ρ₂ : PartialAssignment (Fin M),
        if S ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) ≤
      (p * (N : ℝ) / (M : ℝ)) ^ #S := by
  rw [joint_prob_subset_eq, mul_div_right_comm, mul_comm _ (p ^ #S), mul_div_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_left (card_filter_withFree_subset_div_le hM hNM S) (by positivity)

private theorem joint_prob_singleton_eq (hM : 1 ≤ M) (hN : 1 ≤ N) (hNM : N ≤ M) (i : Fin M) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N,
      ∑ ρ₂ : PartialAssignment (Fin M),
        if i ∈ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) = p * (N : ℝ) / (M : ℝ) := by
  simp_rw [← singleton_subset_iff (a := i)]
  rw [joint_prob_subset_eq, card_singleton, pow_one, mul_div_right_comm,
    card_filter_withFree_singleton_div hM hN hNM i]
  ring

/-- First moment of `#(A ∩ (mergePA ρ₁ ρ₂).free)` under uniform `ρ₁ ∈ withFree M N` and
`ρ₂ ~ R_p`: exact value `#A * (p * N / M)`. -/
private theorem joint_expect_card_inter_eq (hM : 1 ≤ M) (hN : 1 ≤ N) (hNM : N ≤ M)
    (A : Finset (Fin M)) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N, ∑ ρ₂ : PartialAssignment (Fin M),
        rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ)) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) =
      (#A : ℝ) * (p * (N : ℝ) / (M : ℝ)) := by
  let W := PartialAssignment.withFree (Fin M) N
  have hcard (ρ : PartialAssignment (Fin M)) :
      (#(A ∩ ρ.free) : ℝ) = ∑ i ∈ A, if i ∈ ρ.free then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
  simp_rw [hcard, Finset.mul_sum]
  have hswap : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
      ∑ i ∈ A, rpWeight p ρ₂ * if i ∈ (mergePA ρ₁ ρ₂).free then (1 : ℝ) else 0) =
      ∑ i ∈ A, ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
        if i ∈ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0 := by
    sum_ring [mul_ite, mul_one, mul_zero]
  rw [hswap, Finset.sum_div]
  calc ∑ i ∈ A, (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
          if i ∈ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) / (#W : ℝ)
      = ∑ _i ∈ A, (p * (N : ℝ) / (M : ℝ)) :=
        sum_congr rfl fun i _ => joint_prob_singleton_eq hM hN hNM i
    _ = (#A : ℝ) * (p * (N : ℝ) / (M : ℝ)) := by rw [sum_const, nsmul_eq_mul]

/-- Negative-correlation second-moment bound for `#(A ∩ (mergePA ρ₁ ρ₂).free)`:
`𝔼[X²] ≤ μ + μ²`, where `μ = #A * (p * N / M)`. -/
private theorem joint_expect_card_inter_sq_le (hM : 1 ≤ M) (hN : 1 ≤ N) (hNM : N ≤ M)
    (hp0 : 0 ≤ p) (A : Finset (Fin M)) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N, ∑ ρ₂ : PartialAssignment (Fin M),
        rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) ^ 2) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) ≤
      (#A : ℝ) * (p * (N : ℝ) / (M : ℝ)) + ((#A : ℝ) * (p * (N : ℝ) / (M : ℝ))) ^ 2 := by
  let W := PartialAssignment.withFree (Fin M) N
  let q : ℝ := p * (N : ℝ) / (M : ℝ)
  let μ : ℝ := (#A : ℝ) * q
  -- Decompose `X²` into diagonal (`X`) and ordered off-diagonal pair indicators.
  have hsq (ρ : PartialAssignment (Fin M)) :
      (#(A ∩ ρ.free) : ℝ) ^ 2 = (#(A ∩ ρ.free) : ℝ) +
        ∑ i ∈ A, ∑ j ∈ A.erase i, if ({i, j} : Finset (Fin M)) ⊆ ρ.free then (1 : ℝ) else 0 := by
    have h1 : (#(A ∩ ρ.free) : ℝ) = ∑ i ∈ A, if i ∈ ρ.free then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1
    rw [h1, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_sum_erase _ _ hi]
    congr 1
    · split_ifs <;> ring
    · refine sum_congr rfl fun j _ => ?_
      have hsub : ({i, j} : Finset (Fin M)) ⊆ ρ.free ↔ i ∈ ρ.free ∧ j ∈ ρ.free := by
        simp [insert_subset_iff]
      by_cases hi' : i ∈ ρ.free <;> by_cases hj' : j ∈ ρ.free <;> simp [hsub, hi', hj']
  simp_rw [hsq, mul_add, sum_add_distrib, add_div]
  rw [joint_expect_card_inter_eq hM hN hNM A]
  refine add_le_add le_rfl ?_
  -- Apply negative correlation `Pr[{i, j} ⊆ free] ≤ q²` to each off-diagonal pair.
  have hoff_swap : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
      rpWeight p ρ₂ * ∑ i ∈ A, ∑ j ∈ A.erase i,
        if ({i, j} : Finset (Fin M)) ⊆ (mergePA ρ₁ ρ₂).free then (1 : ℝ) else 0) =
      ∑ i ∈ A, ∑ j ∈ A.erase i, ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
        if ({i, j} : Finset (Fin M)) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0 := by
    sum_ring [mul_ite, mul_one, mul_zero]
  rw [hoff_swap, Finset.sum_div]
  calc ∑ i ∈ A, (∑ j ∈ A.erase i, ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
          if ({i, j} : Finset (Fin M)) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
          (#W : ℝ)
      = ∑ i ∈ A, ∑ j ∈ A.erase i, (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
          if ({i, j} : Finset (Fin M)) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
          (#W : ℝ) := sum_congr rfl fun _ _ => Finset.sum_div _ _ _
    _ ≤ ∑ i ∈ A, ∑ _j ∈ A.erase i, q ^ 2 := sum_le_sum fun i _ => sum_le_sum fun j hj => by
        have hle := joint_prob_subset_le hM hNM hp0 ({i, j} : Finset (Fin M))
        rwa [card_pair (mem_erase.1 hj).1.symm] at hle
    _ ≤ ∑ _i ∈ A, ∑ _j ∈ A, q ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset i A)
          fun _ _ _ => by positivity
    _ = μ ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]
        dsimp only [μ, q]
        ring

/-- Chebyshev concentration for `#(A ∩ (mergePA ρ₁ ρ₂).free)` around `μ = #A * (p * N / M)`:
by negative correlation `Var ≤ μ`, so `Pr[|X - μ| ≥ μ / 5] ≤ 25 / μ`. -/
private theorem joint_prob_abs_card_inter_ge_le (hM : 1 ≤ M) (hN : 1 ≤ N) (hNM : N ≤ M)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin M))
    (hμ : 0 < (#A : ℝ) * (p * (N : ℝ) / (M : ℝ))) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N, ∑ ρ₂ : PartialAssignment (Fin M),
        if (#A : ℝ) * (p * (N : ℝ) / (M : ℝ)) / 5 ≤
            |(#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - (#A : ℝ) * (p * (N : ℝ) / (M : ℝ))|
          then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) ≤
      25 / ((#A : ℝ) * (p * (N : ℝ) / (M : ℝ))) := by
  let W := PartialAssignment.withFree (Fin M) N
  let μ : ℝ := (#A : ℝ) * (p * (N : ℝ) / (M : ℝ))
  have hWpos : (0 : ℝ) < (#W : ℝ) := by
    have hcard_pos : 0 < #W := by
      rw [PartialAssignment.card_withFree, Fintype.card_fin]
      exact Nat.mul_pos (Nat.choose_pos hNM) (by positivity)
    exact Nat.cast_pos.2 hcard_pos
  -- Bound the variance `𝔼[(X - μ)²] ≤ μ` from the first and second moments.
  have hEX : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
      rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ)) / (#W : ℝ) = μ :=
    joint_expect_card_inter_eq hM hN hNM (p := p) A
  have hEX2 : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
      rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) ^ 2) / (#W : ℝ) ≤ μ + μ ^ 2 :=
    joint_expect_card_inter_sq_le hM hN hNM hp0 A
  have htot : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M), rpWeight p ρ₂) / (#W : ℝ) = 1 := by
    simp_rw [sum_rpWeight p, sum_const, nsmul_eq_mul, mul_one, div_self hWpos.ne']
  have hvar : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
      rpWeight p ρ₂ * ((#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ) ^ 2) / (#W : ℝ) ≤ μ := by
    have hexp : ∀ ρ₁ ρ₂, rpWeight p ρ₂ * ((#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ) ^ 2 =
        rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) ^ 2 -
          2 * μ * (rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ)) +
          μ ^ 2 * rpWeight p ρ₂ := fun _ _ => by ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, add_div, sub_div,
      mul_div_assoc, hEX, htot]
    linarith
  -- Apply Markov's inequality to `(X - μ)²`.
  have hmarkov : (μ / 5) ^ 2 *
      ((∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
          if μ / 5 ≤ |(#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ| then
            rpWeight p ρ₂ else 0) / (#W : ℝ)) ≤
      (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
        rpWeight p ρ₂ * ((#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ) ^ 2) / (#W : ℝ) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun ρ₁ _ => ?_) hWpos.le
    rw [Finset.mul_sum]
    refine sum_le_sum fun ρ₂ _ => ?_
    have hw : 0 ≤ rpWeight p ρ₂ := rpWeight_nonneg hp0 hp1 ρ₂
    split_ifs with hge
    · have hsq : (μ / 5) ^ 2 ≤ ((#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ) ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hge 2).trans_eq (sq_abs _)
      nlinarith
    · rw [mul_zero]
      exact mul_nonneg hw (sq_nonneg _)
  have hle := hmarkov.trans hvar
  rw [le_div_iff₀ hμ]
  have hμ2 : 0 < (μ / 5) ^ 2 := by positivity
  nlinarith

end SubsetInclusion

/-! ### Difference multiplicity via parity classes and `GoodGeom` -/

section DiffMultAndGoodGeom

variable {a : ℕ}

/-- Indices `j : Fin a` with `j + Δ < a` in parity class `b` of `⌊j / Δ⌋`. -/
private def parityClass (a Δ b : ℕ) : Finset (Fin a) :=
  univ.filter fun j : Fin a => j.val + Δ < a ∧ (j.val / Δ) % 2 = b

/-- The shifted pair `{a + j, a + j + Δ}` inside the `y`-half of `Fin (2 * a)`. -/
private def shiftPair (a Δ : ℕ) (j : Fin a) : Finset (Fin (2 * a)) :=
  if h : j.val + Δ < a then {⟨a + j.val, by omega⟩, ⟨a + (j.val + Δ), by omega⟩} else ∅

private theorem card_shiftPair {Δ b : ℕ} (hΔ1 : 1 ≤ Δ) {j : Fin a} (hj : j ∈ parityClass a Δ b) :
    #(shiftPair a Δ j) = 2 := by
  have hlt : j.val + Δ < a := (mem_filter.1 hj).2.1
  simp only [shiftPair, dite_eq_left hlt]
  refine card_pair fun hEq => ?_
  have := Fin.mk.inj hEq
  omega

private theorem disjoint_shiftPair {Δ b : ℕ} (hΔ1 : 1 ≤ Δ) {j₁ j₂ : Fin a}
    (h1 : j₁ ∈ parityClass a Δ b) (h2 : j₂ ∈ parityClass a Δ b) (hne : j₁ ≠ j₂) :
    Disjoint (shiftPair a Δ j₁) (shiftPair a Δ j₂) := by
  obtain ⟨hlt1, hpar1⟩ := (mem_filter.1 h1).2
  obtain ⟨hlt2, hpar2⟩ := (mem_filter.1 h2).2
  simp only [shiftPair, dite_eq_left hlt1, dite_eq_left hlt2]
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  have hneq_val : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  have h12 : j₁.val + Δ ≠ j₂.val := fun heq => by
    have hdiv : j₂.val / Δ = j₁.val / Δ + 1 := by
      rw [← heq, Nat.add_div_right _ (by omega)]
    omega
  have h21 : j₂.val + Δ ≠ j₁.val := fun heq => by
    have hdiv : j₁.val / Δ = j₂.val / Δ + 1 := by
      rw [← heq, Nat.add_div_right _ (by omega)]
    omega
  simp only [mem_insert, mem_singleton] at hk1 hk2
  rcases hk1 with rfl | rfl <;> rcases hk2 with hEq | hEq <;>
    have := Fin.mk.inj hEq <;> omega

/-- If `2 * D₀ ≤ diffMult (freeY ρ) Δ`, then one of the two parity classes contains a `D₀`-subset
whose shifted pairs all lie in `ρ.free`. -/
private theorem exists_parity_subset_of_diffMult_ge {Δ D₀ : ℕ}
    (ρ : PartialAssignment (Fin (2 * a))) (hge : 2 * D₀ ≤ diffMult (freeY ρ) Δ) :
    ∃ b ∈ ({0, 1} : Finset ℕ), ∃ T ∈ (parityClass a Δ b).powersetCard D₀,
      T.biUnion (shiftPair a Δ) ⊆ ρ.free := by
  let G := (freeY ρ).filter fun j : Fin a => ∃ h : j.val + Δ < a, ⟨j.val + Δ, h⟩ ∈ freeY ρ
  have hG_part : G = (G ∩ parityClass a Δ 0) ∪ (G ∩ parityClass a Δ 1) := by
    ext j
    simp only [mem_union, mem_inter, G, parityClass, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hj, hlt, hjΔ⟩
      rcases Nat.mod_two_eq_zero_or_one (j.val / Δ) with h0 | h1
      · exact Or.inl ⟨⟨hj, hlt, hjΔ⟩, hlt, h0⟩
      · exact Or.inr ⟨⟨hj, hlt, hjΔ⟩, hlt, h1⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  have hsum : 2 * D₀ ≤ #(G ∩ parityClass a Δ 0) + #(G ∩ parityClass a Δ 1) :=
    hge.trans ((congrArg card hG_part).trans_le (card_union_le _ _))
  have hex_b : ∃ b ∈ ({0, 1} : Finset ℕ), D₀ ≤ #(G ∩ parityClass a Δ b) := by
    by_cases h0 : D₀ ≤ #(G ∩ parityClass a Δ 0)
    · exact ⟨0, by simp, h0⟩
    · exact ⟨1, by simp, by omega⟩
  obtain ⟨b, hb, hGb⟩ := hex_b
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hGb
  refine ⟨b, hb, T, mem_powersetCard.2 ⟨hTsub.trans inter_subset_right, hTcard⟩, fun k hk => ?_⟩
  obtain ⟨j, hjT, hkj⟩ := mem_biUnion.1 hk
  have hjG : j ∈ G := (mem_inter.1 (hTsub hjT)).1
  have hlt : j.val + Δ < a := (mem_filter.1 (mem_inter.1 (hTsub hjT)).2).2.1
  obtain ⟨hjY, _, hjΔY⟩ := mem_filter.1 hjG
  simp only [shiftPair, dite_eq_left hlt, mem_insert, mem_singleton] at hkj
  rcases hkj with rfl | rfl
  · exact PartialAssignment.mem_free.2 (mem_filter.1 hjY).2
  · exact PartialAssignment.mem_free.2 (mem_filter.1 hjΔY).2

/-- For a fixed shift `1 ≤ Δ < a`, bounding `Pr[diffMult (freeY (mergePA ρ₁ ρ₂)) Δ ≥ 2 * D₀]`
by partitioning `{j | j + Δ < a}` into two parity classes of pairwise-disjoint pairs `{j, j + Δ}`
and union-bounding over `D₀`-subsets of each class. -/
private theorem joint_prob_diffMult_ge_le {N D₀ : ℕ} {p : ℝ} (ha : 1 ≤ a) (hN : N ≤ 2 * a)
    (hD₀ : 1 ≤ D₀) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmD : 3 * (p * (N : ℝ)) ^ 2 ≤ 2 * (a : ℝ) * (D₀ : ℝ))
    {Δ : ℕ} (hΔ1 : 1 ≤ Δ) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin (2 * a)) N, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if 2 * D₀ ≤ diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin (2 * a)) N) : ℝ) ≤
      2 * (1 / 2 : ℝ) ^ D₀ := by
  let W := PartialAssignment.withFree (Fin (2 * a)) N
  have hWpos : (0 : ℝ) < (#W : ℝ) := Nat.cast_pos.2 (by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hN) (by positivity))
  -- Pointwise union bound over `D₀`-subsets of the two parity classes.
  have hpoint (ρ₁ ρ₂ : PartialAssignment (Fin (2 * a))) :
      (if 2 * D₀ ≤ diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) ≤
      ∑ b ∈ ({0, 1} : Finset ℕ), ∑ T ∈ (parityClass a Δ b).powersetCard D₀,
        if T.biUnion (shiftPair a Δ) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0 := by
    have hw : 0 ≤ rpWeight p ρ₂ := rpWeight_nonneg hp0 hp1 ρ₂
    have hnn : ∀ T' : Finset (Fin a),
        0 ≤ if T'.biUnion (shiftPair a Δ) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0 :=
      fun _ => by split_ifs <;> linarith
    split_ifs with hge
    · obtain ⟨b, hb, T, hT, hsub⟩ := exists_parity_subset_of_diffMult_ge (mergePA ρ₁ ρ₂) hge
      have h1 := single_le_sum (s := (parityClass a Δ b).powersetCard D₀) (fun T' _ => hnn T') hT
      rw [ite_eq_left hsub] at h1
      exact h1.trans (single_le_sum (s := ({0, 1} : Finset ℕ))
        (f := fun b => ∑ T' ∈ (parityClass a Δ b).powersetCard D₀,
          if T'.biUnion (shiftPair a Δ) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0)
        (fun _ _ => Finset.sum_nonneg fun T' _ => hnn T') hb)
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun T' _ => hnn T'
  -- Average the pointwise union bound and apply negative correlation to each size-`2 * D₀` union.
  have hunion :
      (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if 2 * D₀ ≤ diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) / (#W : ℝ) ≤
      ∑ b ∈ ({0, 1} : Finset ℕ), ∑ _T ∈ (parityClass a Δ b).powersetCard D₀,
        (p * (N : ℝ) / (2 * (a : ℝ))) ^ (2 * D₀) := by
    calc _ ≤ (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
            ∑ b ∈ ({0, 1} : Finset ℕ), ∑ T ∈ (parityClass a Δ b).powersetCard D₀,
              if T.biUnion (shiftPair a Δ) ⊆ (mergePA ρ₁ ρ₂).free then
                rpWeight p ρ₂ else 0) / (#W : ℝ) :=
          div_le_div_of_nonneg_right
            (sum_le_sum fun ρ₁ _ => sum_le_sum fun ρ₂ _ => hpoint ρ₁ ρ₂) hWpos.le
      _ = ∑ b ∈ ({0, 1} : Finset ℕ), ∑ T ∈ (parityClass a Δ b).powersetCard D₀,
            (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
              if T.biUnion (shiftPair a Δ) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
              (#W : ℝ) := by
          sum_ring
      _ ≤ _ := by
          refine sum_le_sum fun b _ => sum_le_sum fun T hT => ?_
          obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.1 hT
          have hcardU : #(T.biUnion (shiftPair a Δ)) = 2 * D₀ := by
            rw [card_biUnion fun j₁ hj₁ j₂ hj₂ hne =>
                disjoint_shiftPair hΔ1 (hTsub hj₁) (hTsub hj₂) hne,
              sum_congr rfl fun j hj => card_shiftPair hΔ1 (hTsub hj),
              sum_const, smul_eq_mul, hTcard, mul_comm]
          have hle := joint_prob_subset_le (M := 2 * a) (N := N) (by omega) hN hp0
            (T.biUnion (shiftPair a Δ))
          simpa only [hcardU, Nat.cast_mul, Nat.cast_ofNat] using hle
  -- Bound the binomial sum by `2 * (1 / 2) ^ D₀` using `C(a, D₀) ≤ (3a / D₀)^D₀`.
  have hbase : (3 * (a : ℝ) / (D₀ : ℝ)) * (p * (N : ℝ) / (2 * (a : ℝ))) ^ 2 ≤ 1 / 2 := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha
    have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.2 (by omega)
    calc (3 * (a : ℝ) / (D₀ : ℝ)) * (p * (N : ℝ) / (2 * (a : ℝ))) ^ 2
        = 3 * (p * (N : ℝ)) ^ 2 / (4 * (a : ℝ) * (D₀ : ℝ)) := by
          field_simp [ha_pos.ne', hD0_pos.ne']
          ring
      _ ≤ 2 * (a : ℝ) * (D₀ : ℝ) / (4 * (a : ℝ) * (D₀ : ℝ)) :=
          div_le_div_of_nonneg_right hmD (by positivity)
      _ = 1 / 2 := by
          field_simp [ha_pos.ne', hD0_pos.ne']
          ring
  refine hunion.trans ?_
  calc ∑ b ∈ ({0, 1} : Finset ℕ), ∑ _T ∈ (parityClass a Δ b).powersetCard D₀,
          (p * (N : ℝ) / (2 * (a : ℝ))) ^ (2 * D₀)
      = ∑ b ∈ ({0, 1} : Finset ℕ),
          ((#(parityClass a Δ b)).choose D₀ : ℝ) * (p * (N : ℝ) / (2 * (a : ℝ))) ^ (2 * D₀) :=
        sum_congr rfl fun _ _ => by rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ ∑ _b ∈ ({0, 1} : Finset ℕ), (1 / 2 : ℝ) ^ D₀ := sum_le_sum fun b _ => by
        have hch : ((#(parityClass a Δ b)).choose D₀ : ℝ) ≤ (3 * (a : ℝ) / (D₀ : ℝ)) ^ D₀ := by
          have hPa : #(parityClass a Δ b) ≤ a :=
            (card_le_univ (parityClass a Δ b)).trans (by rw [Fintype.card_fin])
          exact (Nat.cast_le.2 (Nat.choose_le_choose D₀ hPa)).trans
            (Nat.choose_le_three_mul_div_pow a D₀)
        calc ((#(parityClass a Δ b)).choose D₀ : ℝ) * (p * (N : ℝ) / (2 * (a : ℝ))) ^ (2 * D₀)
            ≤ (3 * (a : ℝ) / (D₀ : ℝ)) ^ D₀ * ((p * (N : ℝ) / (2 * (a : ℝ))) ^ 2) ^ D₀ := by
              rw [← pow_mul]
              exact mul_le_mul_of_nonneg_right hch (by positivity)
          _ = ((3 * (a : ℝ) / (D₀ : ℝ)) * (p * (N : ℝ) / (2 * (a : ℝ))) ^ 2) ^ D₀ :=
              (mul_pow _ _ D₀).symm
          _ ≤ (1 / 2 : ℝ) ^ D₀ := pow_le_pow_left₀ (by positivity) hbase D₀
    _ = 2 * (1 / 2 : ℝ) ^ D₀ := by
        rw [sum_const, card_pair (by norm_num : (0 : ℕ) ≠ 1), nsmul_eq_mul]
        norm_num

/-- Good free-coordinate geometry for a combined restriction `ρ` on `Fin (2 * a)`: balanced `x`-
and `y`-free sets around `m / 2` and difference multiplicity at most `2 * D₀`. -/
structure GoodGeom (m : ℝ) (D₀ : ℕ) (ρ : PartialAssignment (Fin (2 * a))) : Prop where
  /-- The `x`-half free set has cardinality within `m / 5` of `m / 2`. -/
  freeX_close : |(#(freeX ρ) : ℝ) - m / 2| < m / 5
  /-- The `y`-half free set has cardinality within `m / 5` of `m / 2`. -/
  freeY_close : |(#(freeY ρ) : ℝ) - m / 2| < m / 5
  /-- Every positive shift `Δ < a` has difference multiplicity at most `2 * D₀` in `freeY ρ`. -/
  diffMult_le : ∀ Δ : ℕ, 1 ≤ Δ → Δ < a → diffMult (freeY ρ) Δ ≤ 2 * D₀

/-- Deviation bound for the free coordinates in either half (`freeX` or `freeY`) embedded via
`e : Fin a ↪ Fin (2 * a)`. -/
private theorem joint_prob_freeHalf_dev_le {N : ℕ} {p : ℝ} (ha : 1 ≤ a) (hN1 : 1 ≤ N)
    (hN_le : N ≤ 2 * a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm_ge : 20000 ≤ p * (N : ℝ)) (e : Fin a ↪ Fin (2 * a)) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin (2 * a)) N, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if (p * (N : ℝ) / 2) / 5 ≤
            |(#(univ.filter fun i : Fin a => (mergePA ρ₁ ρ₂) (e i) = none) : ℝ) -
              p * (N : ℝ) / 2| then
          rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin (2 * a)) N) : ℝ) ≤ 1 / 400 := by
  let m : ℝ := p * (N : ℝ)
  let A : Finset (Fin (2 * a)) := univ.map e
  have hA_card : #A = a := by simp only [A, card_map, card_univ, Fintype.card_fin]
  have hcard_eq (ρ : PartialAssignment (Fin (2 * a))) :
      #(univ.filter fun i : Fin a => ρ (e i) = none) = #(A ∩ ρ.free) := by
    rw [← card_map e]
    congr 1
    ext k
    simp only [mem_map, mem_inter, A, mem_filter, mem_univ, true_and, PartialAssignment.mem_free]
    exact ⟨fun ⟨i, hi, heq⟩ => ⟨⟨i, heq⟩, heq ▸ hi⟩,
      fun ⟨⟨i, heq⟩, hi⟩ => ⟨i, heq ▸ hi, heq⟩⟩
  have hμA : (#A : ℝ) * (p * (N : ℝ) / ((2 * a : ℕ) : ℝ)) = m / 2 := by
    rw [hA_card]
    push_cast
    have ha0 : (a : ℝ) ≠ 0 := by positivity
    dsimp only [m]
    field_simp [ha0]
  have hμ_pos : 0 < (#A : ℝ) * (p * (N : ℝ) / ((2 * a : ℕ) : ℝ)) := by
    rw [hμA]
    linarith
  have h := joint_prob_abs_card_inter_ge_le (M := 2 * a) (N := N) (by omega) hN1
    hN_le hp0 hp1 A hμ_pos
  simp only [hμA, ← hcard_eq] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

open scoped Classical in
/-- Event-2 probability bound: under uniform `ρ₁ ∈ withFree (Fin (2 * a)) N` and `ρ₂ ~ R_p`,
`Pr[¬ GoodGeom (p * N) D₀ (mergePA ρ₁ ρ₂)] ≤ 1 / 100`. -/
theorem joint_prob_not_goodGeom_le {N D₀ : ℕ} {p : ℝ} (ha : 1 ≤ a) (hN1 : 1 ≤ N)
    (hN_le : N ≤ 2 * a) (hD₀ : 1 ≤ D₀) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm_ge : 20000 ≤ p * (N : ℝ))
    (hmD : 3 * (p * (N : ℝ)) ^ 2 ≤ 2 * (a : ℝ) * (D₀ : ℝ))
    (hD₀_pow : 400 * a ≤ 2 ^ D₀) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin (2 * a)) N, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if ¬ GoodGeom (p * (N : ℝ)) D₀ (mergePA ρ₁ ρ₂) then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin (2 * a)) N) : ℝ) ≤
      1 / 100 := by
  let W := PartialAssignment.withFree (Fin (2 * a)) N
  let m : ℝ := p * (N : ℝ)
  have hWpos : (0 : ℝ) < (#W : ℝ) := by
    have hcard_pos : 0 < #W := by
      rw [PartialAssignment.card_withFree, Fintype.card_fin]
      exact Nat.mul_pos (Nat.choose_pos hN_le) (by positivity)
    exact Nat.cast_pos.2 hcard_pos
  -- Bound the two half-deviation events (`freeX` and `freeY`) by `1 / 400` each.
  have hbx : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      if (m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then
        rpWeight p ρ₂ else 0) / (#W : ℝ) ≤ 1 / 400 :=
    joint_prob_freeHalf_dev_le ha hN1 hN_le hp0 hp1 hm_ge
      ⟨fun i : Fin a => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hby : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      if (m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then
        rpWeight p ρ₂ else 0) / (#W : ℝ) ≤ 1 / 400 :=
    joint_prob_freeHalf_dev_le ha hN1 hN_le hp0 hp1 hm_ge
      ⟨fun j : Fin a => ⟨a + j.val, by omega⟩, fun _ _ h => Fin.ext (by
        have hval := Fin.mk.inj h
        omega)⟩
  -- Bound each shift `Δ ∈ [1, a)` by `1 / (200 * a)`.
  have hbd (Δ : ℕ) (hΔ1 : 1 ≤ Δ) :
      (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then
          rpWeight p ρ₂ else 0) / (#W : ℝ) ≤ 1 / (200 * (a : ℝ)) := by
    have h1 := joint_prob_diffMult_ge_le ha hN_le hD₀ hp0 hp1 hmD hΔ1
    have hmono : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
          if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) / (#W : ℝ) ≤
        (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
          if 2 * D₀ ≤ diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) / (#W : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun ρ₁ _ => sum_le_sum fun ρ₂ _ => by
        have hw := rpWeight_nonneg hp0 hp1 ρ₂
        split_ifs <;> first | exact le_rfl | exact hw | omega) hWpos.le
    refine (hmono.trans h1).trans ?_
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    cast_linarith
  -- Combine the bad events pointwise via a union bound.
  have hpoint (ρ₁ ρ₂ : PartialAssignment (Fin (2 * a))) :
      (if ¬ GoodGeom m D₀ (mergePA ρ₁ ρ₂) then rpWeight p ρ₂ else 0) ≤
      (if (m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then rpWeight p ρ₂ else 0) +
      (if (m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then rpWeight p ρ₂ else 0) +
      ∑ Δ ∈ Ico 1 a,
        if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0 := by
    have hw := rpWeight_nonneg hp0 hp1 ρ₂
    have hnn : ∀ (P : Prop) [Decidable P], 0 ≤ if P then rpWeight p ρ₂ else 0 := fun _ _ => by
      split_ifs <;> linarith
    have hnn3 : 0 ≤ ∑ Δ ∈ Ico 1 a,
        if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0 :=
      Finset.sum_nonneg fun _ _ => hnn _
    by_cases hgood : GoodGeom m D₀ (mergePA ρ₁ ρ₂)
    · rw [ite_eq_right (not_not.2 hgood)]
      linarith only [hnn ((m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|),
        hnn ((m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|), hnn3]
    · rw [ite_eq_left hgood]
      by_cases hx : m / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|
      · have heq1 : (if (m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then
            rpWeight p ρ₂ else 0) = rpWeight p ρ₂ := ite_eq_left (by linarith only [hx, hm_ge])
        linarith only [heq1, hnn ((m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|), hnn3]
      · push Not at hx
        by_cases hy : m / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|
        · have heq2 : (if (m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then
              rpWeight p ρ₂ else 0) = rpWeight p ρ₂ := ite_eq_left (by linarith only [hy, hm_ge])
          linarith only [hnn ((m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|), heq2, hnn3]
        · push Not at hy
          have hbadD : ¬ ∀ Δ : ℕ, 1 ≤ Δ → Δ < a → diffMult (freeY (mergePA ρ₁ ρ₂)) Δ ≤ 2 * D₀ :=
            fun hD => hgood ⟨hx, hy, hD⟩
          push Not at hbadD
          obtain ⟨Δ, hΔ1, hΔa, hgt⟩ := hbadD
          have hle := single_le_sum (s := Ico 1 a)
            (f := fun Δ => if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then
              rpWeight p ρ₂ else 0) (fun _ _ => hnn _) (mem_Ico.2 ⟨hΔ1, hΔa⟩)
          rw [ite_eq_left hgt] at hle
          linarith only [hle, hnn ((m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|),
            hnn ((m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|)]
  -- Sum over `(ρ₁, ρ₂)` and combine `1/400 + 1/400 + 1/200 = 1/100`.
  have hdiv := div_le_div_of_nonneg_right
    (sum_le_sum fun ρ₁ (_ : ρ₁ ∈ W) => sum_le_sum fun ρ₂ (_ : ρ₂ ∈ univ) => hpoint ρ₁ ρ₂) hWpos.le
  simp_rw [sum_add_distrib, add_div] at hdiv
  have hΔsum : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)), ∑ Δ ∈ Ico 1 a,
        if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) / (#W : ℝ) ≤
      1 / 200 := by
    simp_rw [Finset.sum_comm (s := univ) (t := Ico 1 a)]
    rw [Finset.sum_comm, Finset.sum_div]
    calc _ ≤ ∑ _Δ ∈ Ico 1 a, (1 / (200 * (a : ℝ))) :=
          sum_le_sum fun Δ hΔ => hbd Δ (mem_Ico.1 hΔ).1
      _ = ((a - 1 : ℕ) : ℝ) * (1 / (200 * (a : ℝ))) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (a : ℝ) * (1 / (200 * (a : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le a 1) (by positivity)
      _ = 1 / 200 := by
          have ha0 : (a : ℝ) ≠ 0 := by positivity
          field_simp [ha0]
  linarith only [hdiv, hbx, hby, hΔsum]

end DiffMultAndGoodGeom

end Cslib.Circuits.Boolean.AC0ShortPointList
