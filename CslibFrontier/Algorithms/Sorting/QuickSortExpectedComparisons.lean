/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.NumberTheory.Harmonic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Pairwise Comparisons of Randomized QuickSort

Combinatorial analysis of the exact expected number of element comparisons performed by randomized
QuickSort under a uniformly random pivot priority permutation `π : Equiv.Perm (Fin n)`.

Two elements of ranks `i < j` are compared during QuickSort if and only if either `i` or `j` is the
first element chosen as a pivot from the closed interval `{i, i + 1, ..., j}`. By symmetry of
permutations on that interval, this holds for exactly `2 * n! / (j - i + 1)` permutations, yielding
the exact expectation `2 * (n + 1) * H_n - 4 * n`.

## Main definitions

* `Cslib.Algorithms.Sorting.quicksortCompared`: predicate characterizing when elements of
  ranks `i` and `j` are compared under pivot ordering `π`.
* `Cslib.Algorithms.Sorting.quicksortComparisons`: total pairwise comparisons under `π`.

## Main results

* `Cslib.Algorithms.Sorting.quicksort_pair_compared_card`: for `i < j`, exactly
  `2 * n! / (j - i + 1)` permutations compare `i` and `j`.
* `Cslib.Algorithms.Sorting.quicksort_expected_comparisons`: the uniform average of
  `quicksortComparisons π` over `Equiv.Perm (Fin n)` equals `2 * (n + 1) * H_n - 4 * n`.
-/

public section

namespace Cslib.Algorithms.Sorting

open scoped BigOperators

/-- Under pivot priority ordering `π : Equiv.Perm (Fin n)` (smaller `π k` means `k` is chosen as
pivot earlier), elements `i` and `j` (`i ≤ j`) are compared iff `i` or `j` has the smallest pivot
time among `{i, i + 1, ..., j}`. -/
@[expose] def quicksortCompared {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  (∀ k : Fin n, i ≤ k → k ≤ j → π i ≤ π k) ∨
  (∀ k : Fin n, i ≤ k → k ≤ j → π j ≤ π k)

instance instDecidableQuicksortCompared {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    Decidable (quicksortCompared π i j) := by
  unfold quicksortCompared
  infer_instance

/-- Total number of pairwise comparisons performed by randomized QuickSort under pivot ordering
`π : Equiv.Perm (Fin n)`. -/
@[expose] def quicksortComparisons {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
    p.1 < p.2 ∧ quicksortCompared π p.1 p.2).card

/-- Exact pairwise comparison count: among all `n!` pivot orderings `π`, elements `i < j` are
compared in exactly `2 * n! / (j - i + 1)` permutations. -/
theorem quicksort_pair_compared_card {n : ℕ} {i j : Fin n} (hij : i < j) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ quicksortCompared π i j).card *
      (j.val - i.val + 1) = 2 * n.factorial := by
  let S : Finset (Fin n) := Finset.Icc i j
  have hS_card : S.card = j.val - i.val + 1 := by
    have hbij : S.card = (Finset.Icc i.val j.val).card := by
      refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
      · intro x hx
        simp only [S, Finset.mem_Icc] at hx ⊢
        exact ⟨hx.1, hx.2⟩
      · intro x₁ _ x₂ _ h
        exact Fin.ext h
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        exact ⟨⟨m, by omega⟩, Finset.mem_Icc.mpr ⟨hm.1, hm.2⟩, rfl⟩
    rw [hbij, Nat.card_Icc]
    omega
  let isMin (a : Fin n) (π : Equiv.Perm (Fin n)) : Prop :=
    ∀ k ∈ S, π a ≤ π k
  have : ∀ a, DecidablePred (isMin a) := fun a π ↦ by
    unfold isMin; infer_instance
  let A (a : Fin n) : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (isMin a)
  have hsame : ∀ a ∈ S, ∀ b ∈ S, (A a).card = (A b).card := by
    intro a ha b hb
    refine Finset.card_bij (fun π _ ↦ π * Equiv.swap a b) ?_ ?_ ?_
    · intro π hπ
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, isMin] at hπ ⊢
      intro k hk
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hswap_mem : Equiv.swap a b k ∈ S := by
        by_cases hka : k = a
        · subst hka; simpa using hb
        · by_cases hkb : k = b
          · subst hkb; simpa using ha
          · rwa [Equiv.swap_apply_of_ne_of_ne hka hkb]
      exact hπ _ hswap_mem
    · intro π₁ _ π₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * Equiv.swap a b, ?_, by simp [mul_assoc]⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, isMin] at hσ ⊢
      intro k hk
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have hswap_mem : Equiv.swap a b k ∈ S := by
        by_cases hka : k = a
        · subst hka; simpa using hb
        · by_cases hkb : k = b
          · subst hkb; simpa using ha
          · rwa [Equiv.swap_apply_of_ne_of_ne hka hkb]
      exact hσ _ hswap_mem
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n)) A := by
    intro a ha b hb hab
    change Disjoint (A a) (A b)
    rw [Finset.disjoint_left]
    intro π hπa hπb
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, isMin] at hπa hπb
    have hle1 : π a ≤ π b := hπa b hb
    have hle2 : π b ≤ π a := hπb a ha
    exact hab (π.injective (le_antisymm hle1 hle2))
  have hbiUnion : S.biUnion A = Finset.univ := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    have hSne : S.Nonempty := ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij.le⟩⟩
    obtain ⟨a, haS, hamin⟩ := S.exists_min_image π hSne
    exact ⟨a, haS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hamin⟩⟩
  have htotal : S.card * (A i).card = n.factorial := by
    have h1 : (S.biUnion A).card = ∑ a ∈ S, (A a).card := Finset.card_biUnion hdisj
    rw [hbiUnion, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    have h2 : ∑ a ∈ S, (A a).card = ∑ _a ∈ S, (A i).card :=
      Finset.sum_congr rfl fun a ha ↦ hsame a ha i (Finset.mem_Icc.mpr ⟨le_rfl, hij.le⟩)
    rw [h2, Finset.sum_const, smul_eq_mul] at h1
    exact h1.symm
  have hfilter_eq :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ quicksortCompared π i j) = A i ∪ A j := by
    ext π
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp [isMin, quicksortCompared, S, and_imp]
  have hdisj_ij : Disjoint (A i) (A j) :=
    hdisj (Finset.mem_Icc.mpr ⟨le_rfl, hij.le⟩) (Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩)
      (ne_of_lt hij)
  have hcard_union : (A i ∪ A j).card = 2 * (A i).card := by
    rw [Finset.card_union_of_disjoint hdisj_ij,
      hsame j (Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩) i (Finset.mem_Icc.mpr ⟨le_rfl, hij.le⟩)]
    omega
  rw [hfilter_eq, hcard_union, ← hS_card]
  linarith

private lemma sum_quicksort_pair_probs (n : ℕ) :
    ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
      (2 : ℝ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ) =
      2 * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let P := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p ↦ p.1 < p.2)
    let P_old := P.filter fun p ↦ p.2.val < n
    let P_new := P.filter fun p ↦ ¬ p.2.val < n
    have hsplit : P = P_old ∪ P_new := by
      ext p; simp only [P_old, P_new, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint P_old P_new := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    change ∑ p ∈ P, (2 : ℝ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ) = _
    rw [hsplit, Finset.sum_union hdisj]
    have hold : ∑ p ∈ P_old, (2 : ℝ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ) =
        2 * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
      rw [← ih]
      refine Finset.sum_bij (fun p hp ↦ (⟨p.1.val, ?_⟩, ⟨p.2.val, ?_⟩)) ?_ ?_ ?_ ?_
      · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h2 := (Finset.mem_filter.mp hp).2
        exact lt_trans h1 h2
      · exact (Finset.mem_filter.mp hp).2
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      · intro p₁ _ p₂ _ h
        have h1 : p₁.1.val = p₂.1.val := congrArg (fun q ↦ q.1.val) h
        have h2 : p₁.2.val = p₂.2.val := congrArg (fun q ↦ q.2.val) h
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · intro q hq
        refine ⟨(q.1.castSucc, q.2.castSucc), ?_, rfl⟩
        simp only [P_old, P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        exact ⟨(Finset.mem_filter.mp hq).2, q.2.isLt⟩
      · intro p hp; rfl
    have hnew : ∑ p ∈ P_new, (2 : ℝ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ) =
        2 * ((harmonic (n + 1) : ℝ) - 1) := by
      have hbij : ∑ p ∈ P_new, (2 : ℝ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ) =
          ∑ k ∈ Finset.range n, (2 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun p _ ↦ n - 1 - p.1.val) ?_ ?_ ?_ ?_
        · intro p hp
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h2 := (Finset.mem_filter.mp hp).2
          have h2eq : p.2.val = n := by have := p.2.isLt; omega
          simp only [Finset.mem_range]
          have : p.1.val < n := by omega
          omega
        · intro p₁ hp₁ p₂ hp₂ h
          have h1a := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
          have h2a := (Finset.mem_filter.mp hp₁).2
          have h1b := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
          have h2b := (Finset.mem_filter.mp hp₂).2
          have h2eq1 : p₁.2.val = n := by have := p₁.2.isLt; omega
          have h2eq2 : p₂.2.val = n := by have := p₂.2.isLt; omega
          have hlt1 : p₁.1.val < n := by omega
          have hlt2 : p₂.1.val < n := by omega
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨(⟨n - 1 - k, by omega⟩, ⟨n, by omega⟩), ?_, ?_⟩
          · simp only [P_new, P, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, by omega⟩
            change n - 1 - k < n
            omega
          · dsimp only; omega
        · intro p hp
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h2 := (Finset.mem_filter.mp hp).2
          have h2eq : p.2.val = n := by have := p.2.isLt; omega
          have hlt : p.1.val < n := by omega
          congr 2
          omega
      rw [hbij]
      rw [cast_harmonic (n + 1), Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, inv_one, add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      rw [div_eq_mul_inv]
      ring
    rw [hold, hnew]
    have hstep : (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n : ℝ) + 1)⁻¹ := by
      rw [cast_harmonic (n + 1), cast_harmonic n, Finset.sum_range_succ]
    rw [hstep]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring

/-- **Expected Comparisons of Randomized QuickSort**: averaging uniformly over all `n!` pivot
orderings `π : Equiv.Perm (Fin n)`, the expected number of comparisons equals
`2 * (n + 1) * H_n - 4 * n`. -/
theorem quicksort_expected_comparisons (n : ℕ) :
    (∑ π : Equiv.Perm (Fin n), (quicksortComparisons π : ℝ)) / (n.factorial : ℝ) =
      2 * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
  let P := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)
  have hsum_eq : (∑ π : Equiv.Perm (Fin n), (quicksortComparisons π : ℝ)) =
      ∑ p ∈ P, ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        quicksortCompared π p.1 p.2).card : ℝ) := by
    have h1 : ∀ π : Equiv.Perm (Fin n), (quicksortComparisons π : ℝ) =
        ∑ p ∈ P, if quicksortCompared π p.1 p.2 then (1 : ℝ) else 0 := by
      intro π
      simp only [quicksortComparisons, P, Finset.sum_boole]
      congr 2
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Finset.sum_boole]
  rw [hsum_eq, Finset.sum_div, ← sum_quicksort_pair_probs n]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hcard := quicksort_pair_compared_card hlt
  have hcardR : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      quicksortCompared π p.1 p.2).card : ℝ) * ((p.2.val - p.1.val + 1 : ℕ) : ℝ) =
      2 * (n.factorial : ℝ) := by
    exact_mod_cast hcard
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hden_ne : ((p.2.val - p.1.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hfac_ne hden_ne]
  linarith

end Cslib.Algorithms.Sorting
