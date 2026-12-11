/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.FredmanSort
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zaslavsky Ternary Hyperplane-Arrangement Bound

This module proves Zaslavsky's deletion–contraction upper bound on realized ternary sign patterns
of `m` homogeneous linear forms in `d` variables over any ordered field `K`, without any
general-position hypothesis, and derives the Fredman–Zaslavsky query bound for sorting linear forms
supported on a coordinate set `S`.

## Main definitions

* `Cslib.Query.ThreeSum.signPattern`: ternary sign vector of `m` homogeneous linear forms at `x`.
* `Cslib.Query.ThreeSum.ternarySignPatterns`: finite set of realized ternary sign patterns.
* `Cslib.Query.ThreeSum.zaslavskyCount`: the recurrence `T(m + 1, d + 1) = T(m, d + 1) + 2 T(m, d)`.
* `Cslib.Query.ThreeSum.realizableLexPerms`: finite set of rank permutations realized over `K`.

## Main results

* `Cslib.Query.ThreeSum.zaslavskyCount_eq_sum`: closed form `∑ j ≤ d, 2 ^ j * m.choose j`.
* `Cslib.Query.ThreeSum.zaslavskyCount_le_pow`: polynomial upper bound `(2 * m + 1) ^ d`.
* `Cslib.Query.ThreeSum.card_ternarySignPatterns_le`: Zaslavsky's ternary hyperplane-arrangement
  bound `(ternarySignPatterns v).card ≤ zaslavskyCount m d` ([Zaslavsky1975], [Buck1943]).
* `Cslib.Query.ThreeSum.card_realizableLexPerms_le`: upper bound on realized rank permutations of
  `m` linear forms supported on `S`.
* `Cslib.Query.ThreeSum.countQueries_fredmanSort_realizable_le`: combined Fredman + Zaslavsky
  sorting bound `2 * S.card * Nat.clog 2 (m + 1) + 2 * (m - 1)`.

## Implementation notes

Deletion–contraction works uniformly over any linearly ordered field `[Field K] [LinearOrder K]
[IsStrictOrderedRing K]` by taking a positive linear combination of two witnesses with distinct last
signs to land on the hyperplane `w · y = 0` (`signPattern_zero_section`), then eliminating a
nonzero coordinate `k` via `contractForms`.

## References

* [Thomas Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*][Zaslavsky1975] (cf. [R. C. Buck, *Partition of space*][Buck1943]).
-/

public section

namespace Cslib.Query.ThreeSum

section SignPatterns

variable {K : Type*} [CommRing K] [LinearOrder K] {m d : ℕ}

/-- The ternary sign pattern of `x : Fin d → K` with respect to `m` homogeneous linear forms. -/
@[expose] def signPattern (v : Fin m → Fin d → K) (x : Fin d → K) : Fin m → Ordering :=
  fun i => compare (∑ j : Fin d, v i j * x j) 0

/-- The finite set of all ternary sign patterns realized by `x : Fin d → K`. -/
noncomputable def ternarySignPatterns (v : Fin m → Fin d → K) : Finset (Fin m → Ordering) :=
  open Classical in
  Finset.univ.filter fun σ => ∃ x : Fin d → K, signPattern v x = σ

/-- Membership characterization for `ternarySignPatterns`. -/
theorem mem_ternarySignPatterns {v : Fin m → Fin d → K} {σ : Fin m → Ordering} :
    σ ∈ ternarySignPatterns v ↔ ∃ x : Fin d → K, signPattern v x = σ := by
  unfold ternarySignPatterns
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end SignPatterns

section ZaslavskyCount

/-- Zaslavsky's ternary hyperplane-arrangement recurrence:
`T(m, 0) = 1`, `T(0, d) = 1`, `T(m + 1, d + 1) = T(m, d + 1) + 2 * T(m, d)`. -/
def zaslavskyCount : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 1
  | m + 1, d + 1 => zaslavskyCount m (d + 1) + 2 * zaslavskyCount m d

/-- Exact closed form: `zaslavskyCount m d = ∑ j ∈ Finset.range (d + 1), 2 ^ j * m.choose j`. -/
theorem zaslavskyCount_eq_sum (m d : ℕ) :
    zaslavskyCount m d = ∑ j ∈ Finset.range (d + 1), 2 ^ j * Nat.choose m j := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => simp [zaslavskyCount]
    | succ d =>
      rw [zaslavskyCount, Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, mul_one, Nat.choose_zero_succ, mul_zero,
        Finset.sum_const_zero, zero_add]
  | succ m ihm =>
    cases d with
    | zero => simp [zaslavskyCount]
    | succ d =>
      rw [zaslavskyCount, ihm (d + 1), ihm d]
      rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ (d + 1)]
      simp only [pow_zero, Nat.choose_zero_right, mul_one]
      have hpascal : (∑ k ∈ Finset.range (d + 1), 2 ^ (k + 1) * Nat.choose (m + 1) (k + 1)) =
          (∑ k ∈ Finset.range (d + 1), 2 ^ (k + 1) * Nat.choose m (k + 1)) +
          2 * ∑ k ∈ Finset.range (d + 1), 2 ^ k * Nat.choose m k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, pow_succ']
        ring
      rw [hpascal]
      omega

/-- Polynomial bound: `zaslavskyCount m d ≤ (2 * m + 1) ^ d`. -/
theorem zaslavskyCount_le_pow (m d : ℕ) :
    zaslavskyCount m d ≤ (2 * m + 1) ^ d := by
  rw [zaslavskyCount_eq_sum, add_pow]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch_m : Nat.choose m j ≤ m ^ j := by
    calc Nat.choose m j
        ≤ Nat.factorial j * Nat.choose m j :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
      _ = m.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose m j).symm
      _ ≤ m ^ j := Nat.descFactorial_le_pow m j
  calc 2 ^ j * Nat.choose m j
      ≤ 2 ^ j * m ^ j := Nat.mul_le_mul_left _ hch_m
    _ = (2 * m) ^ j * 1 := by rw [mul_pow, mul_one]
    _ ≤ (2 * m) ^ j * Nat.choose d j := Nat.mul_le_mul_left _ (Nat.choose_pos hjd)
    _ = (2 * m) ^ j * 1 ^ (d - j) * Nat.choose d j := by rw [one_pow, mul_one]

end ZaslavskyCount

section DeletionContraction

/-- Restrict a family of `m + 1` linear forms to its first `m` forms. -/
private def initForms {K : Type*} {m d : ℕ} (v : Fin (m + 1) → Fin d → K) : Fin m → Fin d → K :=
  fun i => v i.castSucc

/-- Restrict a ternary sign pattern on `Fin (m + 1)` to its first `m` entries. -/
private def initPattern {m : ℕ} (σ : Fin (m + 1) → Ordering) : Fin m → Ordering :=
  fun i => σ i.castSucc

/-- Patterns in `ternarySignPatterns (initForms v)` whose fiber in `ternarySignPatterns v` has
cardinality at least `2` (i.e., cells split by the last hyperplane). -/
private noncomputable def splitSignPatterns {K : Type*} [CommRing K] [LinearOrder K] {m d : ℕ}
    (v : Fin (m + 1) → Fin d → K) : Finset (Fin m → Ordering) :=
  open Classical in
  (ternarySignPatterns (initForms v)).filter fun τ =>
    2 ≤ ((ternarySignPatterns v).filter fun σ => initPattern σ = τ).card

/-- Linear forms obtained by eliminating coordinate `k` using `w · y = 0` (`w k ≠ 0`). -/
private def contractForms {K : Type*} [Field K] {m d : ℕ} (v' : Fin m → Fin (d + 1) → K)
    (w : Fin (d + 1) → K) (k : Fin (d + 1)) : Fin m → Fin d → K :=
  fun i j => v' i (k.succAbove j) - v' i k * (w k)⁻¹ * w (k.succAbove j)

private lemma pos_comb_compare {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b c d : K} (hc : 0 < c) (hd : 0 < d)
    (heq : compare a 0 = compare b 0) :
    compare (c * a + d * b) 0 = compare a 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hb : b < 0 := by
      rw [compare_lt_iff_lt.mpr ha] at heq
      exact compare_lt_iff_lt.mp heq.symm
    rw [compare_lt_iff_lt.mpr ha,
      compare_lt_iff_lt.mpr (add_neg (mul_neg_of_pos_of_neg hc ha) (mul_neg_of_pos_of_neg hd hb))]
  · have hb : b = 0 := by
      rw [compare_eq_iff_eq.mpr rfl] at heq
      exact compare_eq_iff_eq.mp heq.symm
    subst hb
    simp only [mul_zero, add_zero]
  · have hb : 0 < b := by
      rw [compare_gt_iff_gt.mpr ha] at heq
      exact compare_gt_iff_gt.mp heq.symm
    rw [compare_gt_iff_gt.mpr ha,
      compare_gt_iff_gt.mpr (add_pos (mul_pos hc ha) (mul_pos hd hb))]

private lemma signPattern_fiber_card_le {K : Type*} [CommRing K] [LinearOrder K] {m d : ℕ}
    (v : Fin (m + 1) → Fin d → K) :
    (ternarySignPatterns v).card ≤
      (ternarySignPatterns (initForms v)).card + 2 * (splitSignPatterns v).card := by
  classical
  set S := ternarySignPatterns v
  set S' := ternarySignPatterns (initForms v)
  set B := splitSignPatterns v
  have hmaps : ∀ σ ∈ S, initPattern σ ∈ S' := fun σ hσ => by
    obtain ⟨x, rfl⟩ := mem_ternarySignPatterns.mp hσ
    exact mem_ternarySignPatterns.mpr ⟨x, rfl⟩
  -- Partition `S` into fibers over `initPattern : S → S'`.
  have hpart : S.card = ∑ τ ∈ S', (S.filter fun σ => initPattern σ = τ).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hσ => ⟨initPattern σ, hmaps σ hσ, hσ, rfl⟩, fun ⟨_, _, hσ, _⟩ => hσ⟩
    · intro τ₁ _ τ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Each fiber varies only in the last `Ordering` entry, so its size is at most `3`.
  have hfib_le3 : ∀ τ ∈ S', (S.filter fun σ => initPattern σ = τ).card ≤ 3 := fun τ _ => by
    have hinj : Set.InjOn (fun σ : Fin (m + 1) → Ordering => σ (Fin.last m))
        (S.filter fun σ => initPattern σ = τ) := by
      intro σ₁ h₁ σ₂ h₂ hlast
      have hr₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      have hr₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
      funext i
      exact Fin.lastCases hlast (fun j => congrFun (hr₁.trans hr₂.symm) j) i
    calc (S.filter fun σ => initPattern σ = τ).card
        = ((S.filter fun σ => initPattern σ = τ).image fun σ => σ (Fin.last m)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card Ordering := Finset.card_le_univ _
      _ = 3 := rfl
  -- Sum fiber sizes: non-split fibers contribute `≤ 1`, split fibers contribute `≤ 3 = 1 + 2`.
  have hsum_le : ∑ τ ∈ S', (S.filter fun σ => initPattern σ = τ).card ≤
      ∑ τ ∈ S', (1 + if τ ∈ B then 2 else 0) := by
    refine Finset.sum_le_sum fun τ hτ => ?_
    by_cases hB : τ ∈ B
    · simp only [hB, ↓reduceIte]
      exact hfib_le3 τ hτ
    · simp only [hB, ↓reduceIte, add_zero]
      have hlt : ¬ (2 ≤ (S.filter fun σ => initPattern σ = τ).card) := fun h =>
        hB (Finset.mem_filter.mpr ⟨hτ, h⟩)
      omega
  have hBsub : B ⊆ S' := Finset.filter_subset _ S'
  have hsum_B : ∑ τ ∈ S', (if τ ∈ B then (2 : ℕ) else 0) = 2 * B.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBsub]
    simp [mul_comm]
  calc S.card
      = ∑ τ ∈ S', (S.filter fun σ => initPattern σ = τ).card := hpart
    _ ≤ ∑ τ ∈ S', (1 + if τ ∈ B then 2 else 0) := hsum_le
    _ = (∑ _τ ∈ S', 1) + ∑ τ ∈ S', (if τ ∈ B then 2 else 0) := Finset.sum_add_distrib
    _ = S'.card + 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_one, hsum_B]

section OrderedFieldContraction

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma signPattern_zero_section {m d : ℕ} (v' : Fin m → Fin d → K) (w : Fin d → K)
    {τ : Fin m → Ordering} {x₁ x₂ : Fin d → K}
    (hr₁ : signPattern v' x₁ = τ) (hr₂ : signPattern v' x₂ = τ)
    (hlast_ne : compare (∑ j, w j * x₁ j) 0 ≠ compare (∑ j, w j * x₂ j) 0) :
    ∃ y : Fin d → K, (∑ j, w j * y j) = 0 ∧ signPattern v' y = τ := by
  set a₁ := ∑ j, w j * x₁ j
  set a₂ := ∑ j, w j * x₂ j
  have hcomb : ∀ c₁ c₂ : K, 0 < c₁ → 0 < c₂ → c₁ * a₁ + c₂ * a₂ = 0 →
      ∃ y : Fin d → K, (∑ j, w j * y j) = 0 ∧ signPattern v' y = τ := by
    intro c₁ c₂ hc₁ hc₂ hzero
    have hlin : ∀ u : Fin d → K,
        (∑ j, u j * (c₁ * x₁ j + c₂ * x₂ j)) =
          c₁ * (∑ j, u j * x₁ j) + c₂ * (∑ j, u j * x₂ j) := fun u => by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    refine ⟨fun j => c₁ * x₁ j + c₂ * x₂ j, (hlin w).trans hzero, funext fun i => ?_⟩
    change compare (∑ j, v' i j * (c₁ * x₁ j + c₂ * x₂ j)) 0 = τ i
    rw [hlin (v' i), pos_comb_compare hc₁ hc₂ ((congrFun hr₁ i).trans (congrFun hr₂ i).symm)]
    exact congrFun hr₁ i
  by_cases ha₁ : a₁ = 0
  · exact ⟨x₁, ha₁, hr₁⟩
  · by_cases ha₂ : a₂ = 0
    · exact ⟨x₂, ha₂, hr₂⟩
    · rcases lt_or_gt_of_ne ha₁ with h1lt | h1gt
      · have h2gt : 0 < a₂ := (lt_or_gt_of_ne ha₂).resolve_left fun h2lt =>
          hlast_ne ((compare_lt_iff_lt.mpr h1lt).trans (compare_lt_iff_lt.mpr h2lt).symm)
        exact hcomb a₂ (-a₁) h2gt (neg_pos.mpr h1lt) (by ring)
      · have h2lt : a₂ < 0 := (lt_or_gt_of_ne ha₂).resolve_right fun h2gt =>
          hlast_ne ((compare_gt_iff_gt.mpr h1gt).trans (compare_gt_iff_gt.mpr h2gt).symm)
        exact hcomb (-a₂) a₁ (neg_pos.mpr h2lt) h1gt (by ring)

private lemma signPattern_contract_subset {m d : ℕ} (v' : Fin m → Fin (d + 1) → K)
    (w : Fin (d + 1) → K) {k : Fin (d + 1)} (hwk : w k ≠ 0) {y : Fin (d + 1) → K}
    (hy0 : (∑ j, w j * y j) = 0) :
    signPattern (contractForms v' w k) (fun j => y (k.succAbove j)) = signPattern v' y := by
  have hyk : y k = -(w k)⁻¹ * ∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j) := by
    rw [Fin.sum_univ_succAbove _ k] at hy0
    have hwk_mul : w k * y k = -∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j) :=
      eq_neg_of_add_eq_zero_left hy0
    calc y k = (w k)⁻¹ * (w k * y k) := by rw [inv_mul_cancel_left₀ hwk]
      _ = (w k)⁻¹ * (-∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j)) := by rw [hwk_mul]
      _ = -(w k)⁻¹ * ∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j) := by ring
  funext i
  change compare (∑ j : Fin d, contractForms v' w k i j * y (k.succAbove j)) 0 =
    compare (∑ j : Fin (d + 1), v' i j * y j) 0
  congr 1
  have hrearr : (∑ j : Fin d, v' i k * (w k)⁻¹ * w (k.succAbove j) * y (k.succAbove j)) =
      v' i k * (w k)⁻¹ * ∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc ∑ j : Fin d, contractForms v' w k i j * y (k.succAbove j)
      = (∑ j : Fin d, v' i (k.succAbove j) * y (k.succAbove j)) -
          ∑ j : Fin d, v' i k * (w k)⁻¹ * w (k.succAbove j) * y (k.succAbove j) := by
        simp only [contractForms, sub_mul, Finset.sum_sub_distrib]
    _ = v' i k * (-(w k)⁻¹ * ∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j)) +
          ∑ j : Fin d, v' i (k.succAbove j) * y (k.succAbove j) := by
        rw [hrearr]
        ring
    _ = ∑ j : Fin (d + 1), v' i j * y j := by
        rw [Fin.sum_univ_succAbove (fun j => v' i j * y j) k, hyk]

/-- Zaslavsky's ternary hyperplane-arrangement theorem (Zaslavsky, 1975): over any ordered field
`K`, `m` homogeneous linear forms in `d` variables realize at most `zaslavskyCount m d` ternary
sign patterns (with zero general-position hypothesis). -/
theorem card_ternarySignPatterns_le {m d : ℕ} (v : Fin m → Fin d → K) :
    (ternarySignPatterns v).card ≤ zaslavskyCount m d := by
  classical
  induction m generalizing d with
  | zero =>
    have hle : (ternarySignPatterns v).card ≤ Fintype.card (Fin 0 → Ordering) :=
      Finset.card_le_univ _
    have hcard : Fintype.card (Fin 0 → Ordering) = 1 := by
      simp only [Fintype.card_fun, Fintype.card_fin, pow_zero]
    cases d <;> rw [zaslavskyCount] <;> omega
  | succ m ihm =>
    cases d with
    | zero =>
      rw [zaslavskyCount]
      have hsub : ternarySignPatterns v ⊆ {signPattern v Fin.elim0} := by
        intro σ hσ
        obtain ⟨x, rfl⟩ := mem_ternarySignPatterns.mp hσ
        rw [Subsingleton.elim x Fin.elim0]
        exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp)
    | succ d =>
      rw [zaslavskyCount]
      set w : Fin (d + 1) → K := v (Fin.last m)
      -- Extract pairs of witnesses realizing each split pattern with distinct last signs.
      have hB_pair : ∀ τ ∈ splitSignPatterns v, ∃ x₁ x₂ : Fin (d + 1) → K,
          signPattern (initForms v) x₁ = τ ∧ signPattern (initForms v) x₂ = τ ∧
          compare (∑ j, w j * x₁ j) 0 ≠ compare (∑ j, w j * x₂ j) 0 := by
        intro τ hτ
        obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hne⟩ := Finset.one_lt_card.mp
          (Nat.lt_of_lt_of_le Nat.one_lt_two (Finset.mem_filter.mp hτ).2)
        obtain ⟨x₁, hx₁⟩ := mem_ternarySignPatterns.mp (Finset.mem_filter.mp hσ₁).1
        obtain ⟨x₂, hx₂⟩ := mem_ternarySignPatterns.mp (Finset.mem_filter.mp hσ₂).1
        refine ⟨x₁, x₂, ?_, ?_, fun heq => hne ?_⟩
        · rw [← (Finset.mem_filter.mp hσ₁).2, ← hx₁]
          rfl
        · rw [← (Finset.mem_filter.mp hσ₂).2, ← hx₂]
          rfl
        · funext i
          refine Fin.lastCases ?_ (fun j => congrFun
            ((Finset.mem_filter.mp hσ₁).2.trans (Finset.mem_filter.mp hσ₂).2.symm) j) i
          rw [← hx₁, ← hx₂]
          exact heq
      -- Bound `splitSignPatterns v` by contracting onto `w · y = 0`.
      have hB_le : (splitSignPatterns v).card ≤ zaslavskyCount m d := by
        by_cases hw : ∀ k : Fin (d + 1), w k = 0
        · have hB_empty : splitSignPatterns v = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ => by
              obtain ⟨x₁, x₂, _, _, hne⟩ := hB_pair τ hτ
              simp only [hw, zero_mul, Finset.sum_const_zero] at hne
              exact hne rfl
          rw [hB_empty, Finset.card_empty]
          exact Nat.zero_le _
        · push Not at hw
          obtain ⟨k, hwk⟩ := hw
          refine (Finset.card_le_card fun τ hτ => ?_).trans (ihm (contractForms (initForms v) w k))
          obtain ⟨x₁, x₂, hr₁, hr₂, hlast_ne⟩ := hB_pair τ hτ
          obtain ⟨y, hy0, hyτ⟩ := signPattern_zero_section (initForms v) w hr₁ hr₂ hlast_ne
          exact mem_ternarySignPatterns.mpr ⟨fun j => y (k.succAbove j),
            (signPattern_contract_subset (initForms v) w hwk hy0).trans hyτ⟩
      exact (signPattern_fiber_card_le v).trans
        (Nat.add_le_add (ihm (initForms v)) (Nat.mul_le_mul_left 2 hB_le))

end OrderedFieldContraction

end DeletionContraction

section RealizablePerms

/-- The finite set of all lexicographic rank permutations of `f : Fin m → LinearQuery n r`
realized over an ordered field `K`. -/
noncomputable def realizableLexPerms (K : Type*) [Field K] [LinearOrder K]
    {n r m : ℕ} (f : Fin m → LinearQuery n r) : Finset (Equiv.Perm (Fin m)) :=
  open Classical in
  Finset.univ.filter fun π => ∃ x : Fin n → K, lexRankPerm f x = π

/-- Membership characterization for `realizableLexPerms`. -/
theorem mem_realizableLexPerms {K : Type*} [Field K] [LinearOrder K]
    {n r m : ℕ} {f : Fin m → LinearQuery n r} {π : Equiv.Perm (Fin m)} :
    π ∈ realizableLexPerms K f ↔ ∃ x : Fin n → K, lexRankPerm f x = π := by
  unfold realizableLexPerms
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every input `x : Fin n → K` realizes a permutation in `realizableLexPerms K f`. -/
theorem lexRankPerm_mem_realizableLexPerms (K : Type*) [Field K] [LinearOrder K]
    {n r m : ℕ} (f : Fin m → LinearQuery n r) (x : Fin n → K) :
    lexRankPerm f x ∈ realizableLexPerms K f :=
  mem_realizableLexPerms.mpr ⟨x, rfl⟩

/-- The number of strictly increasing pairs `(a, b) : Fin m × Fin m` is `Nat.choose m 2`. -/
theorem card_lt_pairs_eq_choose_two (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).card = Nat.choose m 2 := by
  have hbij : (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).card =
      (Finset.univ.powersetCard 2 : Finset (Finset (Fin m))).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hm3 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin m)) := heq.symm ▸ Finset.mem_insert_self _ _
      have hm4 : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin m)) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4
      ext <;> omega
    · intro s hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma eval_eq_sum_on_support {K : Type*} [CommRing K] {n r : ℕ} (q : LinearQuery n r)
    (S : Finset (Fin n)) (hsupp : ∀ j : Fin n, j ∉ S → q.weights j = 0)
    (eS : Fin S.card ≃ S) (x : Fin n → K) :
    q.eval x = ∑ t : Fin S.card, (q.weights (eS t).val : K) * x (eS t).val := by
  unfold LinearQuery.eval
  have hsub : (∑ j : Fin n, q.weights j • x j) = ∑ j ∈ S, q.weights j • x j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
    rw [hsupp j hj, zero_zsmul]
  rw [hsub, ← Finset.sum_attach S]
  refine (Equiv.sum_comp eS (fun j : S => q.weights j.val • x j.val)).symm.trans ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [zsmul_eq_mul]

private lemma lexLt_of_compare_sub_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n r m : ℕ} (f : Fin m → LinearQuery n r) {x₁ x₂ : Fin n → K}
    (hcmp : ∀ u v : Fin m, u < v →
      compare ((f u).eval x₁ - (f v).eval x₁) 0 = compare ((f u).eval x₂ - (f v).eval x₂) 0)
    {a b : Fin m} (hlt : lexLt f x₁ a b) : lexLt f x₂ a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hc := hcmp a b hab
    rcases hlt with h | ⟨heq, _⟩
    · rw [compare_lt_iff_lt.mpr (sub_lt_zero.mpr h)] at hc
      exact Or.inl (sub_lt_zero.mp (compare_lt_iff_lt.mp hc.symm))
    · rw [compare_eq_iff_eq.mpr (sub_eq_zero.mpr heq)] at hc
      exact Or.inr ⟨sub_eq_zero.mp (compare_eq_iff_eq.mp hc.symm), hab⟩
  · exact absurd hlt (lexLt_irrefl f _ a)
  · have hc := hcmp b a hba
    rcases hlt with h | ⟨_, h⟩
    · rw [compare_gt_iff_gt.mpr (sub_pos.mpr h)] at hc
      exact Or.inl (sub_pos.mp (compare_gt_iff_gt.mp hc.symm))
    · exact absurd (lt_trans h hba) (lt_irrefl _)

/-- If every form `f i` is supported inside `S : Finset (Fin n)`, then the number of realized
rank permutations is bounded by `zaslavskyCount (m.choose 2) S.card`. -/
theorem card_realizableLexPerms_le (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n r m : ℕ} (f : Fin m → LinearQuery n r) (S : Finset (Fin n))
    (hsupp : ∀ (i : Fin m) (j : Fin n), j ∉ S → (f i).weights j = 0) :
    (realizableLexPerms K f).card ≤ zaslavskyCount (Nat.choose m 2) S.card := by
  classical
  -- Form the `Nat.choose m 2` pairwise difference forms restricted to coordinates in `S`.
  set pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2
  have hpairs_card : pairs.card = Nat.choose m 2 := card_lt_pairs_eq_choose_two m
  set ePairs : Fin (Nat.choose m 2) ≃ pairs := (pairs.equivFin.trans (finCongr hpairs_card)).symm
  set eS : Fin S.card ≃ S := S.equivFin.symm
  set v : Fin (Nat.choose m 2) → Fin S.card → K := fun idx t =>
    (((f (ePairs idx).val.fst).weights (eS t).val -
      (f (ePairs idx).val.snd).weights (eS t).val : ℤ) : K)
  have heval_eq : ∀ (x : Fin n → K) (idx : Fin (Nat.choose m 2)),
      (∑ t : Fin S.card, v idx t * x (eS t).val) =
        (f (ePairs idx).val.fst).eval x - (f (ePairs idx).val.snd).eval x := fun x idx => by
    rw [eval_eq_sum_on_support _ S (hsupp _) eS x, eval_eq_sum_on_support _ S (hsupp _) eS x,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [v, Int.cast_sub, sub_mul]
  -- Inject `realizableLexPerms K f` into `ternarySignPatterns v` via chosen witnesses.
  have hmem_ex : ∀ π : realizableLexPerms K f, ∃ x : Fin n → K, lexRankPerm f x = π.val :=
    fun π => mem_realizableLexPerms.mp π.property
  choose wit hwit using hmem_ex
  let φ : realizableLexPerms K f → ternarySignPatterns v := fun π =>
    ⟨signPattern v (fun t => wit π (eS t).val),
      mem_ternarySignPatterns.mpr ⟨fun t => wit π (eS t).val, rfl⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro π₁ π₂ hφ
    have hsig : signPattern v (fun t => wit π₁ (eS t).val) =
        signPattern v (fun t => wit π₂ (eS t).val) := congrArg Subtype.val hφ
    have hcmp : ∀ a b : Fin m, a < b →
        compare ((f a).eval (wit π₁) - (f b).eval (wit π₁)) 0 =
        compare ((f a).eval (wit π₂) - (f b).eval (wit π₂)) 0 := by
      intro a b hab
      set p : pairs := ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
      set idx : Fin (Nat.choose m 2) := ePairs.symm p
      have hp_eq : ePairs idx = p := ePairs.apply_symm_apply p
      have h1 := congrFun hsig idx
      simp only [signPattern, heval_eq, hp_eq] at h1
      exact h1
    apply Subtype.ext
    rw [← hwit π₁, ← hwit π₂]
    exact lexRankPerm_eq_of_lexLt_iff f fun a b =>
      ⟨lexLt_of_compare_sub_eq f hcmp,
        lexLt_of_compare_sub_eq f fun u v h => (hcmp u v h).symm⟩
  have hle_pats : (realizableLexPerms K f).card ≤ (ternarySignPatterns v).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective φ hφ_inj
  exact hle_pats.trans (card_ternarySignPatterns_le v)

/-- Combined Fredman + Zaslavsky query bound: sorting `m` linear forms supported on `S` over an
ordered field `K` uses at most `2 * S.card * Nat.clog 2 (m + 1) + 2 * (m - 1)` queries. -/
theorem countQueries_fredmanSort_realizable_le (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n r m : ℕ} (f : Fin m → LinearQuery n r) (S : Finset (Fin n))
    (hsupp : ∀ (i : Fin m) (j : Fin n), j ∉ S → (f i).weights j = 0) (x : Fin n → K) :
    (fredmanSort f (realizableLexPerms K f)).countQueries (honestLinearOracle x) ≤
      2 * S.card * Nat.clog 2 (m + 1) + 2 * (m - 1) := by
  have hfred := countQueries_fredmanSort_le f (realizableLexPerms K f) x
    (lexRankPerm_mem_realizableLexPerms K f x)
  have hcard := (card_realizableLexPerms_le K f S hsupp).trans
    (zaslavskyCount_le_pow (Nat.choose m 2) S.card)
  have h2m : 2 * Nat.choose m 2 + 1 ≤ (m + 1) ^ 2 := by
    have hch : 2 * Nat.choose m 2 = m * (m - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    rw [hch]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  have hlog : Nat.log 2 (realizableLexPerms K f).card ≤ 2 * S.card * Nat.clog 2 (m + 1) := by
    have : Nat.clog 2 (m + 1) * 2 * S.card = 2 * S.card * Nat.clog 2 (m + 1) := by ring
    have hpow_le : (realizableLexPerms K f).card ≤ 2 ^ (2 * S.card * Nat.clog 2 (m + 1)) := by
      nat_log
    nat_log
  omega

end RealizablePerms

end Cslib.Query.ThreeSum
