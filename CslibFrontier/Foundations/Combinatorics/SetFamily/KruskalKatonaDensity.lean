/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kruskal–Katona Density Inequality and Iterated Shadows on Hypercube Slices

This module formalizes hypercube slices, uniform slice measures, bitwise complementation,
upper and lower shadows, iterated shadows, and the real-exponent density form of the
Kruskal–Katona theorem on the Boolean hypercube `Fin n → Bool`.

## Main definitions

* `Cslib.Combinatorics.SetFamily.hammingWeight`: Hamming weight of a Boolean vector.
* `Cslib.Combinatorics.SetFamily.slice`: the `k`-th slice `{x ∈ {0, 1}^n | |x| = k}`.
* `Cslib.Combinatorics.SetFamily.sliceMeasure`: uniform slice density
  `|A ∩ slice n k| / C(n, k)`.
* `Cslib.Combinatorics.SetFamily.upperShadow`, `lowerShadow`, `iterUpperShadow`,
  `iterLowerShadow`: one-step and `t`-fold iterated shadows on Boolean slices.
* `Cslib.Combinatorics.SetFamily.cubeComplement`: order-reversing bitwise complement.

## Main results

* `Cslib.Combinatorics.SetFamily.kruskalKatona_lower`:
  `μ_{k - 1}(∂^d A) ≥ μ_k(A)^(1 - 1 / k) ≥ μ_k(A)^(1 - 1 / n)` for `1 ≤ k ≤ n`.
* `Cslib.Combinatorics.SetFamily.kruskalKatona_upper`:
  `μ_{k + 1}(∂^u A) ≥ μ_k(A)^(1 - 1 / (n - k)) ≥ μ_k(A)^(1 - 1 / n)` for `k < n`.
* `Cslib.Combinatorics.SetFamily.kruskalKatona_iterUpper`:
  `μ_{k + t}(∂^{t·u} A) ≥ μ_k(A)^((1 - 1 / n)^t)` for `k + t ≤ n`.
* `Cslib.Combinatorics.SetFamily.kruskalKatona_iterLower`:
  `μ_{k - t}(∂^{t·d} A) ≥ μ_k(A)^((1 - 1 / n)^t)` for `t ≤ k ≤ n`.
-/

public section

namespace Cslib.Combinatorics.SetFamily

open Finset Function

/-- The Hamming weight `|x|` of a Boolean vector `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = true).card

theorem hammingWeight_eq_card {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by
  unfold hammingWeight; rfl

theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  simpa [hammingWeight] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

theorem hammingWeight_mono {n : ℕ} {x y : Fin n → Bool} (h : x ≤ y) :
    hammingWeight x ≤ hammingWeight y := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have := h i
  rw [hi] at this
  exact Bool.eq_true_of_true_le this

theorem hammingWeight_lt_of_lt {n : ℕ} {x y : Fin n → Bool} (h : x < y) :
    hammingWeight x < hammingWeight y := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := h.le i
    rw [hi] at this
    exact Bool.eq_true_of_true_le this
  · intro heq
    apply h.ne
    funext i
    have hmem : i ∈ Finset.univ.filter (fun j ↦ x j = true) ↔
        i ∈ Finset.univ.filter (fun j ↦ y j = true) := by rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hx : x i <;> cases hy : y i <;> simp_all

/-- The `k`-th slice `binom([n], k) = {x ∈ {0, 1}^n | |x| = k}` of the Boolean hypercube. -/
def slice (n k : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ hammingWeight x = k

@[simp]
theorem mem_slice {n k : ℕ} {x : Fin n → Bool} :
    x ∈ slice n k ↔ hammingWeight x = k := by
  simp [slice]

theorem card_slice (n k : ℕ) : (slice n k).card = n.choose k := by
  classical
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x ↦ Finset.univ.filter fun i ↦ x i = true
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun x ↦ by
        funext i
        cases hx : x i <;> simp [hx]
      right_inv := fun s ↦ by
        ext i
        simp }
  have hcard : (slice n k).card = ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
    · intro x hx
      simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [Finset.mem_powersetCard, e, ← hx, hammingWeight]
    · intro x _ y _ hxy
      exact e.injective hxy
    · intro s hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      simp only [Finset.mem_powersetCard] at hs
      rw [slice, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (Finset.univ.filter fun i : Fin n ↦ e.symm s i = true).card = k
      have heq : (Finset.univ.filter fun i : Fin n ↦ e.symm s i = true) = s := by
        ext i
        simp [e]
      rw [heq, hs.2]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The uniform measure `μ_k` on the `k`-th slice `slice n k`, represented as a real-valued
weight function on `{0, 1}^n` (`1 / binom(n, k)` on `slice n k`, `0` elsewhere). -/
noncomputable def sliceWeight (n k : ℕ) (x : Fin n → Bool) : ℝ :=
  if hammingWeight x = k then (n.choose k : ℝ)⁻¹ else 0

theorem sliceWeight_apply (n k : ℕ) (x : Fin n → Bool) :
    sliceWeight n k x = if hammingWeight x = k then (n.choose k : ℝ)⁻¹ else 0 := by
  unfold sliceWeight; rfl

/-- The measure `μ_k(A) = |A ∩ slice n k| / binom(n, k)` of a family `A` on slice `k`. -/
noncomputable def sliceMeasure (n k : ℕ) (A : Finset (Fin n → Bool)) : ℝ :=
  ((A ∩ slice n k).card : ℝ) / (n.choose k : ℝ)

theorem sliceMeasure_eq (n k : ℕ) (A : Finset (Fin n → Bool)) :
    sliceMeasure n k A = ((A ∩ slice n k).card : ℝ) / (n.choose k : ℝ) := by
  unfold sliceMeasure; rfl

theorem sliceMeasure_eq_sum_sliceWeight {n k : ℕ} (A : Finset (Fin n → Bool)) :
    sliceMeasure n k A = ∑ x ∈ A, sliceWeight n k x := by
  unfold sliceMeasure sliceWeight
  rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [slice]

/-- The upper shadow `∂^u A = {y ∈ slice n (k + 1) | ∃ x ∈ A, x < y}`. -/
noncomputable def upperShadow (n k : ℕ) (A : Finset (Fin n → Bool)) : Finset (Fin n → Bool) := by
  classical
  exact (slice n (k + 1)).filter fun y ↦ ∃ x ∈ A, x < y

theorem mem_upperShadow {n k : ℕ} {A : Finset (Fin n → Bool)} {y : Fin n → Bool} :
    y ∈ upperShadow n k A ↔ y ∈ slice n (k + 1) ∧ ∃ x ∈ A, x < y := by
  classical
  simp [upperShadow]

/-- The lower shadow `∂^d A = {y ∈ slice n (k - 1) | ∃ x ∈ A, y < x}`. -/
noncomputable def lowerShadow (n k : ℕ) (A : Finset (Fin n → Bool)) : Finset (Fin n → Bool) := by
  classical
  exact (slice n (k - 1)).filter fun y ↦ ∃ x ∈ A, y < x

theorem mem_lowerShadow {n k : ℕ} {A : Finset (Fin n → Bool)} {y : Fin n → Bool} :
    y ∈ lowerShadow n k A ↔ y ∈ slice n (k - 1) ∧ ∃ x ∈ A, y < x := by
  classical
  simp [lowerShadow]

/-- The `t`-fold iterated upper shadow `∂^{t·u} A ⊆ slice n (k + t)`. -/
noncomputable def iterUpperShadow (n k : ℕ) :
    ℕ → Finset (Fin n → Bool) → Finset (Fin n → Bool)
  | 0, A => A ∩ slice n k
  | t + 1, A => upperShadow n (k + t) (iterUpperShadow n k t A)

@[simp]
theorem iterUpperShadow_zero (n k : ℕ) (A : Finset (Fin n → Bool)) :
    iterUpperShadow n k 0 A = A ∩ slice n k := by
  unfold iterUpperShadow; rfl

@[simp]
theorem iterUpperShadow_succ (n k t : ℕ) (A : Finset (Fin n → Bool)) :
    iterUpperShadow n k (t + 1) A = upperShadow n (k + t) (iterUpperShadow n k t A) := by
  conv_lhs => unfold iterUpperShadow

/-- The `t`-fold iterated lower shadow `∂^{t·d} A ⊆ slice n (k - t)`. -/
noncomputable def iterLowerShadow (n k : ℕ) :
    ℕ → Finset (Fin n → Bool) → Finset (Fin n → Bool)
  | 0, A => A ∩ slice n k
  | t + 1, A => lowerShadow n (k - t) (iterLowerShadow n k t A)

@[simp]
theorem iterLowerShadow_zero (n k : ℕ) (A : Finset (Fin n → Bool)) :
    iterLowerShadow n k 0 A = A ∩ slice n k := by
  unfold iterLowerShadow; rfl

@[simp]
theorem iterLowerShadow_succ (n k t : ℕ) (A : Finset (Fin n → Bool)) :
    iterLowerShadow n k (t + 1) A = lowerShadow n (k - t) (iterLowerShadow n k t A) := by
  conv_lhs => unfold iterLowerShadow



/-! ### Cube complementation and basic slice / shadow identities -/

/-- Bitwise complement `x ↦ !x` on the Boolean hypercube `{0, 1}^n`. -/
def cubeComplement {n : ℕ} (x : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ !(x i)

theorem cubeComplement_involutive {n : ℕ} : Function.Involutive (@cubeComplement n) := by
  intro x; funext i; simp [cubeComplement]

theorem cubeComplement_injective {n : ℕ} : Function.Injective (@cubeComplement n) :=
  cubeComplement_involutive.injective

theorem cubeComplement_antitone {n : ℕ} : Antitone (@cubeComplement n) := by
  intro x y h i
  have hi := h i
  cases hx : x i <;> cases hy : y i <;> simp_all [cubeComplement]

theorem cubeComplement_le_iff {n : ℕ} {x y : Fin n → Bool} :
    cubeComplement x ≤ cubeComplement y ↔ y ≤ x := by
  constructor
  · intro h
    simpa [cubeComplement_involutive _] using cubeComplement_antitone h
  · exact fun h ↦ cubeComplement_antitone h

theorem cubeComplement_lt_iff {n : ℕ} {x y : Fin n → Bool} :
    cubeComplement x < cubeComplement y ↔ y < x := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, cubeComplement_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h ↦ h2 (by rw [h])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h ↦ h2 (cubeComplement_injective h).symm⟩

theorem hammingWeight_cubeComplement {n : ℕ} (x : Fin n → Bool) :
    hammingWeight (cubeComplement x) = n - hammingWeight x := by
  rw [hammingWeight_eq_card, hammingWeight_eq_card]
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ x i = true)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have heq :
      (Finset.univ.filter fun i : Fin n ↦ cubeComplement x i = true) =
      (Finset.univ.filter fun i : Fin n ↦ ¬ x i = true) := by
    ext i
    simp [cubeComplement]
  rw [heq]
  omega

theorem cubeComplement_mem_slice {n k : ℕ} (hk : k ≤ n) {x : Fin n → Bool} :
    cubeComplement x ∈ slice n (n - k) ↔ x ∈ slice n k := by
  rw [mem_slice, mem_slice, hammingWeight_cubeComplement]
  have hx := hammingWeight_le x
  omega

theorem sliceMeasure_nonneg (n k : ℕ) (A : Finset (Fin n → Bool)) :
    0 ≤ sliceMeasure n k A := by
  rw [sliceMeasure_eq]
  positivity

theorem sliceMeasure_le_one {n k : ℕ} (hk : k ≤ n) (A : Finset (Fin n → Bool)) :
    sliceMeasure n k A ≤ 1 := by
  rw [sliceMeasure_eq]
  have hpos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hk)
  rw [div_le_one hpos]
  have hsub : A ∩ slice n k ⊆ slice n k := Finset.inter_subset_right
  have hcard : (A ∩ slice n k).card ≤ n.choose k := by
    rw [← card_slice]; exact Finset.card_le_card hsub
  exact_mod_cast hcard

theorem sliceMeasure_mono {n k : ℕ} {A B : Finset (Fin n → Bool)} (h : A ⊆ B) :
    sliceMeasure n k A ≤ sliceMeasure n k B := by
  rw [sliceMeasure_eq, sliceMeasure_eq]
  gcongr

theorem sliceMeasure_of_subset {n k : ℕ} {A : Finset (Fin n → Bool)} (hA : A ⊆ slice n k) :
    sliceMeasure n k A = (A.card : ℝ) / (n.choose k : ℝ) := by
  rw [sliceMeasure_eq, Finset.inter_eq_left.2 hA]

theorem sliceMeasure_empty (n k : ℕ) : sliceMeasure n k ∅ = 0 := by
  simp [sliceMeasure_eq]

theorem sliceMeasure_union_le (n k : ℕ) (A B : Finset (Fin n → Bool)) :
    sliceMeasure n k (A ∪ B) ≤ sliceMeasure n k A + sliceMeasure n k B := by
  classical
  rw [sliceMeasure_eq, sliceMeasure_eq, sliceMeasure_eq, ← add_div]
  gcongr
  rw [Finset.union_inter_distrib_right]
  exact_mod_cast Finset.card_union_le _ _

theorem sliceMeasure_sdiff_add_sdiff {n k : ℕ} (A B : Finset (Fin n → Bool)) :
    sliceMeasure n k (symmDiff A B) = sliceMeasure n k (A \ B) + sliceMeasure n k (B \ A) := by
  classical
  rw [sliceMeasure_eq, sliceMeasure_eq, sliceMeasure_eq, ← add_div]
  congr 1
  have hdisj : Disjoint ((A \ B) ∩ slice n k) ((B \ A) ∩ slice n k) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx1).1)
    have h2 := (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx2).1)
    exact h1.2 h2.1
  have hunion : symmDiff A B ∩ slice n k = ((A \ B) ∩ slice n k) ∪ ((B \ A) ∩ slice n k) := by
    ext x
    simp [symmDiff_def]
    tauto
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]

theorem sliceMeasure_image_cubeComplement {n k : ℕ} (hk : k ≤ n) (A : Finset (Fin n → Bool)) :
    sliceMeasure n (n - k) (A.image cubeComplement) = sliceMeasure n k A := by
  classical
  rw [sliceMeasure_eq, sliceMeasure_eq, Nat.choose_symm hk]
  congr 1
  have heq : (A.image cubeComplement) ∩ slice n (n - k) = (A ∩ slice n k).image cubeComplement := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hys⟩
      exact ⟨x, ⟨hxA, (cubeComplement_mem_slice hk).1 hys⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hxs⟩, rfl⟩
      exact ⟨⟨x, hxA, rfl⟩, (cubeComplement_mem_slice hk).2 hxs⟩
  rw [heq, Finset.card_image_of_injective _ cubeComplement_injective]

theorem upperShadow_image_cubeComplement {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (A : Finset (Fin n → Bool)) :
    upperShadow n (n - k) (A.image cubeComplement) = (lowerShadow n k A).image cubeComplement := by
  classical
  have hnk : n - k + 1 = n - (k - 1) := by omega
  ext y
  rw [mem_upperShadow, Finset.mem_image]
  constructor
  · rintro ⟨hys, ⟨z, hz, hzy⟩⟩
    rcases Finset.mem_image.1 hz with ⟨x, hxA, rfl⟩
    refine ⟨cubeComplement y, ?_, cubeComplement_involutive y⟩
    rw [mem_lowerShadow]
    refine ⟨?_, ⟨x, hxA, ?_⟩⟩
    · rw [hnk] at hys
      have hys' : cubeComplement (cubeComplement y) ∈ slice n (n - (k - 1)) := by
        rw [cubeComplement_involutive y]; exact hys
      exact (cubeComplement_mem_slice (k := k - 1) (by omega)).1 hys'
    · rw [← cubeComplement_lt_iff, cubeComplement_involutive]
      exact hzy
  · rintro ⟨z, hz, rfl⟩
    rw [mem_lowerShadow] at hz
    rcases hz with ⟨hzs, ⟨x, hxA, hzx⟩⟩
    refine ⟨?_, ⟨cubeComplement x, Finset.mem_image_of_mem _ hxA, cubeComplement_lt_iff.2 hzx⟩⟩
    rw [hnk]
    exact (cubeComplement_mem_slice (k := k - 1) (by omega)).2 hzs

theorem lowerShadow_image_cubeComplement {n k : ℕ} (hkn : k < n) (A : Finset (Fin n → Bool)) :
    lowerShadow n (n - k) (A.image cubeComplement) = (upperShadow n k A).image cubeComplement := by
  classical
  have hnk : n - k - 1 = n - (k + 1) := by omega
  ext y
  rw [mem_lowerShadow, Finset.mem_image]
  constructor
  · rintro ⟨hys, ⟨z, hz, hyz⟩⟩
    rcases Finset.mem_image.1 hz with ⟨x, hxA, rfl⟩
    refine ⟨cubeComplement y, ?_, cubeComplement_involutive y⟩
    rw [mem_upperShadow]
    refine ⟨?_, ⟨x, hxA, ?_⟩⟩
    · rw [hnk] at hys
      have hys' : cubeComplement (cubeComplement y) ∈ slice n (n - (k + 1)) := by
        rw [cubeComplement_involutive y]; exact hys
      exact (cubeComplement_mem_slice (k := k + 1) (by omega)).1 hys'
    · rw [← cubeComplement_lt_iff, cubeComplement_involutive]
      exact hyz
  · rintro ⟨z, hz, rfl⟩
    rw [mem_upperShadow] at hz
    rcases hz with ⟨hzs, ⟨x, hxA, hxz⟩⟩
    refine ⟨?_, ⟨cubeComplement x, Finset.mem_image_of_mem _ hxA, cubeComplement_lt_iff.2 hxz⟩⟩
    rw [hnk]
    exact (cubeComplement_mem_slice (k := k + 1) (by omega)).2 hzs

theorem iterUpperShadow_subset_slice (n k t : ℕ) (A : Finset (Fin n → Bool)) :
    iterUpperShadow n k t A ⊆ slice n (k + t) := by
  cases t with
  | zero =>
    simp
  | succ t =>
    intro y hy
    rw [iterUpperShadow_succ, mem_upperShadow] at hy
    simpa [Nat.add_assoc] using hy.1

theorem iterLowerShadow_subset_slice (n k t : ℕ) (A : Finset (Fin n → Bool)) :
    iterLowerShadow n k t A ⊆ slice n (k - t) := by
  cases t with
  | zero =>
    simp
  | succ t =>
    intro y hy
    rw [iterLowerShadow_succ, mem_lowerShadow] at hy
    simpa [Nat.sub_sub] using hy.1

private theorem eq_of_le_of_hammingWeight_eq {n : ℕ} {x y : Fin n → Bool}
    (hle : x ≤ y) (hw : hammingWeight x = hammingWeight y) : x = y := by
  by_contra hne
  have hlt : x < y := lt_of_le_of_ne hle hne
  exact (hammingWeight_lt_of_lt hlt).ne hw

theorem mem_iterUpperShadow {n k t : ℕ} {A : Finset (Fin n → Bool)}
    (hA : A ⊆ slice n k) {y : Fin n → Bool} :
    y ∈ iterUpperShadow n k t A ↔ y ∈ slice n (k + t) ∧ ∃ x ∈ A, x ≤ y := by
  induction t generalizing y with
  | zero =>
    simp only [iterUpperShadow_zero, Nat.add_zero, Finset.mem_inter]
    constructor
    · rintro ⟨hyA, hys⟩
      exact ⟨hys, y, hyA, le_rfl⟩
    · rintro ⟨hys, x, hxA, hxy⟩
      have hwx : hammingWeight x = hammingWeight y := by
        rw [mem_slice.1 (hA hxA), mem_slice.1 hys]
      have hEq := eq_of_le_of_hammingWeight_eq hxy hwx
      subst hEq
      exact ⟨hxA, hys⟩
  | succ t ih =>
    rw [iterUpperShadow_succ, mem_upperShadow]
    constructor
    · rintro ⟨hys, z, hz, hzy⟩
      rcases (ih (y := z)).1 hz with ⟨_, x, hxA, hxz⟩
      exact ⟨by simpa [Nat.add_assoc] using hys, x, hxA, hxz.trans hzy.le⟩
    · rintro ⟨hys, x, hxA, hxy⟩
      refine ⟨by simpa [Nat.add_assoc] using hys, ?_⟩
      have hwx : hammingWeight x = k := mem_slice.1 (hA hxA)
      have hwy : hammingWeight y = k + (t + 1) := mem_slice.1 hys
      have hlt : x < y := lt_of_le_of_ne hxy fun h ↦ by rw [h, hwy] at hwx; omega
      -- Find a coordinate `i` where `x i = false` and `y i = true`, and flip it to `false` in `y`.
      have hex : ∃ i : Fin n, x i = false ∧ y i = true := by
        by_contra hall
        push Not at hall
        apply hlt.ne
        funext i
        cases hx : x i
        · cases hy : y i
          · rfl
          · exact absurd hy (hall i hx)
        · exact (Bool.eq_true_of_true_le (by simpa [hx] using hxy i)).symm
      rcases hex with ⟨i, hxi, hyi⟩
      let z := Function.update y i false
      have hxz : x ≤ z := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [z, hxi]
        · simpa [z, Function.update_of_ne hj] using hxy j
      have hzy : z < y := by
        refine lt_of_le_of_ne (fun j ↦ ?_) (fun h ↦ ?_)
        · by_cases hj : j = i
          · subst hj; simp [z]
          · simp [z, Function.update_of_ne hj]
        · have := congr_fun h i
          simp [z, hyi] at this
      have hwz : hammingWeight z = k + t := by
        rw [hammingWeight_eq_card]
        have hfilt : (Finset.univ.filter fun j : Fin n ↦ z j = true) =
            (Finset.univ.filter fun j : Fin n ↦ y j = true).erase i := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [z]
          · simp [z, hj]
        have hi_mem : i ∈ Finset.univ.filter fun j : Fin n ↦ y j = true :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hyi⟩
        rw [hfilt, Finset.card_erase_of_mem hi_mem]
        have hycard : (Finset.univ.filter fun j : Fin n ↦ y j = true).card = k + (t + 1) := by
          rw [← hammingWeight_eq_card, hwy]
        omega
      exact ⟨z, (ih (y := z)).2 ⟨mem_slice.2 hwz, x, hxA, hxz⟩, hzy⟩

theorem iterUpperShadow_image_cubeComplement {n k t : ℕ} (ht : t ≤ k) (hk : k ≤ n)
    (A : Finset (Fin n → Bool)) :
    iterUpperShadow n (n - k) t (A.image cubeComplement) =
      (iterLowerShadow n k t A).image cubeComplement := by
  classical
  induction t with
  | zero =>
    simp only [iterUpperShadow_zero, iterLowerShadow_zero]
    ext y
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hys⟩
      exact ⟨x, ⟨hxA, (cubeComplement_mem_slice hk).1 hys⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hxs⟩, rfl⟩
      exact ⟨⟨x, hxA, rfl⟩, (cubeComplement_mem_slice hk).2 hxs⟩
  | succ t ih =>
    rw [iterUpperShadow_succ, iterLowerShadow_succ, ih (by omega)]
    have h1 : 1 ≤ k - t := by omega
    have h2 : k - t ≤ n := by omega
    have h3 : n - k + t = n - (k - t) := by omega
    rw [h3]
    exact upperShadow_image_cubeComplement h1 h2 _

theorem mem_iterLowerShadow {n k t : ℕ} (ht : t ≤ k) (hk : k ≤ n)
    {A : Finset (Fin n → Bool)} (hA : A ⊆ slice n k) {y : Fin n → Bool} :
    y ∈ iterLowerShadow n k t A ↔ y ∈ slice n (k - t) ∧ ∃ x ∈ A, y ≤ x := by
  classical
  have hAc : A.image cubeComplement ⊆ slice n (n - k) := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨x, hxA, rfl⟩
    exact (cubeComplement_mem_slice hk).2 (hA hxA)
  have hEq := iterUpperShadow_image_cubeComplement ht hk A
  have hmem : cubeComplement y ∈ iterUpperShadow n (n - k) t (A.image cubeComplement) ↔
      y ∈ iterLowerShadow n k t A := by
    rw [hEq, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, hzy⟩
      rwa [cubeComplement_injective hzy] at hz
    · intro hy; exact ⟨y, hy, rfl⟩
  rw [← hmem, mem_iterUpperShadow hAc]
  have hnk : n - k + t = n - (k - t) := by omega
  rw [hnk, cubeComplement_mem_slice (by omega)]
  constructor
  · rintro ⟨hys, z, hz, hzy⟩
    rcases Finset.mem_image.1 hz with ⟨x, hxA, rfl⟩
    exact ⟨hys, x, hxA, cubeComplement_le_iff.1 hzy⟩
  · rintro ⟨hys, x, hxA, hyx⟩
    exact ⟨hys, cubeComplement x, Finset.mem_image_of_mem _ hxA, cubeComplement_le_iff.2 hyx⟩

theorem iterUpperShadow_mono {n k t : ℕ} {A B : Finset (Fin n → Bool)}
    (hAB : A ⊆ B) (hB : B ⊆ slice n k) :
    iterUpperShadow n k t A ⊆ iterUpperShadow n k t B := by
  intro y hy
  rcases (mem_iterUpperShadow (hAB.trans hB)).1 hy with ⟨hys, x, hxA, hxy⟩
  exact (mem_iterUpperShadow hB).2 ⟨hys, x, hAB hxA, hxy⟩

/-! ### Density form of the Kruskal–Katona theorem -/

/-- Elementary weighted AM-GM inequality `u · v^{k - 1} ≤ ((u + (k - 1) · v) / k)^k` for
`u, v ≥ 0` and `k ≥ 1`. -/
private theorem weighted_am_gm_nat {k : ℕ} (hk : 1 ≤ k) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * v ^ (k - 1) ≤ ((u + ((k - 1 : ℕ) : ℝ) * v) / (k : ℝ)) ^ k := by
  set s : ℝ := (u + ((k - 1 : ℕ) : ℝ) * v) / (k : ℝ)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hs0 : 0 ≤ s := by
    dsimp only [s]
    positivity
  rcases eq_or_lt_of_le hs0 with hsEq | hsPos
  · have hsum0 : u + ((k - 1 : ℕ) : ℝ) * v = 0 := by
      have : (u + ((k - 1 : ℕ) : ℝ) * v) / (k : ℝ) = 0 := hsEq.symm
      exact (div_eq_zero_iff.1 this).resolve_right hkpos.ne'
    have hu0 : u = 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
    rw [hu0, zero_mul, ← hsEq]
    positivity
  · have h1 : u / s ≤ Real.exp (u / s - 1) := by
      simpa using Real.add_one_le_exp (u / s - 1)
    have h2 : v / s ≤ Real.exp (v / s - 1) := by
      simpa using Real.add_one_le_exp (v / s - 1)
    have h2p : (v / s) ^ (k - 1) ≤ Real.exp (((k - 1 : ℕ) : ℝ) * (v / s - 1)) := by
      calc
        (v / s) ^ (k - 1) ≤ (Real.exp (v / s - 1)) ^ (k - 1) :=
          pow_le_pow_left₀ (div_nonneg hv hsPos.le) h2 (k - 1)
        _ = Real.exp (((k - 1 : ℕ) : ℝ) * (v / s - 1)) := by
          rw [← Real.exp_natCast_mul]
    have hprod : (u / s) * (v / s) ^ (k - 1) ≤ 1 := by
      calc
        (u / s) * (v / s) ^ (k - 1)
            ≤ Real.exp (u / s - 1) * Real.exp (((k - 1 : ℕ) : ℝ) * (v / s - 1)) :=
              mul_le_mul h1 h2p (pow_nonneg (div_nonneg hv hsPos.le) _) (Real.exp_pos _).le
        _ = Real.exp ((u / s - 1) + ((k - 1 : ℕ) : ℝ) * (v / s - 1)) := by
              rw [← Real.exp_add]
        _ = Real.exp 0 := by
              congr 1
              have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                rw [Nat.cast_sub hk, Nat.cast_one]
              have hs_mul : u + ((k - 1 : ℕ) : ℝ) * v = (k : ℝ) * s := by
                dsimp only [s]; field_simp [hkpos.ne']
              rw [hcast] at hs_mul ⊢
              field_simp [hsPos.ne']
              linarith
        _ = 1 := Real.exp_zero
    have hdiv : (u / s) * (v / s) ^ (k - 1) = (u * v ^ (k - 1)) / s ^ k := by
      rw [div_pow, div_mul_div_comm]
      congr 1
      have hk1 : 1 + (k - 1) = k := by omega
      calc
        s * s ^ (k - 1) = s ^ 1 * s ^ (k - 1) := by ring
        _ = s ^ (1 + (k - 1)) := (pow_add s 1 (k - 1)).symm
        _ = s ^ k := by rw [hk1]
    rw [hdiv, div_le_one (pow_pos hsPos k)] at hprod
    exact hprod

/-- Key algebraic step for the Kruskal–Katona induction:
for `2 ≤ k < N` and `x, y ∈ [0, 1]`,
`N · ((N - k) x^k + k y^{k - 1})^{k - 1} ≤ ((N - k + 1) (max x y)^{k - 1} + (k - 1) y^{k - 2})^k`,
and when `y = 0` the same holds even without the `(k - 1) y^{k - 2}` term. -/
private theorem kk_induction_alg {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k < N)
    {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    (N : ℝ) * (((N - k : ℕ) : ℝ) * x ^ k + (k : ℝ) * y ^ (k - 1)) ^ (k - 1) ≤
      (((N - k + 1 : ℕ) : ℝ) * (max x y) ^ (k - 1) +
        (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2))) ^ k := by
  set M : ℝ := max x y
  have hxM : x ≤ M := le_max_left x y
  have hyM : y ≤ M := le_max_right x y
  have hM0 : 0 ≤ M := le_trans hx0 hxM
  rcases eq_or_lt_of_le hM0 with hMeq | hMpos
  · have hxzero : x = 0 := le_antisymm (hxM.trans hMeq.symm.le) hx0
    have hyzero : y = 0 := le_antisymm (hyM.trans hMeq.symm.le) hy0
    have hkp : k ≠ 0 := by omega
    have hk1p : k - 1 ≠ 0 := by omega
    subst hxzero; subst hyzero
    simp only [zero_pow hkp, zero_pow hk1p, mul_zero, add_zero, ↓reduceIte]
    positivity
  · set A : ℝ := ((N - k : ℕ) : ℝ) * x ^ k + (k : ℝ) * y ^ (k - 1)
    set U : ℝ := (N : ℝ) * M ^ (k - 1)
    set V : ℝ := A / M
    have hA0 : 0 ≤ A := by dsimp only [A]; positivity
    have hU0 : 0 ≤ U := by dsimp only [U]; positivity
    have hV0 : 0 ≤ V := div_nonneg hA0 hMpos.le
    have ham := weighted_am_gm_nat (k := k) (by omega) hU0 hV0
    have hUV : U * V ^ (k - 1) = (N : ℝ) * A ^ (k - 1) := by
      dsimp only [U, V]
      rw [div_pow]
      field_simp [hMpos.ne']
    have hxpow : x ^ k / M ≤ M ^ (k - 1) := by
      rw [div_le_iff₀ hMpos]
      calc
        x ^ k ≤ M ^ k := pow_le_pow_left₀ hx0 hxM k
        _ = M ^ (k - 1) * M := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hypow : y ^ (k - 1) / M ≤ if y = 0 then 0 else y ^ (k - 2) := by
      by_cases hyz : y = 0
      · subst hyz
        have hk1p : k - 1 ≠ 0 := by omega
        simp [zero_pow hk1p]
      · simp only [hyz, ↓reduceIte]
        rw [div_le_iff₀ hMpos]
        calc
          y ^ (k - 1) = y ^ (k - 2) * y := by
            conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
          _ ≤ y ^ (k - 2) * M := mul_le_mul_of_nonneg_left hyM (pow_nonneg hy0 _)
    have havg_le :
        (U + ((k - 1 : ℕ) : ℝ) * V) / (k : ℝ) ≤
          ((N - k + 1 : ℕ) : ℝ) * M ^ (k - 1) +
            (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2)) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
      rw [div_le_iff₀ hkpos]
      have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hcast2 : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub hkN.le]
      have hcast3 : ((N - k + 1 : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hkN.le, Nat.cast_one]
      have hV_split : V = ((N - k : ℕ) : ℝ) * (x ^ k / M) + (k : ℝ) * (y ^ (k - 1) / M) := by
        dsimp only [V, A]
        rw [add_div, mul_div_assoc, mul_div_assoc]
      have hterm1 : ((k - 1 : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) * (x ^ k / M)) ≤
          ((k - 1 : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) * M ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxpow (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      have hterm2 : ((k - 1 : ℕ) : ℝ) * ((k : ℝ) * (y ^ (k - 1) / M)) ≤
          (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2)) * (k : ℝ) := by
        by_cases hyz : y = 0
        · simp only [hyz, ↓reduceIte, zero_mul] at hypow ⊢
          have hk1p : k - 1 ≠ 0 := by omega
          simp [zero_pow hk1p]
        · simp only [hyz, ↓reduceIte] at hypow ⊢
          have hmul := mul_le_mul_of_nonneg_left hypow
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) (k - 1)) hkpos.le)
          linarith
      have hid : (N : ℝ) * M ^ (k - 1) + ((k - 1 : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) * M ^ (k - 1)) =
          ((N - k + 1 : ℕ) : ℝ) * M ^ (k - 1) * (k : ℝ) := by
        rw [hcast1, hcast2, hcast3]; ring
      dsimp only [U]
      rw [hV_split, mul_add]
      linarith
    have hnonneg : 0 ≤ (U + ((k - 1 : ℕ) : ℝ) * V) / (k : ℝ) := by positivity
    calc
      (N : ℝ) * A ^ (k - 1) = U * V ^ (k - 1) := hUV.symm
      _ ≤ ((U + ((k - 1 : ℕ) : ℝ) * V) / (k : ℝ)) ^ k := ham
      _ ≤ _ := pow_le_pow_left₀ hnonneg havg_le k

/-- Integer-power Kruskal–Katona induction: for `1 ≤ k ≤ n` and nonempty `A ⊆ slice n k`,
`μ_k(A)^{k - 1} ≤ μ_{k - 1}(∂^d A)^k`. -/
private theorem lowerShadow_pow_le :
    ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ (A : Finset (Fin n → Bool)), A ⊆ slice n k → A.Nonempty →
      sliceMeasure n k A ^ (k - 1) ≤ sliceMeasure n (k - 1) (lowerShadow n k A) ^ k := by
  intro n
  induction n with
  | zero => intro k hk1 hk0; omega
  | succ n ih =>
    intro k hk1 hkn A hA hAne
    classical
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [Nat.sub_self, pow_zero, pow_one]
      rcases hAne with ⟨x, hxA⟩
      have hwx : hammingWeight x = 1 := mem_slice.1 (hA hxA)
      let allFalse : Fin (n + 1) → Bool := fun _ ↦ false
      have hwf : hammingWeight allFalse = 0 := by simp [hammingWeight_eq_card, allFalse]
      have hlt : allFalse < x := by
        refine lt_of_le_of_ne (fun i ↦ by simp [allFalse]) (fun h ↦ ?_)
        rw [← h, hwf] at hwx; omega
      have hmem : allFalse ∈ lowerShadow (n + 1) 1 A :=
        mem_lowerShadow.2 ⟨mem_slice.2 hwf, x, hxA, hlt⟩
      have hge1 : 1 ≤ (lowerShadow (n + 1) 1 A ∩ slice (n + 1) 0).card :=
        Finset.card_pos.2 ⟨allFalse, Finset.mem_inter.2 ⟨hmem, mem_slice.2 hwf⟩⟩
      rw [sliceMeasure_eq, Nat.choose_zero_right, Nat.cast_one, div_one]
      exact_mod_cast hge1
    · by_cases hk_top : k = n + 1
      · subst hk_top
        have hsub_all : slice (n + 1) n ⊆ lowerShadow (n + 1) (n + 1) A := by
          rcases hAne with ⟨x, hxA⟩
          have hx1 : ∀ i : Fin (n + 1), x i = true := by
            have hcard : (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = true).card =
                (Finset.univ : Finset (Fin (n + 1))).card := by
              rw [← hammingWeight_eq_card, mem_slice.1 (hA hxA), Finset.card_univ, Fintype.card_fin]
            have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
            intro i
            have : i ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ x j = true := by
              rw [heq]; exact Finset.mem_univ i
            exact (Finset.mem_filter.1 this).2
          intro y hy
          rw [mem_lowerShadow]
          refine ⟨hy, x, hxA, lt_of_le_of_ne (fun i ↦ by simp [hx1 i]) (fun h ↦ ?_)⟩
          have hwy := mem_slice.1 hy
          rw [h, mem_slice.1 (hA hxA)] at hwy
          omega
        have hμB : sliceMeasure (n + 1) n (lowerShadow (n + 1) (n + 1) A) = 1 := by
          rw [sliceMeasure_eq, Finset.inter_eq_right.2 hsub_all, card_slice,
            div_self (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')]
        simp only [Nat.add_sub_cancel]
        rw [hμB, one_pow]
        exact pow_le_one₀ (sliceMeasure_nonneg _ _ _) (sliceMeasure_le_one (le_rfl) A)
      · -- Main inductive step: `2 ≤ k ≤ n`.
        have hk2 : 2 ≤ k := by omega
        have hkle : k ≤ n := by omega
        -- Split `A` on the last coordinate `Fin.last n`.
        let snoc : (Fin n → Bool) → Bool → (Fin (n + 1) → Bool) := fun u b ↦ Fin.snoc u b
        let init : (Fin (n + 1) → Bool) → (Fin n → Bool) := fun x ↦ Fin.init x
        have hsnoc_init : ∀ x : Fin (n + 1) → Bool, snoc (init x) (x (Fin.last n)) = x := fun x ↦
          Fin.snoc_init_self x
        have hw_snoc : ∀ (u : Fin n → Bool) (b : Bool),
            hammingWeight (snoc u b) = hammingWeight u + (if b = true then 1 else 0) := by
          intro u b
          rw [hammingWeight_eq_card, hammingWeight_eq_card]
          have hsplit :=
            Fin.sum_univ_castSucc (n := n)
              (fun i : Fin (n + 1) ↦ if snoc u b i = true then 1 else 0)
          have hcard1 :
              (Finset.univ.filter fun i : Fin (n + 1) ↦ snoc u b i = true).card =
                ∑ i : Fin (n + 1), if snoc u b i = true then 1 else 0 := by
            simp
          have hcard2 :
              (Finset.univ.filter fun i : Fin n ↦ u i = true).card =
                ∑ i : Fin n, if u i = true then 1 else 0 := by
            simp
          rw [hcard1, hcard2, hsplit]
          have hlast : snoc u b (Fin.last n) = b := by simp [snoc]
          have hcast : ∀ i : Fin n, snoc u b i.castSucc = u i := fun i ↦ by simp [snoc]
          simp [hlast, hcast]
        let A0 : Finset (Fin n → Bool) := Finset.univ.filter fun u ↦ snoc u false ∈ A
        let A1 : Finset (Fin n → Bool) := Finset.univ.filter fun u ↦ snoc u true ∈ A
        have hA0_sub : A0 ⊆ slice n k := by
          intro u hu
          have hmem := hA (Finset.mem_filter.1 hu).2
          have hw := mem_slice.1 hmem
          rw [hw_snoc] at hw
          exact mem_slice.2 (by simpa using hw)
        have hA1_sub : A1 ⊆ slice n (k - 1) := by
          intro u hu
          have hmem := hA (Finset.mem_filter.1 hu).2
          have hw := mem_slice.1 hmem
          rw [hw_snoc] at hw
          simp only [ite_true] at hw
          exact mem_slice.2 (by omega)
        let B := lowerShadow (n + 1) k A
        let B0 : Finset (Fin n → Bool) := Finset.univ.filter fun u ↦ snoc u false ∈ B
        let B1 : Finset (Fin n → Bool) := Finset.univ.filter fun u ↦ snoc u true ∈ B
        have hB0_sub : B0 ⊆ slice n (k - 1) := by
          intro u hu
          have hmem := (mem_lowerShadow.1 (Finset.mem_filter.1 hu).2).1
          have hw := mem_slice.1 hmem
          rw [hw_snoc] at hw
          exact mem_slice.2 (by simpa using hw)
        have hB1_sub : B1 ⊆ slice n (k - 2) := by
          intro u hu
          have hmem := (mem_lowerShadow.1 (Finset.mem_filter.1 hu).2).1
          have hw := mem_slice.1 hmem
          rw [hw_snoc] at hw
          simp only [ite_true] at hw
          exact mem_slice.2 (by omega)
        have hA_card : A.card = A0.card + A1.card := by
          have hpart :=
            Finset.card_filter_add_card_filter_not (s := A) (p := fun x ↦ x (Fin.last n) = false)
          rw [← hpart]
          congr 1
          · refine Finset.card_bij (fun x _ ↦ init x) ?_ ?_ ?_
            · intro x hx
              rcases Finset.mem_filter.1 hx with ⟨hxA, hxf⟩
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              rw [← hxf, hsnoc_init]; exact hxA
            · intro x₁ hx₁ x₂ hx₂ heq
              have h1 := (Finset.mem_filter.1 hx₁).2
              have h2 := (Finset.mem_filter.1 hx₂).2
              rw [← hsnoc_init x₁, ← hsnoc_init x₂, h1, h2, heq]
            · intro u hu
              refine ⟨snoc u false, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).2, ?_⟩, ?_⟩
              · simp [snoc]
              · funext i; simp [init, snoc]
          · refine Finset.card_bij (fun x _ ↦ init x) ?_ ?_ ?_
            · intro x hx
              rcases Finset.mem_filter.1 hx with ⟨hxA, hxf⟩
              have hxt : x (Fin.last n) = true := by cases h : x (Fin.last n) <;> simp_all
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              rw [← hxt, hsnoc_init]; exact hxA
            · intro x₁ hx₁ x₂ hx₂ heq
              have h1 : x₁ (Fin.last n) = true := by
                have := (Finset.mem_filter.1 hx₁).2; cases h : x₁ (Fin.last n) <;> simp_all
              have h2 : x₂ (Fin.last n) = true := by
                have := (Finset.mem_filter.1 hx₂).2; cases h : x₂ (Fin.last n) <;> simp_all
              rw [← hsnoc_init x₁, ← hsnoc_init x₂, h1, h2, heq]
            · intro u hu
              refine ⟨snoc u true, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).2, ?_⟩, ?_⟩
              · simp [snoc]
              · funext i; simp [init, snoc]
        have hB_card : B.card = B0.card + B1.card := by
          have hpart :=
            Finset.card_filter_add_card_filter_not (s := B) (p := fun x ↦ x (Fin.last n) = false)
          rw [← hpart]
          congr 1
          · refine Finset.card_bij (fun x _ ↦ init x) ?_ ?_ ?_
            · intro x hx
              rcases Finset.mem_filter.1 hx with ⟨hxB, hxf⟩
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              rw [← hxf, hsnoc_init]; exact hxB
            · intro x₁ hx₁ x₂ hx₂ heq
              have h1 := (Finset.mem_filter.1 hx₁).2
              have h2 := (Finset.mem_filter.1 hx₂).2
              rw [← hsnoc_init x₁, ← hsnoc_init x₂, h1, h2, heq]
            · intro u hu
              refine ⟨snoc u false, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).2, ?_⟩, ?_⟩
              · simp [snoc]
              · funext i; simp [init, snoc]
          · refine Finset.card_bij (fun x _ ↦ init x) ?_ ?_ ?_
            · intro x hx
              rcases Finset.mem_filter.1 hx with ⟨hxB, hxf⟩
              have hxt : x (Fin.last n) = true := by cases h : x (Fin.last n) <;> simp_all
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              rw [← hxt, hsnoc_init]; exact hxB
            · intro x₁ hx₁ x₂ hx₂ heq
              have h1 : x₁ (Fin.last n) = true := by
                have := (Finset.mem_filter.1 hx₁).2; cases h : x₁ (Fin.last n) <;> simp_all
              have h2 : x₂ (Fin.last n) = true := by
                have := (Finset.mem_filter.1 hx₂).2; cases h : x₂ (Fin.last n) <;> simp_all
              rw [← hsnoc_init x₁, ← hsnoc_init x₂, h1, h2, heq]
            · intro u hu
              refine ⟨snoc u true, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).2, ?_⟩, ?_⟩
              · simp [snoc]
              · funext i; simp [init, snoc]
        -- Inclusions for `B0` and `B1`:
        have hsnoc_lt : ∀ {u v : Fin n → Bool} {b : Bool}, u < v → snoc u b < snoc v b := by
          intro u v b huv
          refine lt_of_le_of_ne (fun i ↦ ?_) (fun h ↦ huv.ne ?_)
          · refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [snoc]
            · simpa [snoc] using huv.le j
          · funext j
            have := congr_fun h j.castSucc
            simpa [snoc] using this
        have hB0_sh : lowerShadow n k A0 ⊆ B0 := by
          intro u hu
          rcases mem_lowerShadow.1 hu with ⟨hus, v, hvA0, huv⟩
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_lowerShadow.2 ⟨?_, snoc v false,
            (Finset.mem_filter.1 hvA0).2, hsnoc_lt huv⟩⟩
          rw [mem_slice, hw_snoc, mem_slice.1 hus]; simp
        have hB0_A1 : A1 ⊆ B0 := by
          intro u hu
          have huA := (Finset.mem_filter.1 hu).2
          have hus := hA1_sub hu
          refine Finset.mem_filter.2
            ⟨Finset.mem_univ _, mem_lowerShadow.2 ⟨?_, snoc u true, huA, ?_⟩⟩
          · rw [mem_slice, hw_snoc, mem_slice.1 hus]; simp
          · refine lt_of_le_of_ne (fun i ↦ ?_) (fun h ↦ ?_)
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp [snoc]
              · simp [snoc]
            · have := congr_fun h (Fin.last n)
              simp [snoc] at this
        have hB1_sh : lowerShadow n (k - 1) A1 ⊆ B1 := by
          intro u hu
          rcases mem_lowerShadow.1 hu with ⟨hus, v, hvA1, huv⟩
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_lowerShadow.2 ⟨?_, snoc v true,
            (Finset.mem_filter.1 hvA1).2, hsnoc_lt huv⟩⟩
          rw [mem_slice, hw_snoc, mem_slice.1 hus]
          simp only [ite_true]; omega
        -- Express `μ_k(A)` and `μ_{k-1}(B)` in terms of `α = μ_k(A0)` and `β = μ_{k-1}(A1)`.
        set α := sliceMeasure n k A0
        set β := sliceMeasure n (k - 1) A1
        have hα0 : 0 ≤ α := sliceMeasure_nonneg _ _ _
        have hβ0 : 0 ≤ β := sliceMeasure_nonneg _ _ _
        let N : ℕ := n + 1
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
        -- Binomial absorption: `(n + 1) * binom(n, j) = (j + 1) * binom(n + 1, j + 1)` for `j ≤ n`.
        have habs : ∀ j : ℕ, j ≤ n → (n + 1) * n.choose j = (j + 1) * (n + 1).choose (j + 1) := by
          intro j hj
          have h1 := Nat.choose_mul_factorial_mul_factorial hj
          have h2 := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ n + 1 by omega)
          have hsub : n + 1 - (j + 1) = n - j := by omega
          rw [hsub] at h2
          have hpos : 0 < j.factorial * (n - j).factorial :=
            Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (n - j))
          have hmul :
              ((n + 1) * n.choose j) * (j.factorial * (n - j).factorial) =
              ((j + 1) * (n + 1).choose (j + 1)) * (j.factorial * (n - j).factorial) := by
            calc
              ((n + 1) * n.choose j) * (j.factorial * (n - j).factorial)
                  = (n + 1) * (n.choose j * j.factorial * (n - j).factorial) := by ring
              _ = (n + 1) * n.factorial := by rw [h1]
              _ = (n + 1).factorial := (Nat.factorial_succ n).symm
              _ = (n + 1).choose (j + 1) * (j + 1).factorial * (n - j).factorial := h2.symm
              _ = (n + 1).choose (j + 1) * ((j + 1) * j.factorial) * (n - j).factorial := by
                    rw [Nat.factorial_succ]
              _ = ((j + 1) * (n + 1).choose (j + 1)) * (j.factorial * (n - j).factorial) := by ring
          exact Nat.eq_of_mul_eq_mul_right hpos hmul
        have hbin1 : (N : ℝ) * (n.choose k : ℝ) = ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by
          have hnat : (n + 1) * n.choose k = (n + 1 - k) * (n + 1).choose k := by
            simpa [mul_comm] using Nat.choose_mul_succ_eq n k
          exact_mod_cast hnat
        have hbin2 : (N : ℝ) * (n.choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
          have hnat : (n + 1) * n.choose (k - 1) = k * (n + 1).choose k := by
            have h := habs (k - 1) (by omega)
            have hk_eq : k - 1 + 1 = k := by omega
            simpa [hk_eq] using h
          exact_mod_cast hnat
        have hbin3 : (N : ℝ) * (n.choose (k - 1) : ℝ) =
            ((N - k + 1 : ℕ) : ℝ) * (N.choose (k - 1) : ℝ) := by
          have hnat : (n + 1) * n.choose (k - 1) = (n + 1 - k + 1) * (n + 1).choose (k - 1) := by
            have h := Nat.choose_mul_succ_eq n (k - 1)
            have hsub : n + 1 - (k - 1) = n + 1 - k + 1 := by omega
            rw [hsub] at h
            simpa [mul_comm] using h
          exact_mod_cast hnat
        have hbin4 : (N : ℝ) * (n.choose (k - 2) : ℝ) =
            ((k - 1 : ℕ) : ℝ) * (N.choose (k - 1) : ℝ) := by
          have hnat : (n + 1) * n.choose (k - 2) = (k - 1) * (n + 1).choose (k - 1) := by
            have h := habs (k - 2) (by omega)
            have hk_eq : k - 2 + 1 = k - 1 := by omega
            simpa [hk_eq] using h
          exact_mod_cast hnat
        have hμA_eq : (N : ℝ) * sliceMeasure N k A = ((N - k : ℕ) : ℝ) * α + (k : ℝ) * β := by
          have hposN : (0 : ℝ) < (N.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
          have hpos1 : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkle)
          have hpos2 : (0 : ℝ) < (n.choose (k - 1) : ℝ) :=
            Nat.cast_pos.2 (Nat.choose_pos (by omega))
          dsimp only [α, β]
          rw [sliceMeasure_of_subset hA, sliceMeasure_of_subset hA0_sub,
            sliceMeasure_of_subset hA1_sub, hA_card]
          rw [Nat.cast_add A0.card A1.card]
          have hlhs :
              (N : ℝ) * (((A0.card : ℝ) + (A1.card : ℝ)) / (N.choose k : ℝ)) *
                ((N.choose k : ℝ) * (n.choose k : ℝ) * (n.choose (k - 1) : ℝ)) =
              (A0.card : ℝ) * (n.choose (k - 1) : ℝ) * ((N : ℝ) * (n.choose k : ℝ)) +
                (A1.card : ℝ) * (n.choose k : ℝ) * ((N : ℝ) * (n.choose (k - 1) : ℝ)) := by
            field_simp [hposN.ne']
          have hrhs :
              (((N - k : ℕ) : ℝ) * ((A0.card : ℝ) / (n.choose k : ℝ)) +
                (k : ℝ) * ((A1.card : ℝ) / (n.choose (k - 1) : ℝ))) *
                ((N.choose k : ℝ) * (n.choose k : ℝ) * (n.choose (k - 1) : ℝ)) =
              (A0.card : ℝ) * (n.choose (k - 1) : ℝ) * (((N - k : ℕ) : ℝ) * (N.choose k : ℝ)) +
                (A1.card : ℝ) * (n.choose k : ℝ) * ((k : ℝ) * (N.choose k : ℝ)) := by
            field_simp [hpos1.ne', hpos2.ne']
          have hden : ((N.choose k : ℝ) * (n.choose k : ℝ) * (n.choose (k - 1) : ℝ)) ≠ 0 := by
            positivity
          apply mul_right_cancel₀ hden
          rw [hlhs, hrhs, hbin1, hbin2]
        have hB_sub : B ⊆ slice N (k - 1) := fun y hy ↦ (mem_lowerShadow.1 hy).1
        have hμB_eq : (N : ℝ) * sliceMeasure N (k - 1) B =
            ((N - k + 1 : ℕ) : ℝ) * sliceMeasure n (k - 1) B0 +
              ((k - 1 : ℕ) : ℝ) * sliceMeasure n (k - 2) B1 := by
          have hposN : (0 : ℝ) < (N.choose (k - 1) : ℝ) :=
            Nat.cast_pos.2 (Nat.choose_pos (by omega))
          have hpos1 : (0 : ℝ) < (n.choose (k - 1) : ℝ) :=
            Nat.cast_pos.2 (Nat.choose_pos (by omega))
          have hpos2 : (0 : ℝ) < (n.choose (k - 2) : ℝ) :=
            Nat.cast_pos.2 (Nat.choose_pos (by omega))
          rw [sliceMeasure_of_subset hB_sub, sliceMeasure_of_subset hB0_sub,
            sliceMeasure_of_subset hB1_sub, hB_card]
          rw [Nat.cast_add B0.card B1.card]
          have hlhs :
              (N : ℝ) * (((B0.card : ℝ) + (B1.card : ℝ)) / (N.choose (k - 1) : ℝ)) *
                ((N.choose (k - 1) : ℝ) * (n.choose (k - 1) : ℝ) * (n.choose (k - 2) : ℝ)) =
              (B0.card : ℝ) * (n.choose (k - 2) : ℝ) * ((N : ℝ) * (n.choose (k - 1) : ℝ)) +
                (B1.card : ℝ) * (n.choose (k - 1) : ℝ) * ((N : ℝ) * (n.choose (k - 2) : ℝ)) := by
            field_simp [hposN.ne']
          have hrhs :
              (((N - k + 1 : ℕ) : ℝ) * ((B0.card : ℝ) / (n.choose (k - 1) : ℝ)) +
                ((k - 1 : ℕ) : ℝ) * ((B1.card : ℝ) / (n.choose (k - 2) : ℝ))) *
                ((N.choose (k - 1) : ℝ) * (n.choose (k - 1) : ℝ) * (n.choose (k - 2) : ℝ)) =
              (B0.card : ℝ) * (n.choose (k - 2) : ℝ) *
                  (((N - k + 1 : ℕ) : ℝ) * (N.choose (k - 1) : ℝ)) +
                (B1.card : ℝ) * (n.choose (k - 1) : ℝ) *
                  (((k - 1 : ℕ) : ℝ) * (N.choose (k - 1) : ℝ)) := by
            field_simp [hpos1.ne', hpos2.ne']
          have hden :
              ((N.choose (k - 1) : ℝ) * (n.choose (k - 1) : ℝ) * (n.choose (k - 2) : ℝ)) ≠ 0 := by
            positivity
          apply mul_right_cancel₀ hden
          rw [hlhs, hrhs, hbin3, hbin4]
        -- Set `x = α^{1/k}` and `y = β^{1/(k-1)}`, and apply IH to `A0` and `A1`.
        set x : ℝ := α ^ ((k : ℝ)⁻¹)
        set y : ℝ := β ^ (((k - 1 : ℕ) : ℝ)⁻¹)
        have hx0 : 0 ≤ x := Real.rpow_nonneg hα0 _
        have hy0 : 0 ≤ y := Real.rpow_nonneg hβ0 _
        have hxk : x ^ k = α := by
          dsimp only [x]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hα0, inv_mul_cancel₀ (by positivity),
            Real.rpow_one]
        have hyk1 : y ^ (k - 1) = β := by
          dsimp only [y]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0,
            inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), Real.rpow_one]
        have hB0_ge_x : x ^ (k - 1) ≤ sliceMeasure n (k - 1) B0 := by
          by_cases hA0ne : A0.Nonempty
          · have hih0 := ih k (by omega) hkle A0 hA0_sub hA0ne
            have hle : sliceMeasure n k A0 ^ (k - 1) ≤ sliceMeasure n (k - 1) B0 ^ k :=
              hih0.trans (pow_le_pow_left₀ (sliceMeasure_nonneg _ _ _) (sliceMeasure_mono hB0_sh) k)
            have hpow : (x ^ (k - 1)) ^ k ≤ sliceMeasure n (k - 1) B0 ^ k := by
              calc
                (x ^ (k - 1)) ^ k = (x ^ k) ^ (k - 1) := by rw [← pow_mul, mul_comm, pow_mul]
                _ = α ^ (k - 1) := by rw [hxk]
                _ ≤ sliceMeasure n (k - 1) B0 ^ k := hle
            exact le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (sliceMeasure_nonneg _ _ _) hpow
          · have hαz : α = 0 := by
              dsimp only [α]
              rw [Finset.not_nonempty_iff_eq_empty.1 hA0ne, sliceMeasure_empty]
            have hxz : x = 0 := by
              dsimp only [x]; rw [hαz, Real.zero_rpow (inv_ne_zero (by positivity))]
            rw [hxz, zero_pow (by omega : k - 1 ≠ 0)]
            exact sliceMeasure_nonneg _ _ _
        have hB0_ge_y : y ^ (k - 1) ≤ sliceMeasure n (k - 1) B0 := by
          rw [hyk1]
          exact sliceMeasure_mono hB0_A1
        have hB0_ge : (max x y) ^ (k - 1) ≤ sliceMeasure n (k - 1) B0 := by
          rcases le_total x y with hxy | hyx
          · rw [max_eq_right hxy]; exact hB0_ge_y
          · rw [max_eq_left hyx]; exact hB0_ge_x
        have hB1_ge :
            (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2)) ≤
              ((k - 1 : ℕ) : ℝ) * sliceMeasure n (k - 2) B1 := by
          by_cases hyz : y = 0
          · simp only [hyz, ↓reduceIte]
            exact mul_nonneg (Nat.cast_nonneg _) (sliceMeasure_nonneg _ _ _)
          · simp only [hyz, ↓reduceIte]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hA1ne : A1.Nonempty := by
              by_contra h
              have hβz : β = 0 := by
                dsimp only [β]
                rw [Finset.not_nonempty_iff_eq_empty.1 h, sliceMeasure_empty]
              apply hyz
              dsimp only [y]
              rw [hβz, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 (by omega)))]
            have hih1 := ih (k - 1) (by omega) (by omega) A1 hA1_sub hA1ne
            have hle : sliceMeasure n (k - 1) A1 ^ (k - 2) ≤
                sliceMeasure n (k - 2) B1 ^ (k - 1) := by
              have hsub2 : k - 1 - 1 = k - 2 := by omega
              rw [hsub2] at hih1
              exact hih1.trans (pow_le_pow_left₀ (sliceMeasure_nonneg _ _ _)
                (sliceMeasure_mono hB1_sh) (k - 1))
            have hpow : (y ^ (k - 2)) ^ (k - 1) ≤ sliceMeasure n (k - 2) B1 ^ (k - 1) := by
              calc
                (y ^ (k - 2)) ^ (k - 1) = (y ^ (k - 1)) ^ (k - 2) := by
                  rw [← pow_mul, mul_comm, pow_mul]
                _ = β ^ (k - 2) := by rw [hyk1]
                _ ≤ sliceMeasure n (k - 2) B1 ^ (k - 1) := hle
            exact le_of_pow_le_pow_left₀ (by omega : k - 1 ≠ 0) (sliceMeasure_nonneg _ _ _) hpow
        have halg := kk_induction_alg (N := N) hk2 (by omega) hx0 hy0
        rw [hxk, hyk1, ← hμA_eq] at halg
        have hB_lower :
            (((N - k + 1 : ℕ) : ℝ) * (max x y) ^ (k - 1) +
              (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2))) ≤
            (N : ℝ) * sliceMeasure N (k - 1) B := by
          rw [hμB_eq]
          exact add_le_add (mul_le_mul_of_nonneg_left hB0_ge (Nat.cast_nonneg _)) hB1_ge
        have hLHS_nonneg :
            0 ≤ ((N - k + 1 : ℕ) : ℝ) * (max x y) ^ (k - 1) +
              (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2)) := by
          split_ifs <;> positivity
        have hNpow :
            (N : ℝ) ^ k * sliceMeasure N k A ^ (k - 1) ≤
              (N : ℝ) ^ k * sliceMeasure N (k - 1) B ^ k := by
          calc
            (N : ℝ) ^ k * sliceMeasure N k A ^ (k - 1)
                = (N : ℝ) * ((N : ℝ) * sliceMeasure N k A) ^ (k - 1) := by
                  rw [mul_pow, ← mul_assoc]
                  congr 1
                  conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
            _ ≤ (((N - k + 1 : ℕ) : ℝ) * (max x y) ^ (k - 1) +
                  (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2))) ^ k := halg
            _ ≤ ((N : ℝ) * sliceMeasure N (k - 1) B) ^ k :=
                  pow_le_pow_left₀ hLHS_nonneg hB_lower k
            _ = (N : ℝ) ^ k * sliceMeasure N (k - 1) B ^ k := mul_pow _ _ _
        exact le_of_mul_le_mul_left hNpow (pow_pos hN_pos k)

/-- For `n ≥ 2`, `1 ≤ k ≤ n`, and `A ⊆ slice n k`,
`μ_k(A)^{1 - 1/n} ≤ μ_{k - 1}(∂^d A)`. -/
theorem kruskalKatona_lower {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : Finset (Fin n → Bool)} (hA : A ⊆ slice n k) :
    sliceMeasure n k A ^ (1 - (n : ℝ)⁻¹) ≤ sliceMeasure n (k - 1) (lowerShadow n k A) := by
  have hexp_pos : 0 < 1 - (n : ℝ)⁻¹ := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    linarith
  by_cases hAne : A.Nonempty
  · have hpow := lowerShadow_pow_le n k hk1 hkn A hA hAne
    have hμA0 : 0 ≤ sliceMeasure n k A := sliceMeasure_nonneg _ _ _
    have hμA1 : sliceMeasure n k A ≤ 1 := sliceMeasure_le_one hkn A
    have hμB0 : 0 ≤ sliceMeasure n (k - 1) (lowerShadow n k A) := sliceMeasure_nonneg _ _ _
    have hμA_pos : 0 < sliceMeasure n k A := by
      rw [sliceMeasure_of_subset hA]
      exact div_pos (Nat.cast_pos.2 hAne.card_pos) (Nat.cast_pos.2 (Nat.choose_pos hkn))
    have hstep1 : sliceMeasure n k A ^ (1 - (k : ℝ)⁻¹) ≤
        sliceMeasure n (k - 1) (lowerShadow n k A) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
      have hcast : 1 - (k : ℝ)⁻¹ = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
        field_simp [hkpos.ne']
      rw [hcast]
      have hrpow_le :
          (sliceMeasure n k A ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ))) ^ k ≤
            sliceMeasure n (k - 1) (lowerShadow n k A) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hμA0, div_mul_cancel₀ _ hkpos.ne',
          Real.rpow_natCast]
        exact hpow
      exact le_of_pow_le_pow_left₀ (by omega : k ≠ 0) hμB0 hrpow_le
    have hexp_le : 1 - (k : ℝ)⁻¹ ≤ 1 - (n : ℝ)⁻¹ := by
      have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have hinv : (n : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ (Nat.cast_pos.2 hk1) hkn'
      linarith
    exact (Real.rpow_le_rpow_of_exponent_ge hμA_pos hμA1 hexp_le).trans hstep1
  · rw [Finset.not_nonempty_iff_eq_empty.1 hAne, sliceMeasure_empty, Real.zero_rpow hexp_pos.ne']
    exact sliceMeasure_nonneg _ _ _

/-- For `n ≥ 2`, `k < n`, and `A ⊆ slice n k`,
`μ_k(A)^{1 - 1/n} ≤ μ_{k + 1}(∂^u A)`. -/
theorem kruskalKatona_upper {n k : ℕ} (hn : 2 ≤ n) (hkn : k < n)
    {A : Finset (Fin n → Bool)} (hA : A ⊆ slice n k) :
    sliceMeasure n k A ^ (1 - (n : ℝ)⁻¹) ≤ sliceMeasure n (k + 1) (upperShadow n k A) := by
  classical
  have hAc : A.image cubeComplement ⊆ slice n (n - k) := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨x, hxA, rfl⟩
    exact (cubeComplement_mem_slice hkn.le).2 (hA hxA)
  have hlow := kruskalKatona_lower hn (by omega : 1 ≤ n - k) (Nat.sub_le n k) hAc
  rw [sliceMeasure_image_cubeComplement hkn.le, lowerShadow_image_cubeComplement hkn] at hlow
  have hnk : n - k - 1 = n - (k + 1) := by omega
  rw [hnk, sliceMeasure_image_cubeComplement (by omega : k + 1 ≤ n)] at hlow
  exact hlow

/-- Iterated upper-shadow Kruskal–Katona density inequality: for `n ≥ 2`, `k + t ≤ n`, and
`A ⊆ slice n k`, `μ_k(A)^{(1 - 1/n)^t} ≤ μ_{k + t}(∂^{t·u} A)`. -/
theorem kruskalKatona_iterUpper {n k t : ℕ} (hn : 2 ≤ n) (hkt : k + t ≤ n)
    {A : Finset (Fin n → Bool)} (hA : A ⊆ slice n k) :
    sliceMeasure n k A ^ ((1 - (n : ℝ)⁻¹) ^ t) ≤
      sliceMeasure n (k + t) (iterUpperShadow n k t A) := by
  have hbase0 : 0 ≤ 1 - (n : ℝ)⁻¹ := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    linarith
  induction t with
  | zero =>
    simp [Finset.inter_eq_left.2 hA]
  | succ t ih =>
    have hih := ih (by omega)
    have hstep := kruskalKatona_upper hn (k := k + t) (by omega)
      (iterUpperShadow_subset_slice n k t A)
    rw [iterUpperShadow_succ, ← Nat.add_assoc]
    calc
      sliceMeasure n k A ^ ((1 - (n : ℝ)⁻¹) ^ (t + 1))
          = (sliceMeasure n k A ^ ((1 - (n : ℝ)⁻¹) ^ t)) ^ (1 - (n : ℝ)⁻¹) := by
            rw [pow_succ, Real.rpow_mul (sliceMeasure_nonneg _ _ _)]
      _ ≤ sliceMeasure n (k + t) (iterUpperShadow n k t A) ^ (1 - (n : ℝ)⁻¹) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (sliceMeasure_nonneg _ _ _) _) hih hbase0
      _ ≤ sliceMeasure n (k + t + 1) (upperShadow n (k + t) (iterUpperShadow n k t A)) := hstep

/-- Iterated lower-shadow Kruskal–Katona density inequality: for `n ≥ 2`, `t ≤ k ≤ n`, and
`A ⊆ slice n k`, `μ_k(A)^{(1 - 1/n)^t} ≤ μ_{k - t}(∂^{t·d} A)`. -/
theorem kruskalKatona_iterLower {n k t : ℕ} (hn : 2 ≤ n) (htk : t ≤ k) (hkn : k ≤ n)
    {A : Finset (Fin n → Bool)} (hA : A ⊆ slice n k) :
    sliceMeasure n k A ^ ((1 - (n : ℝ)⁻¹) ^ t) ≤
      sliceMeasure n (k - t) (iterLowerShadow n k t A) := by
  classical
  have hAc : A.image cubeComplement ⊆ slice n (n - k) := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨x, hxA, rfl⟩
    exact (cubeComplement_mem_slice hkn).2 (hA hxA)
  have hup := kruskalKatona_iterUpper hn (k := n - k) (t := t) (by omega) hAc
  rw [sliceMeasure_image_cubeComplement hkn, iterUpperShadow_image_cubeComplement htk hkn] at hup
  have hnk : n - k + t = n - (k - t) := by omega
  rw [hnk, sliceMeasure_image_cubeComplement (by omega : k - t ≤ n)] at hup
  exact hup



end Cslib.Combinatorics.SetFamily
