/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SmallBias
public import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Linear `k`-wise independent subspaces and BCH parity-check matrices

A matrix over `𝔽₂` with column vectors `c : κ → ι → Bool` generates the linear subspace
`Cslib.BitString.rowSpace c` of `κ → Bool` consisting of all vectors `j ↦ c j ⬝ᵥ x`. Pushing the
uniform distribution on `ι → Bool` through this linear map produces the uniform distribution on
`rowSpace c` (`Cslib.BitString.uniformOfFintype_map_dotProduct_eq_uniformOfFinset`), which is
`k`-wise independent (`IsKWiseSmallBias k 0`) if and only if every nonempty sum of at most `k`
columns `c j` is nonzero (`Cslib.BitString.isKWiseSmallBias_uniformOfFinset_rowSpace_iff`,
[O'Donnell, Proposition 6.31][ODonnell2014]).

Over a finite field `F` of size `2 ^ ℓ` (characteristic `2`), a Vandermonde matrix on the elements
of `F` expanded into `𝔽₂`-coordinates yields a `((k - 1) * ℓ + 1) × 2 ^ ℓ` parity-check matrix
whose columns are `k`-wise linearly independent (`Cslib.BitString.exists_bchMatrix_kwise_indep`,
[O'Donnell, Theorem 6.32][ODonnell2014]). Deleting all rows corresponding to even nonzero powers
preserves `k`-wise linear independence by Frobenius squaring `(∑ β_j)² = ∑ β_j²` in
characteristic `2`, reducing the number of rows to `⌊k / 2⌋ * ℓ + 1` and producing a `k`-wise
independent subspace of `BitString n` of size at most `2 * (2 * n) ^ (k / 2)`
(`Cslib.BitString.exists_bchOddMatrix_kwise_indep`,
`Cslib.BitString.exists_kwise_indep_rowSpace_card_le`,
[O'Donnell, Exercise 6.27][ODonnell2014]; Alon, Babai, and Itai, 1986).
For `k = 2`, distinct nonzero vectors in `BitString ℓ` already suffice with `m = ℓ` rows for
`n < 2 ^ ℓ`, yielding a pairwise independent subspace of size at most `2 * n`
(`Cslib.BitString.exists_pairwise_indep_matrix_of_lt_two_pow`,
`Cslib.BitString.exists_pairwise_indep_rowSpace_card_le`,
[O'Donnell, Exercise 6.26][ODonnell2014]).

## Main definitions

* `Cslib.BitString.rowSpace`: the `𝔽₂`-linear subspace spanned by the rows of a binary matrix.
* `Cslib.BitString.bchCols`: the Vandermonde / BCH parity-check columns over `𝔽₂`.
* `Cslib.BitString.bchOddCols`: the Frobenius-halved BCH columns keeping only row `0` and odd
  powers.

## Main results

* `Cslib.BitString.uniformOfFintype_map_dotProduct_eq_uniformOfFinset`: pushing uniform bits
  through a linear map yields the uniform distribution on its image subspace.
* `Cslib.BitString.isKWiseSmallBias_uniformOfFinset_rowSpace_iff`: Proposition 6.31 (both
  directions).
* `Cslib.BitString.exists_bchMatrix_kwise_indep`: Theorem 6.32.
* `Cslib.BitString.exists_pairwise_indep_matrix_of_lt_two_pow`,
  `Cslib.BitString.exists_pairwise_indep_rowSpace_card_le`: Exercise 6.26.
* `Cslib.BitString.exists_bchOddMatrix_kwise_indep`,
  `Cslib.BitString.exists_kwise_indep_rowSpace_card_le`: Exercise 6.27.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Proposition 6.31, Theorem 6.32, Exercises
  6.26–6.27][ODonnell2014]
-/

@[expose] public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators ENNReal Matrix

section LinearCharacterization

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The linear subspace of `κ → Bool` spanned by the rows of the binary matrix with columns
`c : κ → ι → Bool`, namely `{j ↦ c j ⬝ᵥ x | x : ι → Bool}`. -/
def rowSpace (c : κ → ι → Bool) : Finset (κ → Bool) :=
  univ.image fun x j => c j ⬝ᵥ x

/-- The row space of a binary matrix is nonempty (it contains `0`). -/
theorem rowSpace_nonempty (c : κ → ι → Bool) : (rowSpace c).Nonempty :=
  ⟨fun j => c j ⬝ᵥ 0, mem_image.2 ⟨0, mem_univ 0, rfl⟩⟩

/-- The zero vector belongs to `rowSpace c`. -/
theorem zero_mem_rowSpace (c : κ → ι → Bool) : (0 : κ → Bool) ∈ rowSpace c :=
  mem_image.2 ⟨0, mem_univ 0, funext fun j => dotProduct_zero (c j)⟩

/-- `rowSpace c` is closed under bitwise XOR addition. -/
theorem add_mem_rowSpace {c : κ → ι → Bool} {y₁ y₂ : κ → Bool}
    (h₁ : y₁ ∈ rowSpace c) (h₂ : y₂ ∈ rowSpace c) : y₁ + y₂ ∈ rowSpace c := by
  obtain ⟨x₁, -, rfl⟩ := mem_image.1 h₁
  obtain ⟨x₂, -, rfl⟩ := mem_image.1 h₂
  exact mem_image.2 ⟨x₁ + x₂, mem_univ _, funext fun j => dotProduct_add (c j) x₁ x₂⟩

/-- The row space of a matrix with `|ι|` rows has cardinality at most `2 ^ |ι|`. -/
theorem card_rowSpace_le (c : κ → ι → Bool) : #(rowSpace c) ≤ 2 ^ Fintype.card ι := by
  refine card_image_le.trans ?_
  simp

private theorem card_fiber_dotProduct_eq (c : κ → ι → Bool) {y : κ → Bool}
    (hy : y ∈ rowSpace c) :
    #{x : ι → Bool | (fun j => c j ⬝ᵥ x) = y} =
      #{x : ι → Bool | (fun j => c j ⬝ᵥ x) = 0} := by
  obtain ⟨x₀, -, rfl⟩ := mem_image.1 hy
  refine card_bij (fun x _ => x + x₀) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨mem_univ _, funext fun j => ?_⟩
    rw [dotProduct_add, congrFun hx.right j, Pi.zero_apply]
    cases c j ⬝ᵥ x₀ <;> rfl
  · intro x₁ _ x₂ _ h
    exact add_right_cancel h
  · intro z hz
    rw [mem_filter] at hz
    refine ⟨z + x₀, mem_filter.2 ⟨mem_univ _, funext fun j => ?_⟩, by simp [add_assoc]⟩
    rw [dotProduct_add, congrFun hz.right j, Pi.zero_apply, zero_add]

/-- Pushing the uniform distribution on `ι → Bool` through the linear map `x ↦ (j ↦ c j ⬝ᵥ x)`
yields the uniform distribution on `rowSpace c`. -/
theorem uniformOfFintype_map_dotProduct_eq_uniformOfFinset (c : κ → ι → Bool) :
    (PMF.uniformOfFintype (ι → Bool)).map (fun x j => c j ⬝ᵥ x) =
      PMF.uniformOfFinset (rowSpace c) (rowSpace_nonempty c) := by
  ext y
  rw [PMF.map_apply, PMF.uniformOfFinset_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := y), sum_ite, sum_const, nsmul_eq_mul,
    mul_zero, add_zero]
  by_cases hy : y ∈ rowSpace c
  · rw [ite_eq_left hy, card_fiber_dotProduct_eq c hy]
    set k := #{x : ι → Bool | (fun j => c j ⬝ᵥ x) = 0}
    have hk0 : k ≠ 0 := by
      have h0 : (0 : ι → Bool) ∈ ({x : ι → Bool | (fun j => c j ⬝ᵥ x) = 0} : Finset (ι → Bool)) :=
        mem_filter.2 ⟨mem_univ _, funext fun j => dotProduct_zero (c j)⟩
      exact (card_pos.2 ⟨0, h0⟩).ne'
    have hcard : Fintype.card (ι → Bool) = #(rowSpace c) * k := by
      rw [← card_univ, card_eq_sum_card_fiberwise (f := fun x j => c j ⬝ᵥ x)
        (t := rowSpace c) (fun x _ => mem_image.2 ⟨x, mem_univ x, rfl⟩)]
      rw [sum_congr rfl fun z hz => card_fiber_dotProduct_eq c hz, sum_const, smul_eq_mul]
    rw [hcard, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2
      (rowSpace_nonempty c).card_pos.ne')) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm (#(rowSpace c) : ℝ≥0∞)⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hk0) (ENNReal.natCast_ne_top _), one_mul]
  · rw [ite_eq_right hy]
    have hempty : ({x : ι → Bool | (fun j => c j ⬝ᵥ x) = y} : Finset (ι → Bool)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x _ hx
      exact hy (mem_image.2 ⟨x, mem_univ x, hx⟩)
    simp [hempty]

/-- Pushing the uniform distribution on `ι → Bool` through `x ↦ (j ↦ c j ⬝ᵥ x)` is `k`-wise
independent (`IsKWiseSmallBias k 0`) if and only if every nonempty sum of at most `k` columns
`c j` is nonzero. -/
theorem isKWiseSmallBias_map_dotProduct_iff [DecidableEq κ] {k : ℕ} (c : κ → ι → Bool) :
    IsKWiseSmallBias k 0 ((PMF.uniformOfFintype (ι → Bool)).map fun x j => c j ⬝ᵥ x) ↔
      ∀ T : Finset κ, T.Nonempty → #T ≤ k → ∑ j ∈ T, c j ≠ 0 := by
  refine ⟨fun h T hT hTk hsum => ?_, fun h =>
    isSmallBias_uniformOfFintype.isKWiseSmallBias_map_dotProduct h⟩
  have hbias := h T hT hTk
  rw [bias_map_dotProduct, bias_uniformOfFintype] at hbias
  have hempty : ({i : ι | (∑ j ∈ T, c j) i} : Finset ι) = ∅ := by
    rw [filter_eq_empty_iff]
    intro i _
    rw [hsum]
    simp
  rw [hempty] at hbias
  norm_num at hbias

/-- **Linear `k`-wise independence characterization** [O'Donnell, Proposition 6.31][ODonnell2014]:
the uniform distribution on the row space of a binary matrix with columns `c j` is `k`-wise
independent if and only if every nonempty sum of at most `k` columns `c j` is nonzero. -/
theorem isKWiseSmallBias_uniformOfFinset_rowSpace_iff [DecidableEq κ] {k : ℕ} (c : κ → ι → Bool) :
    IsKWiseSmallBias k 0 (PMF.uniformOfFinset (rowSpace c) (rowSpace_nonempty c)) ↔
      ∀ T : Finset κ, T.Nonempty → #T ≤ k → ∑ j ∈ T, c j ≠ 0 := by
  rw [← uniformOfFintype_map_dotProduct_eq_uniformOfFinset c]
  exact isKWiseSmallBias_map_dotProduct_iff c

end LinearCharacterization

section VandermondeAndFrobenius

/-- **Vandermonde nonvanishing of power sums**: if `f : α → F` is injective into a field `F`, then
for every nonempty `T` with `#T ≤ k`, some power sum `∑ a ∈ T, f a ^ r` with `r < k` is nonzero. -/
theorem exists_sum_pow_ne_zero_of_injective {F α : Type*} [Field F]
    {f : α → F} (hf : Function.Injective f) {k : ℕ} {T : Finset α}
    (hT : T.Nonempty) (hTk : #T ≤ k) :
    ∃ r < k, ∑ a ∈ T, f a ^ r ≠ 0 := by
  classical
  by_contra h
  push Not at h
  set s := #T
  let e : Fin s ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let v : Fin s → F := fun i => f (e i).val
  have hv : Function.Injective v := fun i j hij =>
    e.injective (Subtype.ext (hf hij))
  have hdet : (Matrix.vandermonde v)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hmul : (Matrix.vandermonde v)ᵀ.mulVec (fun _ : Fin s => (1 : F)) = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      mul_one, Pi.zero_apply]
    have hsum : ∑ i : Fin s, f (e i).val ^ (r : ℕ) = ∑ a ∈ T, f a ^ (r : ℕ) := by
      rw [← Finset.sum_attach T (fun a => f a ^ (r : ℕ))]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hsum]
    exact h r.val (lt_of_lt_of_le r.isLt hTk)
  have h1 : (fun _ : Fin s => (1 : F)) = 0 := by
    have hinv := Matrix.nonsing_inv_mul (Matrix.vandermonde v)ᵀ (isUnit_iff_ne_zero.mpr hdet)
    rw [← Matrix.one_mulVec (fun _ : Fin s => (1 : F)), ← hinv, ← Matrix.mulVec_mulVec, hmul,
      Matrix.mulVec_zero]
  exact one_ne_zero (congrFun h1 ⟨0, hT.card_pos⟩)

/-- **Frobenius halving of Vandermonde power sums in characteristic `2`**
[O'Donnell, Exercise 6.27][ODonnell2014]: if `f : α → F` is injective into a field `F` of
characteristic `2`, then for every nonempty `T` with `#T ≤ k`, either `(#T : F) ≠ 0` or some odd
power sum `∑ a ∈ T, f a ^ (2 * i + 1)` with `i < k / 2` is nonzero. -/
theorem card_ne_zero_or_exists_sum_odd_pow_ne_zero {F α : Type*} [Field F] [CharP F 2]
    {f : α → F} (hf : Function.Injective f) {k : ℕ} {T : Finset α}
    (hT : T.Nonempty) (hTk : #T ≤ k) :
    (#T : F) ≠ 0 ∨ ∃ i < k / 2, ∑ a ∈ T, f a ^ (2 * i + 1) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h0, hodd⟩ := h
  have hall : ∀ r < k, ∑ a ∈ T, f a ^ r = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hrk
      by_cases hr0 : r = 0
      · subst hr0
        simpa [pow_zero] using h0
      · by_cases heven : r % 2 = 0
        · have hdiv : r / 2 < r := Nat.div_lt_self (Nat.pos_of_ne_zero hr0) one_lt_two
          have hpow : ∀ a ∈ T, f a ^ r = (f a ^ (r / 2)) ^ 2 := fun a _ => by
            rw [← pow_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero heven)]
          rw [sum_congr rfl hpow, ← sum_pow_char 2 T (fun a => f a ^ (r / 2)),
            ih (r / 2) hdiv (lt_trans hdiv hrk), zero_pow two_ne_zero]
        · have hlt : r / 2 < k / 2 := by omega
          have hreq : r = 2 * (r / 2) + 1 := by omega
          rw [hreq]
          exact hodd (r / 2) hlt
  obtain ⟨r, hrk, hrne⟩ := exists_sum_pow_ne_zero_of_injective hf hT hTk
  exact hrne (hall r hrk)

end VandermondeAndFrobenius

section BCHConstruction

variable {F : Type*} [Field F] [CharP F 2] {ℓ : ℕ}

/-- The binary BCH parity-check columns over a field `F` encoded by `bits : F ≃+ BitString ℓ`:
entry `inl ()` is `true` (the all-ones row `α ^ 0`), and entry `inr (i, r)` is bit `r` of
`α ^ (i + 1)` for `i < k - 1` [O'Donnell, Theorem 6.32][ODonnell2014]. -/
def bchCols (bits : F ≃+ BitString ℓ) (k : ℕ) (α : F) :
    Unit ⊕ (Fin (k - 1) × Fin ℓ) → Bool
  | Sum.inl () => true
  | Sum.inr (i, r) => bits (α ^ (i.val + 1)) r

/-- The Frobenius-halved binary BCH parity-check columns keeping only the all-ones row `α ^ 0`
and the odd powers `α ^ (2 * i + 1)` for `i < k / 2` [O'Donnell, Exercise 6.27][ODonnell2014]. -/
def bchOddCols (bits : F ≃+ BitString ℓ) (k : ℕ) (α : F) :
    Unit ⊕ (Fin (k / 2) × Fin ℓ) → Bool
  | Sum.inl () => true
  | Sum.inr (i, r) => bits (α ^ (2 * i.val + 1)) r

private theorem sum_true_eq_decide_odd {α : Type*} (T : Finset α) :
    (∑ _a ∈ T, true : Bool) = decide (Odd #T) := by
  induction T using Finset.cons_induction with
  | empty => rfl
  | cons a s has ih =>
    rw [sum_cons, ih, card_cons]
    by_cases h : Odd #s
    · simp [h, Nat.odd_add_one, show (true + true : Bool) = false from rfl]
    · simp [h, Nat.odd_add_one, show (true + false : Bool) = true from rfl]

private theorem card_cast_eq_zero_of_sum_true_eq_false {α : Type*} {T : Finset α}
    (h : (∑ _a ∈ T, true : Bool) = false) : (#T : F) = 0 := by
  rw [sum_true_eq_decide_odd] at h
  have hnot : ¬ Odd #T := by simpa using h
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.1 hnot
  rw [hm, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : F) = 0 from CharP.cast_eq_zero F 2, zero_mul]

/-- Any nonempty sum of at most `k` columns of `bchCols bits k` is nonzero. -/
theorem sum_bchCols_ne_zero (bits : F ≃+ BitString ℓ) {k : ℕ}
    {T : Finset F} (hT : T.Nonempty) (hTk : #T ≤ k) :
    ∑ α ∈ T, bchCols bits k α ≠ 0 := by
  intro hsum
  obtain ⟨r, hrk, hrne⟩ :=
    exists_sum_pow_ne_zero_of_injective (f := id) Function.injective_id hT hTk
  by_cases hr0 : r = 0
  · subst hr0
    have h0 := congrFun hsum (Sum.inl ())
    simp only [Finset.sum_apply, bchCols, Pi.zero_apply, Bool.zero_eq_false] at h0
    exact hrne (by simpa [pow_zero] using card_cast_eq_zero_of_sum_true_eq_false (F := F) h0)
  · have hi : r - 1 < k - 1 := by omega
    have hbits : bits (∑ α ∈ T, α ^ r) = 0 := by
      ext j
      have hbit := congrFun hsum (Sum.inr (⟨r - 1, hi⟩, j))
      simp only [Finset.sum_apply, bchCols, Pi.zero_apply,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)] at hbit
      rw [map_sum, Finset.sum_apply]
      exact hbit
    exact hrne ((map_eq_zero_iff bits bits.injective).1 hbits)

/-- Any nonempty sum of at most `k` columns of `bchOddCols bits k` is nonzero
[O'Donnell, Exercise 6.27][ODonnell2014]. -/
theorem sum_bchOddCols_ne_zero (bits : F ≃+ BitString ℓ) {k : ℕ}
    {T : Finset F} (hT : T.Nonempty) (hTk : #T ≤ k) :
    ∑ α ∈ T, bchOddCols bits k α ≠ 0 := by
  intro hsum
  rcases card_ne_zero_or_exists_sum_odd_pow_ne_zero (f := id) Function.injective_id hT hTk with
    h0 | ⟨i, hi, hne⟩
  · have htop := congrFun hsum (Sum.inl ())
    simp only [Finset.sum_apply, bchOddCols, Pi.zero_apply, Bool.zero_eq_false] at htop
    exact h0 (card_cast_eq_zero_of_sum_true_eq_false (F := F) htop)
  · have hbits : bits (∑ α ∈ T, α ^ (2 * i + 1)) = 0 := by
      ext j
      have hbit := congrFun hsum (Sum.inr (⟨i, hi⟩, j))
      simp only [Finset.sum_apply, bchOddCols, Pi.zero_apply] at hbit
      rw [map_sum, Finset.sum_apply]
      exact hbit
    exact hne ((map_eq_zero_iff bits bits.injective).1 hbits)

private theorem exists_matrix_reindexed {α β : Type*} {n m k : ℕ} (c : α → β → Bool)
    (hc : ∀ T : Finset α, T.Nonempty → #T ≤ k → ∑ a ∈ T, c a ≠ 0)
    (eα : Fin n ≃ α) (eβ : Fin m ≃ β) :
    ∃ c' : Fin n → BitString m,
      ∀ T : Finset (Fin n), T.Nonempty → #T ≤ k → ∑ j ∈ T, c' j ≠ 0 := by
  refine ⟨fun j r => c (eα j) (eβ r), fun T hT hTk hsum => ?_⟩
  apply hc (T.map eα.toEmbedding) hT.map (by simpa using hTk)
  ext b
  have h := congrFun hsum (eβ.symm b)
  simp only [Finset.sum_apply, Pi.zero_apply, Equiv.apply_symm_apply] at h ⊢
  simpa [Finset.sum_map] using h

/-- **BCH parity-check matrix** [O'Donnell, Theorem 6.32][ODonnell2014]: for every `ℓ ≠ 0` and `k`,
there is a `((k - 1) * ℓ + 1) × 2 ^ ℓ` binary matrix such that any nonempty sum of at most `k`
columns is nonzero. -/
theorem exists_bchMatrix_kwise_indep (k : ℕ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    ∃ c : Fin (2 ^ ℓ) → BitString ((k - 1) * ℓ + 1),
      ∀ T : Finset (Fin (2 ^ ℓ)), T.Nonempty → #T ≤ k → ∑ j ∈ T, c j ≠ 0 := by
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow hℓ
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  have eα : Fin (2 ^ ℓ) ≃ F := (Fintype.equivFinOfCardEq hF).symm
  have eβ : Fin ((k - 1) * ℓ + 1) ≃ Unit ⊕ (Fin (k - 1) × Fin ℓ) :=
    (Fintype.equivFinOfCardEq (by simp [add_comm])).symm
  exact exists_matrix_reindexed (bchCols bits k) (fun T => sum_bchCols_ne_zero bits) eα eβ

/-- **Frobenius-halved BCH parity-check matrix** [O'Donnell, Exercise 6.27][ODonnell2014]: deleting
even nonzero powers reduces the number of rows in Theorem 6.32 from `(k - 1) * ℓ + 1` to
`(k / 2) * ℓ + 1` while keeping any nonempty sum of at most `k` columns nonzero. -/
theorem exists_bchOddMatrix_kwise_indep (k : ℕ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    ∃ c : Fin (2 ^ ℓ) → BitString ((k / 2) * ℓ + 1),
      ∀ T : Finset (Fin (2 ^ ℓ)), T.Nonempty → #T ≤ k → ∑ j ∈ T, c j ≠ 0 := by
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow hℓ
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  have eα : Fin (2 ^ ℓ) ≃ F := (Fintype.equivFinOfCardEq hF).symm
  have eβ : Fin ((k / 2) * ℓ + 1) ≃ Unit ⊕ (Fin (k / 2) × Fin ℓ) :=
    (Fintype.equivFinOfCardEq (by simp [add_comm])).symm
  exact exists_matrix_reindexed (bchOddCols bits k) (fun T => sum_bchOddCols_ne_zero bits) eα eβ

/-- **`k`-wise independent linear subspace of size `≤ 2 * (2 * n) ^ ⌊k / 2⌋`**
[O'Donnell, Exercise 6.27][ODonnell2014]: for every `n ≥ 1` and `k`, there is a `k`-wise
independent linear subspace `rowSpace c` of `BitString n` with cardinality at most
`2 * (2 * n) ^ (k / 2)`. -/
theorem exists_kwise_indep_rowSpace_card_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ (m : ℕ) (c : Fin n → BitString m),
      IsKWiseSmallBias k 0 (PMF.uniformOfFinset (rowSpace c) (rowSpace_nonempty c)) ∧
      #(rowSpace c) ≤ 2 * (2 * n) ^ (k / 2) := by
  set ℓ := max 1 (Nat.clog 2 n)
  have hℓ : ℓ ≠ 0 := by positivity
  have hn_le : n ≤ 2 ^ ℓ :=
    (Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have hpow_le : 2 ^ ℓ ≤ 2 * n := by
    by_cases h1 : n = 1
    · subst h1
      simp [ℓ]
    · have h1lt : 1 < n := by omega
      have hclog : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two h1lt
      have hℓeq : ℓ = Nat.clog 2 n := max_eq_right hclog
      rw [hℓeq]
      have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
        simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (b := 2) h1lt
      calc 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hclog]
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hlt.le
  obtain ⟨c₀, hc₀⟩ := exists_bchOddMatrix_kwise_indep k hℓ
  let emb : Fin n ↪ Fin (2 ^ ℓ) := ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hn_le⟩,
    fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  refine ⟨(k / 2) * ℓ + 1, fun j => c₀ (emb j), ?_, ?_⟩
  · rw [isKWiseSmallBias_uniformOfFinset_rowSpace_iff]
    intro T hT hTk hsum
    apply hc₀ (T.map emb) hT.map (by simpa using hTk)
    simpa [Finset.sum_map] using hsum
  · refine (card_rowSpace_le _).trans ?_
    rw [Fintype.card_fin, pow_succ', pow_mul']
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hpow_le (k / 2))

end BCHConstruction

section PairwiseSimplified

/-- **Pairwise independent matrix with `m = ℓ` rows** [O'Donnell, Exercise 6.26][ODonnell2014]:
for every `n < 2 ^ ℓ`, taking `n` distinct nonzero columns in `BitString ℓ` yields an `ℓ × n`
binary matrix such that any nonempty sum of at most `2` columns is nonzero. -/
theorem exists_pairwise_indep_matrix_of_lt_two_pow {n ℓ : ℕ} (hn : n < 2 ^ ℓ) :
    ∃ c : Fin n → BitString ℓ,
      ∀ T : Finset (Fin n), T.Nonempty → #T ≤ 2 → ∑ j ∈ T, c j ≠ 0 := by
  have hcard : Fintype.card {v : BitString ℓ // v ≠ 0} = 2 ^ ℓ - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp
  have hle : n ≤ Fintype.card {v : BitString ℓ // v ≠ 0} := by omega
  let e : Fin (2 ^ ℓ - 1) ≃ {v : BitString ℓ // v ≠ 0} := (Fintype.equivFinOfCardEq hcard).symm
  let c : Fin n → BitString ℓ := fun j => (e ⟨j.val, by omega⟩).val
  have hc_ne : ∀ j, c j ≠ 0 := fun j => (e ⟨j.val, by omega⟩).property
  have hc_inj : Function.Injective c := fun i j hij => by
    have hsub := e.injective (Subtype.ext hij)
    exact Fin.ext (by simpa using congrArg Fin.val hsub)
  refine ⟨c, fun T hT hT2 hsum => ?_⟩
  rcases Nat.lt_or_eq_of_le hT2 with hlt | heq
  · have h1 : #T = 1 := by have := hT.card_pos; omega
    obtain ⟨a, rfl⟩ := card_eq_one.1 h1
    rw [sum_singleton] at hsum
    exact hc_ne a hsum
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 heq
    rw [sum_pair hab] at hsum
    have heqab : c a = c b := by
      have := congrArg (· + c b) hsum
      simpa [add_assoc] using this
    exact hab (hc_inj heqab)

/-- **Pairwise independent linear subspace of size `≤ 2 * n`**
[O'Donnell, Exercise 6.26][ODonnell2014]: for every `n ≥ 1`, there is a pairwise independent linear
subspace `rowSpace c` of `BitString n` with `m = ⌈log₂(n + 1)⌉` rows and cardinality at most
`2 * n` (saving one row over Theorem 6.32 / Corollary 6.33 for `k = 2`). -/
theorem exists_pairwise_indep_rowSpace_card_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ (m : ℕ) (c : Fin n → BitString m),
      IsKWiseSmallBias 2 0 (PMF.uniformOfFinset (rowSpace c) (rowSpace_nonempty c)) ∧
      #(rowSpace c) ≤ 2 * n := by
  set ℓ := Nat.clog 2 (n + 1)
  have hn_lt : n < 2 ^ ℓ := Nat.lt_of_succ_le (Nat.le_pow_clog one_lt_two (n + 1))
  have h1lt : 1 < n + 1 := by omega
  have hℓpos : 1 ≤ ℓ := Nat.clog_pos one_lt_two h1lt
  have hpow_le : 2 ^ ℓ ≤ 2 * n := by
    have hlt : 2 ^ (ℓ - 1) < n + 1 := by
      simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (b := 2) h1lt
    calc 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by rw [← pow_succ', Nat.sub_add_cancel hℓpos]
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.1 hlt)
  obtain ⟨c, hc⟩ := exists_pairwise_indep_matrix_of_lt_two_pow hn_lt
  refine ⟨ℓ, c, (isKWiseSmallBias_uniformOfFinset_rowSpace_iff c).2 hc, ?_⟩
  exact (card_rowSpace_le c).trans (by simpa using hpow_le)

end PairwiseSimplified

end Cslib.BitString
