/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Pfaffian of an alternating matrix and Cayley's identity

Defines the combinatorial Pfaffian `Matrix.pfaffian` of a `(2 * m) × (2 * m)` matrix over any
commutative ring `R` as the signed sum over canonical ordered perfect matchings
`Matrix.orderedMatchings m`, and proves:

1. **Cayley's identity (`Matrix.pfaffian_sq`)**: for every alternating matrix `A` (`Aᵀ = -A` and
   `∀ i, A i i = 0`) over every commutative ring `R` (including characteristic `2`),
   `A.pfaffian ^ 2 = A.det` [Cayley1849].
2. **Standard symplectic block matrix (`Matrix.stdSkew`)**: `Matrix.pfaffian_stdSkew` proves
   `(Matrix.stdSkew m).pfaffian = 1`.
3. **Univariate polynomial square-root recurrence from `det(J_{2m} + t • B)`**: setting
   `Q(t) = (stdSkew m + t • B).pfaffian` and `P(t) = (stdSkew m + t • B).det` yields `Q(t) ^ 2 =
   P(t)`, `Q(0) = 1`, `Q.coeff m = B.pfaffian`, and the quadratic recurrence
   `2 * Q.coeff j + ∑ i ∈ Ico 1 j, Q.coeff i * Q.coeff (j - i) = P.coeff j`.

## Main definitions

* `Matrix.evenIdx`, `Matrix.oddIdx`: even and odd slot embeddings `Fin m → Fin (2 * m)`.
* `Matrix.orderedMatchings`: canonical ordered perfect matchings of `Fin (2 * m)`.
* `Matrix.pfaffian`: the combinatorial Pfaffian over any `[CommRing R]`.
* `Matrix.stdSkew`: block-diagonal `[[0, 1], [-1, 0]]` alternating matrix of order `2 * m`.
* `Matrix.skewPerturb`: univariate matrix `stdSkew m + X • B` over `Polynomial R`.

## Main results

* `Matrix.pfaffian_map`: `pfaffian` commutes with ring homomorphisms.
* `Matrix.pfaffian_stdSkew`: `(Matrix.stdSkew m).pfaffian = 1`.
* `Matrix.pfaffian_sq`: `A.pfaffian ^ 2 = A.det` for alternating matrices over every `CommRing`.
* `Matrix.skewPerturb_pfaffian_sq`, `Matrix.skewPerturb_pfaffian_coeff_zero`,
  `Matrix.skewPerturb_pfaffian_coeff_top`, `Matrix.skewPerturb_pfaffian_recurrence`: univariate
  square-root characterization of `B.pfaffian` from `det(stdSkew m + X • B)`.

## References

* [A. Cayley, *Sur les déterminants gauches*][Cayley1849]
-/

public section

namespace Matrix

open Equiv Equiv.Perm Finset Polynomial

/-! ### Section 1: Pair-index helpers and canonical ordered perfect matchings -/

/-- Even slot `2 * i` in `Fin (2 * m)`. -/
@[expose] def evenIdx {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨2 * i.val, by omega⟩

/-- Odd slot `2 * i + 1` in `Fin (2 * m)`. -/
@[expose] def oddIdx {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨2 * i.val + 1, by omega⟩

private theorem evenIdx_inj {m : ℕ} : Function.Injective (@evenIdx m) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp only [evenIdx] at hv
  exact Fin.ext (by omega)

private theorem oddIdx_inj {m : ℕ} : Function.Injective (@oddIdx m) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp only [oddIdx] at hv
  exact Fin.ext (by omega)

private theorem evenIdx_ne_oddIdx {m : ℕ} (i j : Fin m) : evenIdx i ≠ oddIdx j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [evenIdx, oddIdx] at hv
  omega

private theorem div_two_evenIdx {m : ℕ} (i : Fin m) :
    (⟨(evenIdx i).val / 2, by omega⟩ : Fin m) = i :=
  Fin.ext (by simp [evenIdx])

private theorem div_two_oddIdx {m : ℕ} (i : Fin m) :
    (⟨(oddIdx i).val / 2, by omega⟩ : Fin m) = i :=
  Fin.ext (by simp only [oddIdx]; omega)

private theorem fin_two_mul_cases {m : ℕ} (k : Fin (2 * m)) :
    k = evenIdx ⟨k.val / 2, by omega⟩ ∨ k = oddIdx ⟨k.val / 2, by omega⟩ := by
  rcases Nat.mod_two_eq_zero_or_one k.val with h0 | h1
  · exact Or.inl (Fin.ext (by simp only [evenIdx]; omega))
  · exact Or.inr (Fin.ext (by simp only [oddIdx]; omega))

/-- Canonical fixed-point-free involution on `Fin (2 * m)` swapping `2 * i` and `2 * i + 1`. -/
private def pairSwap (m : ℕ) : Perm (Fin (2 * m)) where
  toFun k := if hk : k.val % 2 = 0 then ⟨k.val + 1, by omega⟩ else ⟨k.val - 1, by omega⟩
  invFun k := if hk : k.val % 2 = 0 then ⟨k.val + 1, by omega⟩ else ⟨k.val - 1, by omega⟩
  left_inv k := by
    ext
    dsimp only
    by_cases hk : k.val % 2 = 0
    · have h1 : ¬ (k.val + 1) % 2 = 0 := by omega
      simp [hk, h1]
    · have h1 : (k.val - 1) % 2 = 0 := by omega
      simp [hk, h1]
      omega
  right_inv k := by
    ext
    dsimp only
    by_cases hk : k.val % 2 = 0
    · have h1 : ¬ (k.val + 1) % 2 = 0 := by omega
      simp [hk, h1]
    · have h1 : (k.val - 1) % 2 = 0 := by omega
      simp [hk, h1]
      omega

private theorem pairSwap_apply {m : ℕ} (k : Fin (2 * m)) :
    pairSwap m k = if hk : k.val % 2 = 0 then ⟨k.val + 1, by omega⟩ else ⟨k.val - 1, by omega⟩ :=
  rfl

private theorem pairSwap_evenIdx {m : ℕ} (i : Fin m) : pairSwap m (evenIdx i) = oddIdx i := by
  ext
  rw [pairSwap_apply]
  simp [evenIdx, oddIdx]

private theorem pairSwap_oddIdx {m : ℕ} (i : Fin m) : pairSwap m (oddIdx i) = evenIdx i := by
  ext
  rw [pairSwap_apply]
  simp [evenIdx, oddIdx]

private theorem pairSwap_sq (m : ℕ) : pairSwap m * pairSwap m = 1 := by
  ext k
  rw [Perm.mul_apply, Perm.one_apply, pairSwap_apply, pairSwap_apply]
  by_cases hk : k.val % 2 = 0
  · have h1 : ¬ (k.val + 1) % 2 = 0 := by omega
    simp [hk, h1]
  · have h1 : (k.val - 1) % 2 = 0 := by omega
    simp [hk, h1]
    omega

private theorem pairSwap_involutive {m : ℕ} (k : Fin (2 * m)) :
    pairSwap m (pairSwap m k) = k := by
  have := congrArg (fun p : Perm (Fin (2 * m)) => p k) (pairSwap_sq m)
  simpa only [Perm.mul_apply, Perm.one_apply] using this

private theorem pairSwap_div_two {m : ℕ} (k : Fin (2 * m)) :
    (pairSwap m k).val / 2 = k.val / 2 := by
  rw [pairSwap_apply]
  split_ifs <;> dsimp only <;> omega

private theorem pairSwap_ne_self {m : ℕ} (k : Fin (2 * m)) : pairSwap m k ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  rw [pairSwap_apply] at hv
  split_ifs at hv <;> (dsimp only at hv; omega)

/-- Canonical ordered perfect matchings of `Fin (2 * m)`: permutations `π` whose pairs
`(π (2i), π (2i+1))` are internally ordered (`π (2i) < π (2i+1)`) and sorted by first endpoint
(`π (2i) < π (2j)` for `i < j`). -/
@[expose] def orderedMatchings (m : ℕ) : Finset (Perm (Fin (2 * m))) :=
  Finset.univ.filter fun π =>
    (∀ i : Fin m, π (evenIdx i) < π (oddIdx i)) ∧
    (∀ i j : Fin m, i < j → π (evenIdx i) < π (evenIdx j))

/-- The combinatorial Pfaffian of a `(2 * m) × (2 * m)` matrix over any commutative ring `R`. -/
@[expose] def pfaffian {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    R :=
  ∑ π ∈ orderedMatchings m, Perm.sign π • ∏ i : Fin m, A (π (evenIdx i)) (π (oddIdx i))

/-- `Matrix.pfaffian` commutes with every ring homomorphism. -/
theorem pfaffian_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (A.map f).pfaffian = f A.pfaffian := by
  unfold pfaffian
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast, map_prod]
  rfl

/-- `Matrix.pfaffian` of the empty `0 × 0` matrix is `1`. -/
@[simp] theorem pfaffian_zero {R : Type*} [CommRing R] (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) :
    A.pfaffian = 1 := by
  have hmem : (1 : Perm (Fin (2 * 0))) ∈ orderedMatchings 0 := by
    simp [orderedMatchings]
  have huniq : orderedMatchings 0 = {1} := by
    ext π
    simp only [Finset.mem_singleton]
    exact ⟨fun _ => Equiv.ext fun k => Fin.elim0 (finCongr rfl k), fun h => h ▸ hmem⟩
  simp [pfaffian, huniq]

/-! ### Section 2: Pair-permutation invariance and canonical matching representatives -/

/-- Lift a permutation `ρ : Perm (Fin m)` of the `m` pair slots to `Perm (Fin (2 * m))`. -/
private def pairPerm {m : ℕ} (ρ : Perm (Fin m)) : Perm (Fin (2 * m)) where
  toFun k := ⟨2 * (ρ ⟨k.val / 2, by omega⟩).val + k.val % 2, by
    have := (ρ ⟨k.val / 2, by omega⟩).isLt; omega⟩
  invFun k := ⟨2 * (ρ⁻¹ ⟨k.val / 2, by omega⟩).val + k.val % 2, by
    have := (ρ⁻¹ ⟨k.val / 2, by omega⟩).isLt; omega⟩
  left_inv k := by
    ext; dsimp only
    have hdiv : (2 * (ρ ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2 =
        (ρ ⟨k.val / 2, by omega⟩).val := by omega
    have hmod : (2 * (ρ ⟨k.val / 2, by omega⟩).val + k.val % 2) % 2 = k.val % 2 := by omega
    have hfin : (⟨(2 * (ρ ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2, by omega⟩ : Fin m) =
        ρ ⟨k.val / 2, by omega⟩ := Fin.ext hdiv
    rw [hfin, Perm.inv_def, Equiv.symm_apply_apply, hmod]
    dsimp only; omega
  right_inv k := by
    ext; dsimp only
    have hdiv : (2 * (ρ⁻¹ ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2 =
        (ρ⁻¹ ⟨k.val / 2, by omega⟩).val := by omega
    have hmod : (2 * (ρ⁻¹ ⟨k.val / 2, by omega⟩).val + k.val % 2) % 2 = k.val % 2 := by omega
    have hfin : (⟨(2 * (ρ⁻¹ ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2, by omega⟩ : Fin m) =
        ρ⁻¹ ⟨k.val / 2, by omega⟩ := Fin.ext hdiv
    rw [hmod, hfin, Perm.inv_def, Equiv.apply_symm_apply]
    dsimp only; omega

private theorem pairPerm_evenIdx {m : ℕ} (ρ : Perm (Fin m)) (i : Fin m) :
    pairPerm ρ (evenIdx i) = evenIdx (ρ i) := by
  ext; simp [pairPerm, evenIdx]

private theorem pairPerm_oddIdx {m : ℕ} (ρ : Perm (Fin m)) (i : Fin m) :
    pairPerm ρ (oddIdx i) = oddIdx (ρ i) := by
  ext
  change 2 * (ρ ⟨(2 * i.val + 1) / 2, by omega⟩).val + (2 * i.val + 1) % 2 = 2 * (ρ i).val + 1
  have h1 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
  have h2 : (2 * i.val + 1) % 2 = 1 := by omega
  rw [h1, h2]

private theorem pairPerm_mul {m : ℕ} (ρ₁ ρ₂ : Perm (Fin m)) :
    pairPerm (ρ₁ * ρ₂) = pairPerm ρ₁ * pairPerm ρ₂ := by
  ext k
  simp only [pairPerm, Equiv.coe_fn_mk, Perm.mul_apply]
  have hdiv : (2 * (ρ₂ ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2 =
      (ρ₂ ⟨k.val / 2, by omega⟩).val := by omega
  have hmod : (2 * (ρ₂ ⟨k.val / 2, by omega⟩).val + k.val % 2) % 2 = k.val % 2 := by omega
  have hfin : (⟨(2 * (ρ₂ ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2, by omega⟩ : Fin m) =
      ρ₂ ⟨k.val / 2, by omega⟩ := Fin.ext hdiv
  rw [hfin, hmod]

private theorem pairPerm_swap {m : ℕ} (a b : Fin m) :
    pairPerm (Equiv.swap a b) =
      Equiv.swap (evenIdx a) (evenIdx b) * Equiv.swap (oddIdx a) (oddIdx b) := by
  ext k
  set i : Fin m := ⟨k.val / 2, by omega⟩
  rcases fin_two_mul_cases k with hk | hk <;> rw [hk]
  · rw [pairPerm_evenIdx, Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx _ a) (evenIdx_ne_oddIdx _ b)]
    have hi_eq : (⟨k.val / 2, by omega⟩ : Fin m) = i := rfl
    rw [hi_eq]
    rcases eq_or_ne i a with rfl | hia
    · simp
    · rcases eq_or_ne i b with rfl | hib
      · simp
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib,
          Equiv.swap_apply_of_ne_of_ne (evenIdx_inj.ne hia) (evenIdx_inj.ne hib)]
  · rw [pairPerm_oddIdx, Perm.mul_apply]
    rcases eq_or_ne i a with rfl | hia
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx _ _).symm (evenIdx_ne_oddIdx _ _).symm]
    · rcases eq_or_ne i b with rfl | hib
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx _ _).symm (evenIdx_ne_oddIdx _ _).symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib,
          Equiv.swap_apply_of_ne_of_ne (oddIdx_inj.ne hia) (oddIdx_inj.ne hib),
          Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx a i).symm (evenIdx_ne_oddIdx b i).symm]

private theorem sign_pairPerm {m : ℕ} (ρ : Perm (Fin m)) : Perm.sign (pairPerm ρ) = 1 := by
  induction ρ using Perm.swap_induction_on with
  | one =>
    have h1 : pairPerm (1 : Perm (Fin m)) = 1 := by
      ext k
      simp [pairPerm]
      omega
    rw [h1, map_one]
  | swap_mul f x y hxy ih =>
    rw [pairPerm_mul, map_mul, ih, mul_one, pairPerm_swap, map_mul,
      Perm.sign_swap (evenIdx_inj.ne hxy), Perm.sign_swap (oddIdx_inj.ne hxy)]
    decide

/-- Flip pairs specified by `s : Finset (Fin m)`. -/
private def pairFlips {m : ℕ} (s : Finset (Fin m)) : Perm (Fin (2 * m)) where
  toFun k := if ⟨k.val / 2, by omega⟩ ∈ s then pairSwap m k else k
  invFun k := if ⟨k.val / 2, by omega⟩ ∈ s then pairSwap m k else k
  left_inv k := by
    dsimp only
    by_cases h : (⟨k.val / 2, by omega⟩ : Fin m) ∈ s
    · have h' : (⟨(pairSwap m k).val / 2, by omega⟩ : Fin m) ∈ s := by
        convert h using 1
        exact Fin.ext (pairSwap_div_two k)
      simp only [h, h', ↓reduceIte, pairSwap_involutive]
    · simp [h]
  right_inv k := by
    dsimp only
    by_cases h : (⟨k.val / 2, by omega⟩ : Fin m) ∈ s
    · have h' : (⟨(pairSwap m k).val / 2, by omega⟩ : Fin m) ∈ s := by
        convert h using 1
        exact Fin.ext (pairSwap_div_two k)
      simp only [h, h', ↓reduceIte, pairSwap_involutive]
    · simp [h]

private theorem pairFlips_apply {m : ℕ} (s : Finset (Fin m)) (k : Fin (2 * m)) :
    pairFlips s k = if ⟨k.val / 2, by omega⟩ ∈ s then pairSwap m k else k :=
  rfl

private theorem pairFlips_insert {m : ℕ} {i : Fin m} {s : Finset (Fin m)} (hi : i ∉ s) :
    pairFlips (insert i s) = Equiv.swap (evenIdx i) (oddIdx i) * pairFlips s := by
  ext k
  have hk_div : (⟨k.val / 2, by omega⟩ : Fin m) = i ↔ k = evenIdx i ∨ k = oddIdx i := by
    constructor
    · intro h
      have hv : k.val / 2 = i.val := congrArg Fin.val h
      rcases fin_two_mul_cases k with hk | hk
      · exact Or.inl (hk.trans (congrArg evenIdx (Fin.ext hv)))
      · exact Or.inr (hk.trans (congrArg oddIdx (Fin.ext hv)))
    · rintro (rfl | rfl)
      · exact div_two_evenIdx i
      · exact div_two_oddIdx i
  rw [Perm.mul_apply, pairFlips_apply, pairFlips_apply]
  simp only [Finset.mem_insert]
  by_cases hki : (⟨k.val / 2, by omega⟩ : Fin m) = i
  · rcases hk_div.1 hki with rfl | rfl
    · simp only [div_two_evenIdx, true_or, ↓reduceIte, hi, pairSwap_evenIdx, Equiv.swap_apply_left]
    · simp only [div_two_oddIdx, true_or, ↓reduceIte, hi, pairSwap_oddIdx, Equiv.swap_apply_right]
  · have hne_e : k ≠ evenIdx i := fun h => hki (hk_div.2 (Or.inl h))
    have hne_o : k ≠ oddIdx i := fun h => hki (hk_div.2 (Or.inr h))
    simp only [hki, false_or]
    by_cases hs : (⟨k.val / 2, by omega⟩ : Fin m) ∈ s
    · simp only [hs, ↓reduceIte]
      have hne_e' : pairSwap m k ≠ evenIdx i := fun h =>
        hki (Fin.ext ((pairSwap_div_two k).symm.trans (by rw [h]; simp [evenIdx])))
      have hne_o' : pairSwap m k ≠ oddIdx i := fun h =>
        hki (Fin.ext ((pairSwap_div_two k).symm.trans (by rw [h]; simp only [oddIdx]; omega)))
      rw [Equiv.swap_apply_of_ne_of_ne hne_e' hne_o']
    · simp only [hs, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne_e hne_o]

private theorem sign_pairFlips {m : ℕ} (s : Finset (Fin m)) :
    Perm.sign (pairFlips s) = (-1 : ℤˣ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 : pairFlips (∅ : Finset (Fin m)) = 1 := by
      ext k
      rw [pairFlips_apply]
      simp
    rw [h1, map_one, Finset.card_empty, pow_zero]
  | insert i s hi ih =>
    rw [pairFlips_insert hi, map_mul, ih, Finset.card_insert_of_notMem hi, pow_succ',
      Perm.sign_swap (evenIdx_ne_oddIdx i i)]

/-- Every permutation commuting with `pairSwap m` factors as `pairPerm ρ * pairFlips s`. -/
private theorem exists_pairPerm_mul_pairFlips_of_comm_pairSwap {m : ℕ}
    {τ : Perm (Fin (2 * m))} (hτ_comm : τ * pairSwap m = pairSwap m * τ) :
    ∃ (ρ : Perm (Fin m)) (s : Finset (Fin m)), τ = pairPerm ρ * pairFlips s := by
  let f : Fin m → Fin m := fun i => ⟨(τ (evenIdx i)).val / 2, by omega⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hdiv : (τ (evenIdx i)).val / 2 = (τ (evenIdx j)).val / 2 := congrArg Fin.val hij
    have hsame : τ (evenIdx i) = τ (evenIdx j) ∨ τ (evenIdx i) = pairSwap m (τ (evenIdx j)) := by
      rcases Nat.mod_two_eq_zero_or_one (τ (evenIdx i)).val with hi0 | hi1 <;>
        rcases Nat.mod_two_eq_zero_or_one (τ (evenIdx j)).val with hj0 | hj1
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by rw [pairSwap_apply]; simp [hj1]; omega))
      · exact Or.inr (Fin.ext (by rw [pairSwap_apply]; simp [hj0]; omega))
      · exact Or.inl (Fin.ext (by omega))
    rcases hsame with h1 | h2
    · exact evenIdx_inj (τ.injective h1)
    · have h3 : τ (evenIdx i) = τ (oddIdx j) := by
        rw [h2]
        have := congrArg (fun p : Perm (Fin (2 * m)) => p (evenIdx j)) hτ_comm
        simpa only [Perm.mul_apply, pairSwap_evenIdx] using this.symm
      exact absurd (τ.injective h3) (evenIdx_ne_oddIdx i j)
  let ρ : Perm (Fin m) := Equiv.ofBijective f ((Finite.injective_iff_bijective).1 hf_inj)
  let s : Finset (Fin m) := Finset.univ.filter fun i => (τ (evenIdx i)).val % 2 = 1
  refine ⟨ρ, s, ?_⟩
  ext k
  set i : Fin m := ⟨k.val / 2, by omega⟩
  rcases fin_two_mul_cases k with hk | hk <;> rw [hk]
  · conv_rhs => rw [Perm.mul_apply, pairFlips_apply, div_two_evenIdx]
    by_cases hi : i ∈ s
    · have hmod : (τ (evenIdx i)).val % 2 = 1 := (Finset.mem_filter.1 hi).2
      rw [ite_eq_left hi, pairSwap_evenIdx, pairPerm_oddIdx]
      change (τ (evenIdx i)).val = 2 * ((τ (evenIdx i)).val / 2) + 1
      omega
    · have hmod : (τ (evenIdx i)).val % 2 = 0 := by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        omega
      rw [ite_eq_right hi, pairPerm_evenIdx]
      change (τ (evenIdx i)).val = 2 * ((τ (evenIdx i)).val / 2)
      omega
  · have h1 : τ (oddIdx i) = pairSwap m (τ (evenIdx i)) := by
      have := congrArg (fun p : Perm (Fin (2 * m)) => p (evenIdx i)) hτ_comm
      simpa only [Perm.mul_apply, pairSwap_evenIdx] using this
    conv_rhs => rw [Perm.mul_apply, pairFlips_apply, div_two_oddIdx]
    by_cases hi : i ∈ s
    · have hmod : (τ (evenIdx i)).val % 2 = 1 := (Finset.mem_filter.1 hi).2
      rw [ite_eq_left hi, pairSwap_oddIdx, pairPerm_evenIdx]
      change (τ (oddIdx i)).val = 2 * ((τ (evenIdx i)).val / 2)
      rw [h1, pairSwap_apply]
      have hne0 : (τ (evenIdx i)).val % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte]
      omega
    · have hmod : (τ (evenIdx i)).val % 2 = 0 := by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        omega
      rw [ite_eq_right hi, pairPerm_oddIdx]
      change (τ (oddIdx i)).val = 2 * ((τ (evenIdx i)).val / 2) + 1
      rw [h1, pairSwap_apply]
      simp only [hmod, ↓reduceDIte]
      omega

private theorem matchingTerm_eq_of_comm_pairSwap {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : Aᵀ = -A)
    {σ₁ σ₂ : Perm (Fin (2 * m))}
    (hcomm : σ₁ * pairSwap m * σ₁⁻¹ = σ₂ * pairSwap m * σ₂⁻¹) :
    Perm.sign σ₁ • ∏ i : Fin m, A (σ₁ (evenIdx i)) (σ₁ (oddIdx i)) =
      Perm.sign σ₂ • ∏ i : Fin m, A (σ₂ (evenIdx i)) (σ₂ (oddIdx i)) := by
  set τ : Perm (Fin (2 * m)) := σ₁⁻¹ * σ₂
  have hτ_eq : σ₂ = σ₁ * τ := by simp [τ]
  have hτ_comm : τ * pairSwap m = pairSwap m * τ := by
    have h1 : σ₁⁻¹ * (σ₁ * pairSwap m * σ₁⁻¹) * σ₂ = σ₁⁻¹ * (σ₂ * pairSwap m * σ₂⁻¹) * σ₂ := by
      rw [hcomm]
    have h2 : pairSwap m * (σ₁⁻¹ * σ₂) = (σ₁⁻¹ * σ₂) * pairSwap m := by
      simpa [mul_assoc] using h1
    exact h2.symm
  obtain ⟨ρ, s, hτ_decomp⟩ := exists_pairPerm_mul_pairFlips_of_comm_pairSwap hτ_comm
  have hsign : Perm.sign τ = (-1 : ℤˣ) ^ s.card := by
    rw [hτ_decomp, map_mul, sign_pairPerm, one_mul, sign_pairFlips]
  have hprod : ∏ i : Fin m, A (σ₂ (evenIdx i)) (σ₂ (oddIdx i)) =
      ((-1 : ℤˣ) ^ s.card) • ∏ i : Fin m, A (σ₁ (evenIdx i)) (σ₁ (oddIdx i)) := by
    have hterm (i : Fin m) :
        A (σ₂ (evenIdx i)) (σ₂ (oddIdx i)) =
          (if i ∈ s then (-1 : R) else 1) * A (σ₁ (evenIdx (ρ i))) (σ₁ (oddIdx (ρ i))) := by
      rw [hτ_eq, hτ_decomp, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
        pairFlips_apply, pairFlips_apply, div_two_evenIdx, div_two_oddIdx]
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte, pairSwap_evenIdx, pairSwap_oddIdx, pairPerm_oddIdx,
          pairPerm_evenIdx, neg_one_mul]
        have hskew := congrFun (congrFun hA (σ₁ (evenIdx (ρ i)))) (σ₁ (oddIdx (ρ i)))
        simpa only [transpose_apply, Matrix.neg_apply] using hskew
      · simp only [hi, ↓reduceIte, pairPerm_evenIdx, pairPerm_oddIdx, one_mul]
    simp_rw [hterm, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp ρ (fun j => A (σ₁ (evenIdx j)) (σ₁ (oddIdx j))),
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Units.smul_def, zsmul_eq_mul]
    simp
  rw [hprod, hτ_eq, map_mul, hsign, smul_smul]
  have hsq : Perm.sign σ₁ * (-1 : ℤˣ) ^ s.card * (-1 : ℤˣ) ^ s.card = Perm.sign σ₁ := by
    rw [mul_assoc, ← mul_pow]
    simp
  rw [hsq]

/-- Canonical sorting permutation of the `m` pairs of `σ₁` in increasing order of first entry. -/
private noncomputable def canonSortPerm {m : ℕ} (σ₁ : Perm (Fin (2 * m))) : Perm (Fin m) :=
  let lows : Finset (Fin (2 * m)) := Finset.univ.image fun i : Fin m => σ₁ (evenIdx i)
  have hcard : lows.card = m := by
    rw [Finset.card_image_of_injective]
    · exact Fintype.card_fin m
    · intro i j hij
      have := σ₁.injective hij
      exact Fin.ext (by have := congrArg Fin.val this; simp [evenIdx] at this; omega)
  let e : Fin m ≃o lows := lows.orderIsoOfFin hcard
  let f : Fin m → Fin m := fun j => (Finset.mem_image.1 (e j).property).choose
  have hf_spec (j : Fin m) : σ₁ (evenIdx (f j)) = (e j).val :=
    (Finset.mem_image.1 (e j).property).choose_spec.2
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 : (e a).val = (e b).val := by rw [← hf_spec a, ← hf_spec b, hab]
    exact e.injective (Subtype.ext h1)
  Equiv.ofBijective f ((Finite.injective_iff_bijective).1 hf_inj)

private theorem canonSortPerm_strictMono {m : ℕ} (σ₁ : Perm (Fin (2 * m))) :
    StrictMono (fun i : Fin m => σ₁ (evenIdx (canonSortPerm σ₁ i))) := by
  intro i j hij
  unfold canonSortPerm
  dsimp only
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply]
  set lows : Finset (Fin (2 * m)) := Finset.univ.image fun i : Fin m => σ₁ (evenIdx i)
  have hcard : lows.card = m := by
    rw [Finset.card_image_of_injective]
    · exact Fintype.card_fin m
    · intro a b hab
      have := σ₁.injective hab
      exact Fin.ext (by have := congrArg Fin.val this; simp [evenIdx] at this; omega)
  let e : Fin m ≃o lows := lows.orderIsoOfFin hcard
  have hspec (r : Fin m) : σ₁ (evenIdx (Finset.mem_image.1 (e r).property).choose) = (e r).val :=
    (Finset.mem_image.1 (e r).property).choose_spec.2
  rw [hspec i, hspec j]
  exact e.strictMono hij

/-- Canonical ordered representative in `orderedMatchings m` inducing the same pairing involution
as `σ : Perm (Fin (2 * m))`. -/
private noncomputable def canonMatching {m : ℕ} (σ : Perm (Fin (2 * m))) : Perm (Fin (2 * m)) :=
  let s : Finset (Fin m) := Finset.univ.filter fun i => σ (oddIdx i) < σ (evenIdx i)
  let σ₁ : Perm (Fin (2 * m)) := σ * pairFlips s
  σ₁ * pairPerm (canonSortPerm σ₁)

private theorem canonMatching_comm_pairSwap {m : ℕ} (σ : Perm (Fin (2 * m))) :
    canonMatching σ * pairSwap m * (canonMatching σ)⁻¹ = σ * pairSwap m * σ⁻¹ := by
  have hflips (s : Finset (Fin m)) : pairFlips s * pairSwap m * (pairFlips s)⁻¹ = pairSwap m := by
    have hinv : (pairFlips s)⁻¹ = pairFlips s := by
      rw [inv_eq_iff_mul_eq_one]
      ext k
      rw [Perm.mul_apply, Perm.one_apply, pairFlips_apply, pairFlips_apply]
      by_cases h : (⟨k.val / 2, by omega⟩ : Fin m) ∈ s
      · have h' : (⟨(pairSwap m k).val / 2, by omega⟩ : Fin m) ∈ s := by
          convert h using 1
          exact Fin.ext (pairSwap_div_two k)
        simp only [h, h', ↓reduceIte, pairSwap_involutive]
      · simp [h]
    rw [hinv]
    ext k
    rw [Perm.mul_apply, Perm.mul_apply, pairFlips_apply, pairFlips_apply]
    by_cases h : (⟨k.val / 2, by omega⟩ : Fin m) ∈ s
    · simp only [h, ↓reduceIte, pairSwap_involutive]
    · have h' : (⟨(pairSwap m k).val / 2, by omega⟩ : Fin m) ∉ s := by
        intro hc
        exact h (by convert hc using 1; exact Fin.ext (pairSwap_div_two k).symm)
      simp [h, h']
  have hperm (ρ : Perm (Fin m)) : pairPerm ρ * pairSwap m * (pairPerm ρ)⁻¹ = pairSwap m := by
    have hinv : (pairPerm ρ)⁻¹ = pairPerm ρ⁻¹ := by
      rw [inv_eq_iff_mul_eq_one, ← pairPerm_mul, mul_inv_cancel]
      ext x
      simp [pairPerm]
      omega
    rw [hinv]
    ext k
    rcases fin_two_mul_cases k with hk | hk <;> rw [hk]
    · simp [pairPerm_evenIdx, pairPerm_oddIdx, pairSwap_evenIdx]
    · simp [pairPerm_evenIdx, pairPerm_oddIdx, pairSwap_oddIdx]
  unfold canonMatching
  dsimp only
  set s := Finset.univ.filter fun i : Fin m => σ (oddIdx i) < σ (evenIdx i)
  set σ₁ := σ * pairFlips s
  set ρ : Perm (Fin m) := canonSortPerm σ₁
  calc σ₁ * pairPerm ρ * pairSwap m * (σ₁ * pairPerm ρ)⁻¹
      = σ₁ * (pairPerm ρ * pairSwap m * (pairPerm ρ)⁻¹) * σ₁⁻¹ := by group
    _ = σ₁ * pairSwap m * σ₁⁻¹ := by rw [hperm ρ]
    _ = σ * (pairFlips s * pairSwap m * (pairFlips s)⁻¹) * σ⁻¹ := by
        simp only [σ₁]
        group
    _ = σ * pairSwap m * σ⁻¹ := by rw [hflips s]

private theorem canonMatching_mem {m : ℕ} (σ : Perm (Fin (2 * m))) :
    canonMatching σ ∈ orderedMatchings m := by
  unfold canonMatching orderedMatchings
  dsimp only
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  set s := Finset.univ.filter fun i : Fin m => σ (oddIdx i) < σ (evenIdx i)
  set σ₁ := σ * pairFlips s
  have hσ₁_lt (i : Fin m) : σ₁ (evenIdx i) < σ₁ (oddIdx i) := by
    have hde : (⟨(evenIdx i).val / 2, by omega⟩ : Fin m) = i := Fin.ext (by simp [evenIdx])
    have hdo : (⟨(oddIdx i).val / 2, by omega⟩ : Fin m) = i := Fin.ext (by simp [oddIdx]; omega)
    simp only [σ₁, Perm.mul_apply, pairFlips_apply, hde, hdo]
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceIte, pairSwap_evenIdx, pairSwap_oddIdx]
      exact (Finset.mem_filter.1 hi).2
    · simp only [hi, ↓reduceIte]
      have hne : σ (evenIdx i) ≠ σ (oddIdx i) := fun h => by
        have := congrArg Fin.val (σ.injective h); simp [evenIdx, oddIdx] at this
      have hnot : ¬ (σ (oddIdx i) < σ (evenIdx i)) := by
        simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using hi
      exact lt_of_le_of_ne (not_lt.1 hnot) hne
  constructor
  · intro i
    change σ₁ (pairPerm (canonSortPerm σ₁) (evenIdx i)) <
      σ₁ (pairPerm (canonSortPerm σ₁) (oddIdx i))
    rw [pairPerm_evenIdx, pairPerm_oddIdx]
    exact hσ₁_lt (canonSortPerm σ₁ i)
  · intro i j hij
    change σ₁ (pairPerm (canonSortPerm σ₁) (evenIdx i)) <
      σ₁ (pairPerm (canonSortPerm σ₁) (evenIdx j))
    rw [pairPerm_evenIdx, pairPerm_evenIdx]
    exact canonSortPerm_strictMono σ₁ hij

private theorem eq_of_strictMono_image_eq {m n : ℕ} {f g : Fin m → Fin n}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  suffices h : ∀ k (hk : k < m), f ⟨k, hk⟩ = g ⟨k, hk⟩ from funext fun i => h i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : f ⟨k, hk⟩ ∈ Finset.univ.image g := by
        rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
      rcases lt_or_ge j.val k with hjk | hkj
      · have hfj : f j = g j := ih j.val hjk j.isLt
        have hlt2 : f j < f ⟨k, hk⟩ := hf hjk
        rw [hfj, hj] at hlt2
        exact lt_irrefl _ hlt2
      · have hle : g ⟨k, hk⟩ ≤ g j := hg.monotone hkj
        rw [hj] at hle
        exact lt_irrefl _ (lt_of_lt_of_le hlt hle)
    · have hmem : g ⟨k, hk⟩ ∈ Finset.univ.image f := by
        rw [himg]; exact Finset.mem_image_of_mem g (Finset.mem_univ _)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
      rcases lt_or_ge j.val k with hjk | hkj
      · have hfj : f j = g j := ih j.val hjk j.isLt
        have hlt2 : g j < g ⟨k, hk⟩ := hg hjk
        rw [← hfj, hj] at hlt2
        exact lt_irrefl _ hlt2
      · have hle : f ⟨k, hk⟩ ≤ f j := hf.monotone hkj
        rw [hj] at hle
        exact lt_irrefl _ (lt_of_lt_of_le hgt hle)

private theorem mem_image_evenIdx_iff_lt_pairSwap {m : ℕ} {π : Perm (Fin (2 * m))}
    (hπ : π ∈ orderedMatchings m) (x : Fin (2 * m)) :
    x ∈ Finset.univ.image (fun i : Fin m => π (evenIdx i)) ↔ x < (π * pairSwap m * π⁻¹) x := by
  have hlt := (Finset.mem_filter.1 hπ).2.1
  constructor
  · intro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, pairSwap_evenIdx]
    exact hlt i
  · intro hx
    set k := π⁻¹ x
    have hxk : π k = x := π.apply_symm_apply x
    rcases fin_two_mul_cases k with hk | hk
    · refine Finset.mem_image.2 ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [← hk, hxk]
    · exfalso
      set i : Fin m := ⟨k.val / 2, by omega⟩
      have hx_eq : x = π (oddIdx i) := hxk.symm.trans (congrArg π hk)
      rw [hx_eq] at hx
      have hodd : (π * pairSwap m * π⁻¹) (π (oddIdx i)) = π (evenIdx i) := by
        simp [pairSwap_oddIdx]
      rw [hodd] at hx
      exact lt_asymm hx (hlt i)

private theorem eq_of_mem_orderedMatchings_of_comm {m : ℕ} {π₁ π₂ : Perm (Fin (2 * m))}
    (h1 : π₁ ∈ orderedMatchings m) (h2 : π₂ ∈ orderedMatchings m)
    (hcomm : π₁ * pairSwap m * π₁⁻¹ = π₂ * pairSwap m * π₂⁻¹) : π₁ = π₂ := by
  have h1_mono := (Finset.mem_filter.1 h1).2.2
  have h2_mono := (Finset.mem_filter.1 h2).2.2
  have himg_eq : Finset.univ.image (fun i : Fin m => π₁ (evenIdx i)) =
      Finset.univ.image (fun i : Fin m => π₂ (evenIdx i)) := by
    ext x
    rw [mem_image_evenIdx_iff_lt_pairSwap h1, mem_image_evenIdx_iff_lt_pairSwap h2, hcomm]
  have heven_eq (i : Fin m) : π₁ (evenIdx i) = π₂ (evenIdx i) :=
    congrFun (eq_of_strictMono_image_eq h1_mono h2_mono himg_eq) i
  ext k
  set i : Fin m := ⟨k.val / 2, by omega⟩
  rcases fin_two_mul_cases k with hk | hk <;> rw [hk]
  · exact congrArg Fin.val (heven_eq i)
  · have hinv₁ : (π₁ * pairSwap m * π₁⁻¹) (π₁ (evenIdx i)) = π₁ (oddIdx i) := by
      simp [pairSwap_evenIdx]
    have hinv₂ : (π₂ * pairSwap m * π₂⁻¹) (π₂ (evenIdx i)) = π₂ (oddIdx i) := by
      simp [pairSwap_evenIdx]
    have hodd : π₁ (oddIdx i) = π₂ (oddIdx i) := by
      rw [← hinv₁, heven_eq i, hcomm, hinv₂]
    exact congrArg Fin.val hodd

private theorem pfaffian_submatrix_swap {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : Aᵀ = -A)
    {u v : Fin (2 * m)} (huv : u ≠ v) :
    (A.submatrix (Equiv.swap u v) (Equiv.swap u v)).pfaffian = -A.pfaffian := by
  let sw : Perm (Fin (2 * m)) := Equiv.swap u v
  have hsw_sq : sw * sw = 1 := Equiv.swap_mul_self u v
  have hsw_inv : sw⁻¹ = sw := Equiv.swap_inv u v
  unfold pfaffian
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun π _ => canonMatching (sw * π))
    (fun π _ => canonMatching_mem _)
    (fun π₁ h1 π₂ h2 heq => ?_)
    (fun π hπ => ⟨canonMatching (sw * π), canonMatching_mem _, ?_⟩)
    (fun π _ => ?_)
  · refine eq_of_mem_orderedMatchings_of_comm h1 h2 ?_
    have h := congrArg (fun p : Perm (Fin (2 * m)) => p * pairSwap m * p⁻¹) heq
    rw [canonMatching_comm_pairSwap, canonMatching_comm_pairSwap] at h
    calc π₁ * pairSwap m * π₁⁻¹
        = (sw * sw) * (π₁ * pairSwap m * π₁⁻¹) * (sw * sw) := by simp [hsw_sq]
      _ = sw * (sw * π₁ * pairSwap m * (sw * π₁)⁻¹) * sw := by
          simp [mul_inv_rev, hsw_inv, mul_assoc]
      _ = sw * (sw * π₂ * pairSwap m * (sw * π₂)⁻¹) * sw := by rw [h]
      _ = (sw * sw) * (π₂ * pairSwap m * π₂⁻¹) * (sw * sw) := by
          simp [mul_inv_rev, hsw_inv, mul_assoc]
      _ = π₂ * pairSwap m * π₂⁻¹ := by simp [hsw_sq]
  · refine eq_of_mem_orderedMatchings_of_comm (canonMatching_mem _) hπ ?_
    rw [canonMatching_comm_pairSwap]
    calc sw * canonMatching (sw * π) * pairSwap m * (sw * canonMatching (sw * π))⁻¹
        = sw * (canonMatching (sw * π) * pairSwap m * (canonMatching (sw * π))⁻¹) * sw := by
            simp [mul_inv_rev, hsw_inv, mul_assoc]
      _ = sw * (sw * π * pairSwap m * (sw * π)⁻¹) * sw := by rw [canonMatching_comm_pairSwap]
      _ = (sw * sw) * (π * pairSwap m * π⁻¹) * (sw * sw) := by
            simp [mul_inv_rev, hsw_inv, mul_assoc]
      _ = π * pairSwap m * π⁻¹ := by simp [hsw_sq]
  · rw [matchingTerm_eq_of_comm_pairSwap hA (canonMatching_comm_pairSwap (sw * π)),
      map_mul, Perm.sign_swap huv]
    simp only [submatrix_apply, Perm.mul_apply, sw, Units.smul_def, Units.val_neg,
      neg_one_mul, neg_smul, neg_neg]

/-- An alternating matrix invariant under swapping two distinct rows/columns `u ≠ v` and vanishing
at `(u, v)` has Pfaffian `0` over every commutative ring (including characteristic `2`). -/
private theorem pfaffian_eq_zero_of_submatrix_swap {R : Type*} [CommRing R] {m : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hB : Bᵀ = -B)
    {u v : Fin (2 * m)} (huv : u ≠ v)
    (hinv : B.submatrix (Equiv.swap u v) (Equiv.swap u v) = B) (hBuv : B u v = 0) :
    B.pfaffian = 0 := by
  let sw : Perm (Fin (2 * m)) := Equiv.swap u v
  have hsw_sq : sw * sw = 1 := Equiv.swap_mul_self u v
  have hsw_inv : sw⁻¹ = sw := Equiv.swap_inv u v
  unfold pfaffian
  refine Finset.sum_involution (fun π _ => canonMatching (sw * π))
    (fun π _ => ?_) (fun π hπ hne => ?_) (fun π _ => canonMatching_mem _)
    (fun π hπ => ?_)
  · rw [matchingTerm_eq_of_comm_pairSwap hB (canonMatching_comm_pairSwap (sw * π)),
      map_mul, Perm.sign_swap huv]
    have hprod : ∏ i : Fin m, B ((sw * π) (evenIdx i)) ((sw * π) (oddIdx i)) =
        ∏ i : Fin m, B (π (evenIdx i)) (π (oddIdx i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      exact congrFun (congrFun hinv (π (evenIdx i))) (π (oddIdx i))
    rw [hprod, Units.smul_def, Units.smul_def, Units.val_mul, Units.val_neg, Units.val_one,
      neg_one_mul, neg_zsmul, add_neg_cancel]
  · intro heq
    have hcomm := congrArg (fun p : Perm (Fin (2 * m)) => p * pairSwap m * p⁻¹) heq
    rw [canonMatching_comm_pairSwap] at hcomm
    set ι : Perm (Fin (2 * m)) := π * pairSwap m * π⁻¹
    have hι_comm : sw * ι * sw = ι := by
      simpa only [ι, mul_inv_rev, hsw_inv, mul_assoc] using hcomm
    have hι_uv : ι u = v := by
      have h1 : sw (ι (sw v)) = ι v := congrArg (fun p : Perm (Fin (2 * m)) => p v) hι_comm
      rw [show sw v = u from Equiv.swap_apply_right u v] at h1
      by_cases hiu : ι u = v
      · exact hiu
      · exfalso
        have hiu_u : ι u ≠ u := by
          intro h
          have : pairSwap m (π⁻¹ u) = π⁻¹ u := by
            apply π.injective
            rw [Perm.inv_def, Equiv.apply_symm_apply]
            exact h
          exact pairSwap_ne_self _ this
        have hfix : sw (ι u) = ι u := Equiv.swap_apply_of_ne_of_ne hiu_u hiu
        rw [hfix] at h1
        exact huv (ι.injective h1)
    set k := π⁻¹ u
    have hku : π k = u := π.apply_symm_apply u
    have hkv : π (pairSwap m k) = v := by
      have := hι_uv
      simpa only [ι, Perm.mul_apply, k] using this
    rcases Nat.mod_two_eq_zero_or_one k.val with h0 | h1
    · set i : Fin m := ⟨k.val / 2, by omega⟩
      have hke : k = evenIdx i := by ext; simp [evenIdx, i]; omega
      have hprod0 : ∏ j : Fin m, B (π (evenIdx j)) (π (oddIdx j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [← hke, hku, ← pairSwap_evenIdx, ← hke, hkv, hBuv]
      exact hne (by rw [hprod0, smul_zero])
    · set i : Fin m := ⟨k.val / 2, by omega⟩
      have hko : k = oddIdx i := by ext; simp [oddIdx, i]; omega
      have hBvu : B v u = 0 := by
        have := congrFun (congrFun hB u) v
        simp only [transpose_apply, Matrix.neg_apply, hBuv, neg_zero] at this
        exact this
      have hprod0 : ∏ j : Fin m, B (π (evenIdx j)) (π (oddIdx j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [← pairSwap_oddIdx, ← hko, hkv, hku, hBvu]
      exact hne (by rw [hprod0, smul_zero])
  · refine eq_of_mem_orderedMatchings_of_comm (canonMatching_mem _) hπ ?_
    rw [canonMatching_comm_pairSwap]
    calc sw * canonMatching (sw * π) * pairSwap m * (sw * canonMatching (sw * π))⁻¹
        = sw * (canonMatching (sw * π) * pairSwap m * (canonMatching (sw * π))⁻¹) * sw := by
            simp [mul_inv_rev, hsw_inv, mul_assoc]
      _ = sw * (sw * π * pairSwap m * (sw * π)⁻¹) * sw := by rw [canonMatching_comm_pairSwap]
      _ = (sw * sw) * (π * pairSwap m * π⁻¹) * (sw * sw) := by
            simp [mul_inv_rev, hsw_inv, mul_assoc]
      _ = π * pairSwap m * π⁻¹ := by simp [hsw_sq]

/-! ### Section 3: Transvection congruence, block diagonal, and Cayley's identity -/

private theorem transvection_transpose {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (i j : n) (c : R) : (transvection i j c)ᵀ = transvection j i c := by
  ext r s
  simp only [transvection, Matrix.add_apply, transpose_apply, single, Matrix.one_apply, of_apply]
  split_ifs <;> simp_all [eq_comm]

private theorem transvection_conj_apply {R : Type*} [CommRing R] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (i j : n) (c : R) (r s : n) :
    (transvection i j c * A * (transvection i j c)ᵀ) r s =
      A r s + (if r = i then c * A j s else 0) + (if s = i then c * A r j else 0) +
        (if r = i ∧ s = i then c * (c * A j j) else 0) := by
  rw [transvection_transpose]
  by_cases hr : r = i <;> by_cases hs : s = i
  · rw [hr, hs, mul_transvection_apply_same j i, transvection_mul_apply_same i j,
      transvection_mul_apply_same i j]
    simp only [↓reduceIte, and_self]
    ring
  · rw [hr, mul_transvection_apply_of_ne j i i s hs, transvection_mul_apply_same i j]
    simp [hs]
  · rw [hs, mul_transvection_apply_same j i, transvection_mul_apply_of_ne i j r i hr,
      transvection_mul_apply_of_ne i j r j hr]
    simp [hr]
  · rw [mul_transvection_apply_of_ne j i r s hs, transvection_mul_apply_of_ne i j r s hr]
    simp [hr, hs]

private theorem pfaffian_transvection {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : Aᵀ = -A) (hdiag : ∀ k, A k k = 0)
    {i j : Fin (2 * m)} (hij : i ≠ j) (c : R) :
    (transvection i j c * A * (transvection i j c)ᵀ).pfaffian = A.pfaffian := by
  let T : Matrix (Fin (2 * m)) (Fin (2 * m)) R := transvection i j c
  let φ : Fin (2 * m) → Fin (2 * m) := fun r => if r = i then j else r
  let B : Matrix (Fin (2 * m)) (Fin (2 * m)) R := A.submatrix φ φ
  have hB_skew : Bᵀ = -B := by
    ext r s
    simp only [B, transpose_apply, submatrix_apply, Matrix.neg_apply]
    have := congrFun (congrFun hA (φ r)) (φ s)
    simpa only [transpose_apply, Matrix.neg_apply] using this
  have hB_swap : B.submatrix (Equiv.swap i j) (Equiv.swap i j) = B := by
    have hφ : ∀ r, φ (Equiv.swap i j r) = φ r := fun r => by
      dsimp only [φ]
      rcases eq_or_ne r i with rfl | hri
      · simp
      · rcases eq_or_ne r j with rfl | hrj
        · simp
        · simp [Equiv.swap_apply_of_ne_of_ne hri hrj, hri]
    ext r s
    simp [B, hφ]
  have hB_ij : B i j = 0 := by simp [B, φ, hdiag]
  have hB_pf : B.pfaffian = 0 := pfaffian_eq_zero_of_submatrix_swap hB_skew hij hB_swap hB_ij
  have hentry (r s : Fin (2 * m)) (hrs : r ≠ s) :
      (T * A * Tᵀ) r s =
        if r = i ∨ s = i then A r s + c * B r s else A r s := by
    rw [transvection_conj_apply]
    by_cases hr : r = i
    · have hs : s ≠ i := fun h => hrs (hr.trans h.symm)
      simp [B, φ, hr, hs]
    · by_cases hs : s = i
      · simp [B, φ, hr, hs]
      · simp [hr, hs]
  have hterm (π : Perm (Fin (2 * m))) :
      ∏ p : Fin m, (T * A * Tᵀ) (π (evenIdx p)) (π (oddIdx p)) =
        (∏ p : Fin m, A (π (evenIdx p)) (π (oddIdx p))) +
          c * (∏ p : Fin m, B (π (evenIdx p)) (π (oddIdx p))) := by
    set k := π⁻¹ i
    set p₀ : Fin m := ⟨k.val / 2, by omega⟩
    have hp₀_hit : π (evenIdx p₀) = i ∨ π (oddIdx p₀) = i := by
      rcases fin_two_mul_cases k with hk | hk
      · left
        rw [← hk]
        exact π.apply_symm_apply i
      · right
        rw [← hk]
        exact π.apply_symm_apply i
    have hother (p : Fin m) (hp : p ≠ p₀) :
        π (evenIdx p) ≠ i ∧ π (oddIdx p) ≠ i := by
      constructor <;> intro h
      · have hk_eq : evenIdx p = k := π.injective (h.trans (π.apply_symm_apply i).symm)
        exact hp (by rw [← div_two_evenIdx p]; exact Fin.ext (by dsimp only [p₀]; rw [hk_eq]))
      · have hk_eq : oddIdx p = k := π.injective (h.trans (π.apply_symm_apply i).symm)
        exact hp (by rw [← div_two_oddIdx p]; exact Fin.ext (by dsimp only [p₀]; rw [hk_eq]))
    have hne_pair (p : Fin m) : π (evenIdx p) ≠ π (oddIdx p) :=
      π.injective.ne (evenIdx_ne_oddIdx p p)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀),
      ← Finset.mul_prod_erase Finset.univ (fun p => A (π (evenIdx p)) (π (oddIdx p)))
        (Finset.mem_univ p₀),
      ← Finset.mul_prod_erase Finset.univ (fun p => B (π (evenIdx p)) (π (oddIdx p)))
        (Finset.mem_univ p₀)]
    have hrestA : ∏ p ∈ Finset.univ.erase p₀, (T * A * Tᵀ) (π (evenIdx p)) (π (oddIdx p)) =
        ∏ p ∈ Finset.univ.erase p₀, A (π (evenIdx p)) (π (oddIdx p)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have ⟨h1, h2⟩ := hother p (Finset.ne_of_mem_erase hp)
      rw [hentry _ _ (hne_pair p), ite_eq_right (by tauto)]
    have hrestB : ∏ p ∈ Finset.univ.erase p₀, B (π (evenIdx p)) (π (oddIdx p)) =
        ∏ p ∈ Finset.univ.erase p₀, A (π (evenIdx p)) (π (oddIdx p)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have ⟨h1, h2⟩ := hother p (Finset.ne_of_mem_erase hp)
      simp [B, φ, h1, h2]
    rw [hentry _ _ (hne_pair p₀), ite_eq_left hp₀_hit, hrestA, hrestB]
    ring
  have hsum : (T * A * Tᵀ).pfaffian = A.pfaffian + c * B.pfaffian := by
    unfold pfaffian
    simp_rw [hterm, smul_add, Finset.sum_add_distrib, Units.smul_def, zsmul_eq_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    ring
  rw [hsum, hB_pf, mul_zero, add_zero]

/-- Shift `Fin (2 * m)` up by `2` into `Fin (2 * (m + 1))`. -/
private def shiftTwo {m : ℕ} (k : Fin (2 * m)) : Fin (2 * (m + 1)) := ⟨k.val + 2, by omega⟩

private theorem shiftTwo_inj {m : ℕ} : Function.Injective (@shiftTwo m) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp only [shiftTwo] at hv
  exact Fin.ext (by omega)

private theorem shiftTwo_evenIdx {m : ℕ} (i : Fin m) :
    shiftTwo (evenIdx i) = evenIdx i.succ :=
  Fin.ext (by simp only [shiftTwo, evenIdx, Fin.val_succ]; omega)

private theorem shiftTwo_oddIdx {m : ℕ} (i : Fin m) :
    shiftTwo (oddIdx i) = oddIdx i.succ :=
  Fin.ext (by simp only [shiftTwo, oddIdx, Fin.val_succ]; omega)

/-- Lift a permutation of `Fin (2 * m)` to `Fin (2 * (m + 1))` fixing `0` and `1`. -/
private def shiftTwoPerm {m : ℕ} (π : Perm (Fin (2 * m))) : Perm (Fin (2 * (m + 1))) where
  toFun k := if hk : k.val < 2 then k else shiftTwo (π ⟨k.val - 2, by omega⟩)
  invFun k := if hk : k.val < 2 then k else shiftTwo (π⁻¹ ⟨k.val - 2, by omega⟩)
  left_inv k := by
    by_cases hk : k.val < 2
    · simp [hk]
    · simp only [hk, ↓reduceDIte, shiftTwo]
      have hge : ¬ (π ⟨k.val - 2, by omega⟩).val + 2 < 2 := by omega
      simp only [hge, ↓reduceDIte]
      have hfin : (⟨(π ⟨k.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin (2 * m)) =
          π ⟨k.val - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      apply Fin.ext
      dsimp only
      rw [hfin, Perm.inv_def, Equiv.symm_apply_apply]
      dsimp only
      omega
  right_inv k := by
    by_cases hk : k.val < 2
    · simp [hk]
    · simp only [hk, ↓reduceDIte, shiftTwo]
      have hge : ¬ (π⁻¹ ⟨k.val - 2, by omega⟩).val + 2 < 2 := by omega
      simp only [hge, ↓reduceDIte]
      have hfin : (⟨(π⁻¹ ⟨k.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin (2 * m)) =
          π⁻¹ ⟨k.val - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      apply Fin.ext
      dsimp only
      rw [hfin, Perm.inv_def, Equiv.apply_symm_apply]
      dsimp only
      omega

private theorem shiftTwoPerm_apply_lt {m : ℕ} (π : Perm (Fin (2 * m)))
    {k : Fin (2 * (m + 1))} (hk : k.val < 2) : shiftTwoPerm π k = k := by
  simp only [shiftTwoPerm, Equiv.coe_fn_mk, hk, ↓reduceDIte]

private theorem shiftTwoPerm_apply_shiftTwo {m : ℕ} (π : Perm (Fin (2 * m))) (k : Fin (2 * m)) :
    shiftTwoPerm π (shiftTwo k) = shiftTwo (π k) := by
  have hge : ¬ (shiftTwo k).val < 2 := by simp [shiftTwo]
  have hfin : (⟨(shiftTwo k).val - 2, by omega⟩ : Fin (2 * m)) = k := Fin.ext (by simp [shiftTwo])
  simp only [shiftTwoPerm, Equiv.coe_fn_mk, hge, ↓reduceDIte, hfin]

private theorem shiftTwoPerm_mul {m : ℕ} (π₁ π₂ : Perm (Fin (2 * m))) :
    shiftTwoPerm (π₁ * π₂) = shiftTwoPerm π₁ * shiftTwoPerm π₂ := by
  ext k
  by_cases hk : k.val < 2
  · rw [Perm.mul_apply, shiftTwoPerm_apply_lt _ hk, shiftTwoPerm_apply_lt _ hk,
      shiftTwoPerm_apply_lt _ hk]
  · set k' : Fin (2 * m) := ⟨k.val - 2, by omega⟩
    have hkeq : k = shiftTwo k' := Fin.ext (by simp only [shiftTwo, k']; omega)
    rw [hkeq, Perm.mul_apply, shiftTwoPerm_apply_shiftTwo, shiftTwoPerm_apply_shiftTwo,
      shiftTwoPerm_apply_shiftTwo, Perm.mul_apply]

private theorem shiftTwoPerm_swap {m : ℕ} (a b : Fin (2 * m)) :
    shiftTwoPerm (Equiv.swap a b) = Equiv.swap (shiftTwo a) (shiftTwo b) := by
  ext k
  by_cases hk : k.val < 2
  · rw [shiftTwoPerm_apply_lt _ hk]
    have h1 : k ≠ shiftTwo a := fun h => by
      rw [h] at hk
      simp [shiftTwo] at hk
    have h2 : k ≠ shiftTwo b := fun h => by
      rw [h] at hk
      simp [shiftTwo] at hk
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · set k' : Fin (2 * m) := ⟨k.val - 2, by omega⟩
    have hkeq : k = shiftTwo k' := Fin.ext (by simp only [shiftTwo, k']; omega)
    rw [hkeq, shiftTwoPerm_apply_shiftTwo]
    rcases eq_or_ne k' a with rfl | hka
    · simp
    · rcases eq_or_ne k' b with rfl | hkb
      · simp
      · rw [Equiv.swap_apply_of_ne_of_ne hka hkb,
          Equiv.swap_apply_of_ne_of_ne (shiftTwo_inj.ne hka) (shiftTwo_inj.ne hkb)]

private theorem sign_shiftTwoPerm {m : ℕ} (π : Perm (Fin (2 * m))) :
    Perm.sign (shiftTwoPerm π) = Perm.sign π := by
  induction π using Perm.swap_induction_on with
  | one =>
    have h1 : shiftTwoPerm (1 : Perm (Fin (2 * m))) = 1 := by
      ext k
      simp only [shiftTwoPerm, Equiv.coe_fn_mk, Perm.one_apply]
      split_ifs
      · rfl
      · simp only [shiftTwo]
        omega
    rw [h1, map_one, map_one]
  | swap_mul f x y hxy ih =>
    rw [shiftTwoPerm_mul, map_mul, map_mul, ih, shiftTwoPerm_swap,
      Perm.sign_swap hxy, Perm.sign_swap (shiftTwo_inj.ne hxy)]

private theorem orderedMatchings_apply_zero {m : ℕ} {π : Perm (Fin (2 * (m + 1)))}
    (hπ : π ∈ orderedMatchings (m + 1)) : π ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  obtain ⟨hlt, hmono⟩ := (Finset.mem_filter.1 hπ).2
  set k := π⁻¹ ⟨0, by omega⟩
  have hk : π k = ⟨0, by omega⟩ := π.apply_symm_apply _
  rcases fin_two_mul_cases k with hke | hko
  · set i : Fin (m + 1) := ⟨k.val / 2, by omega⟩
    rcases eq_or_ne i ⟨0, by omega⟩ with hi0 | hi0
    · have he0 : evenIdx i = ⟨0, by omega⟩ := Fin.ext (by simp [evenIdx, hi0])
      conv_lhs => rw [← he0, ← hke]
      exact hk
    · exfalso
      have hgt : (⟨0, by omega⟩ : Fin (m + 1)) < i :=
        Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
      have := hmono ⟨0, by omega⟩ i hgt
      rw [← hke, hk] at this
      exact Nat.not_lt_zero _ (Fin.lt_def.1 this)
  · exfalso
    have := hlt ⟨k.val / 2, by omega⟩
    rw [← hko, hk] at this
    exact Nat.not_lt_zero _ (Fin.lt_def.1 this)

private theorem shiftTwoPerm_mem_orderedMatchings {m : ℕ} {π : Perm (Fin (2 * m))}
    (hπ : π ∈ orderedMatchings m) :
    shiftTwoPerm π ∈
      (orderedMatchings (m + 1)).filter (fun σ => σ ⟨1, by omega⟩ = ⟨1, by omega⟩) := by
  obtain ⟨hlt, hmono⟩ := (Finset.mem_filter.1 hπ).2
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩,
    shiftTwoPerm_apply_lt π (by dsimp only; omega)⟩
  · intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · have h0 : evenIdx (0 : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
      have h1 : oddIdx (0 : Fin (m + 1)) = ⟨1, by omega⟩ := Fin.ext rfl
      rw [h0, h1, shiftTwoPerm_apply_lt _ (by dsimp only; omega),
        shiftTwoPerm_apply_lt _ (by dsimp only; omega), Fin.lt_def]
      dsimp only
      omega
    · rw [← shiftTwo_evenIdx, ← shiftTwo_oddIdx, shiftTwoPerm_apply_shiftTwo,
        shiftTwoPerm_apply_shiftTwo, Fin.lt_def]
      exact Nat.add_lt_add_right (Fin.lt_def.1 (hlt i')) 2
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases (fun hij => absurd hij (lt_irrefl _)) (fun j' _ => ?_) j
      have h0 : evenIdx (0 : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
      rw [h0, shiftTwoPerm_apply_lt _ (by dsimp only; omega), ← shiftTwo_evenIdx,
        shiftTwoPerm_apply_shiftTwo, Fin.lt_def]
      dsimp only [shiftTwo]
      omega
    · refine Fin.cases (fun hij => absurd (Fin.lt_def.1 hij) (Nat.not_lt_zero _))
        (fun j' hij => ?_) j
      rw [← shiftTwo_evenIdx, ← shiftTwo_evenIdx, shiftTwoPerm_apply_shiftTwo,
        shiftTwoPerm_apply_shiftTwo, Fin.lt_def]
      exact Nat.add_lt_add_right (Fin.lt_def.1 (hmono i' j' (Fin.succ_lt_succ_iff.1 hij))) 2

private theorem exists_shiftTwoPerm_of_orderedMatchings {m : ℕ} {σ : Perm (Fin (2 * (m + 1)))}
    (hσ : σ ∈ (orderedMatchings (m + 1)).filter (fun σ => σ ⟨1, by omega⟩ = ⟨1, by omega⟩)) :
    ∃ π ∈ orderedMatchings m, shiftTwoPerm π = σ := by
  obtain ⟨hσ_mem, hσ1⟩ := Finset.mem_filter.1 hσ
  have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := orderedMatchings_apply_zero hσ_mem
  have hge_of_fix : ∀ (τ : Perm (Fin (2 * (m + 1)))),
      τ ⟨0, by omega⟩ = ⟨0, by omega⟩ → τ ⟨1, by omega⟩ = ⟨1, by omega⟩ →
      ∀ k : Fin (2 * m), 2 ≤ (τ (shiftTwo k)).val := by
    intro τ hτ0 hτ1 k
    have h0' : (τ (shiftTwo k)).val ≠ 0 := fun h => by
      have := congrArg Fin.val (τ.injective ((Fin.ext h).trans hτ0.symm))
      simp [shiftTwo] at this
    have h1' : (τ (shiftTwo k)).val ≠ 1 := fun h => by
      have := congrArg Fin.val (τ.injective ((Fin.ext h).trans hτ1.symm))
      simp [shiftTwo] at this
    omega
  have hσ_ge : ∀ k : Fin (2 * m), 2 ≤ (σ (shiftTwo k)).val := hge_of_fix σ hσ0 hσ1
  have hσinv0 : σ⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    rw [Perm.inv_def, Equiv.symm_apply_eq]
    exact hσ0.symm
  have hσinv1 : σ⁻¹ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    rw [Perm.inv_def, Equiv.symm_apply_eq]
    exact hσ1.symm
  have hσinv_ge : ∀ k : Fin (2 * m), 2 ≤ (σ⁻¹ (shiftTwo k)).val := hge_of_fix σ⁻¹ hσinv0 hσinv1
  let π : Perm (Fin (2 * m)) :=
    { toFun := fun k => ⟨(σ (shiftTwo k)).val - 2, by
        have := hσ_ge k
        have := (σ (shiftTwo k)).isLt
        omega⟩
      invFun := fun k => ⟨(σ⁻¹ (shiftTwo k)).val - 2, by
        have := hσinv_ge k
        have := (σ⁻¹ (shiftTwo k)).isLt
        omega⟩
      left_inv := fun k => by
        have hge := hσ_ge k
        have hlt := (σ (shiftTwo k)).isLt
        let idx : Fin (2 * m) := ⟨(σ (shiftTwo k)).val - 2, by omega⟩
        have hs : shiftTwo idx = σ (shiftTwo k) := Fin.ext (Nat.sub_add_cancel hge)
        apply Fin.ext
        change (σ⁻¹ (shiftTwo idx)).val - 2 = k.val
        rw [hs, Perm.inv_def, Equiv.symm_apply_apply]
        dsimp only [shiftTwo]
        omega
      right_inv := fun k => by
        have hge := hσinv_ge k
        have hlt := (σ⁻¹ (shiftTwo k)).isLt
        let idx : Fin (2 * m) := ⟨(σ⁻¹ (shiftTwo k)).val - 2, by omega⟩
        have hs : shiftTwo idx = σ⁻¹ (shiftTwo k) := Fin.ext (Nat.sub_add_cancel hge)
        apply Fin.ext
        change (σ (shiftTwo idx)).val - 2 = k.val
        rw [hs, Perm.inv_def, Equiv.apply_symm_apply]
        dsimp only [shiftTwo]
        omega }
  have hlift_eq : shiftTwoPerm π = σ := by
    ext k
    by_cases hk : k.val < 2
    · rw [shiftTwoPerm_apply_lt π hk]
      by_cases h0' : k.val = 0
      · rw [show k = ⟨0, by omega⟩ from Fin.ext h0', hσ0]
      · rw [show k = ⟨1, by omega⟩ from Fin.ext (by dsimp only; omega), hσ1]
    · set k' : Fin (2 * m) := ⟨k.val - 2, by omega⟩
      have hkeq : k = shiftTwo k' := Fin.ext (by simp only [shiftTwo, k']; omega)
      have hge := hσ_ge k'
      rw [hkeq, shiftTwoPerm_apply_shiftTwo]
      change (σ (shiftTwo k')).val - 2 + 2 = (σ (shiftTwo k')).val
      omega
  obtain ⟨hlt, hmono⟩ := (Finset.mem_filter.1 hσ_mem).2
  refine ⟨π, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, hlift_eq⟩
  · intro i
    have h1 := Fin.lt_def.1 (hlt i.succ)
    rw [← shiftTwo_evenIdx, ← shiftTwo_oddIdx] at h1
    have := hσ_ge (evenIdx i)
    have := hσ_ge (oddIdx i)
    change (σ (shiftTwo (evenIdx i))).val - 2 < (σ (shiftTwo (oddIdx i))).val - 2
    omega
  · intro i j hij
    have h1 := Fin.lt_def.1 (hmono i.succ j.succ (Fin.succ_lt_succ_iff.2 hij))
    rw [← shiftTwo_evenIdx, ← shiftTwo_evenIdx] at h1
    have := hσ_ge (evenIdx i)
    have := hσ_ge (evenIdx j)
    change (σ (shiftTwo (evenIdx i))).val - 2 < (σ (shiftTwo (evenIdx j))).val - 2
    omega

private theorem pfaffian_blockDiag {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R}
    (h0 : ∀ k : Fin (2 * m), A ⟨0, by omega⟩ (shiftTwo k) = 0) :
    A.pfaffian = A ⟨0, by omega⟩ ⟨1, by omega⟩ * (A.submatrix shiftTwo shiftTwo).pfaffian := by
  have hfilt : A.pfaffian =
      ∑ π ∈ (orderedMatchings (m + 1)).filter (fun π => π ⟨1, by omega⟩ = ⟨1, by omega⟩),
        Perm.sign π • ∏ i : Fin (m + 1), A (π (evenIdx i)) (π (oddIdx i)) := by
    unfold pfaffian
    rw [← Finset.sum_filter_add_sum_filter_not (orderedMatchings (m + 1))
      (fun π => π ⟨1, by omega⟩ = ⟨1, by omega⟩)]
    have hrest : ∑ π ∈ (orderedMatchings (m + 1)).filter
        (fun π => ¬ (π ⟨1, by omega⟩ = ⟨1, by omega⟩)),
        Perm.sign π • ∏ i : Fin (m + 1), A (π (evenIdx i)) (π (oddIdx i)) = 0 := by
      refine Finset.sum_eq_zero fun π hπ => ?_
      obtain ⟨hπ_mem, hne1⟩ := Finset.mem_filter.1 hπ
      have hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩ := orderedMatchings_apply_zero hπ_mem
      have hne0 : π ⟨1, by omega⟩ ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg Fin.val (π.injective (h.trans hπ0.symm))
        dsimp only at this
        omega
      have hge2 : 2 ≤ (π ⟨1, by omega⟩).val := by
        have h1 : (π ⟨1, by omega⟩).val ≠ 0 := fun h => hne0 (Fin.ext h)
        have h2 : (π ⟨1, by omega⟩).val ≠ 1 := fun h => hne1 (Fin.ext h)
        omega
      set k : Fin (2 * m) := ⟨(π ⟨1, by omega⟩).val - 2, by omega⟩
      have hshift : π ⟨1, by omega⟩ = shiftTwo k := Fin.ext (by dsimp only [shiftTwo, k]; omega)
      have hprod0 : ∏ i : Fin (m + 1), A (π (evenIdx i)) (π (oddIdx i)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (m + 1))) ?_
        have he0 : evenIdx (⟨0, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
        have ho0 : oddIdx (⟨0, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ := Fin.ext rfl
        rw [he0, ho0, hπ0, hshift, h0 k]
      rw [hprod0, smul_zero]
    rw [hrest, add_zero]
  rw [hfilt]
  unfold pfaffian
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun π _ => shiftTwoPerm π)
    (fun _ hπ => shiftTwoPerm_mem_orderedMatchings hπ)
    (fun π₁ _ π₂ _ heq => ?_)
    (fun _ hσ => by
      obtain ⟨π, hπ, hEq⟩ := exists_shiftTwoPerm_of_orderedMatchings hσ
      exact ⟨π, hπ, hEq⟩)
    (fun π _ => ?_)
  · ext k
    have h := congrArg (fun p : Perm (Fin (2 * (m + 1))) => p (shiftTwo k)) heq
    rw [shiftTwoPerm_apply_shiftTwo, shiftTwoPerm_apply_shiftTwo] at h
    exact congrArg Fin.val (shiftTwo_inj h)
  · rw [sign_shiftTwoPerm, Fin.prod_univ_succ]
    have h0' : shiftTwoPerm π (evenIdx (0 : Fin (m + 1))) = ⟨0, by omega⟩ := by
      have he0 : evenIdx (0 : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
      rw [he0, shiftTwoPerm_apply_lt _ (by dsimp only; omega)]
    have h1' : shiftTwoPerm π (oddIdx (0 : Fin (m + 1))) = ⟨1, by omega⟩ := by
      have ho0 : oddIdx (0 : Fin (m + 1)) = ⟨1, by omega⟩ := Fin.ext rfl
      rw [ho0, shiftTwoPerm_apply_lt _ (by dsimp only; omega)]
    rw [h0', h1']
    have hrest : ∏ i : Fin m, A (shiftTwoPerm π (evenIdx i.succ)) (shiftTwoPerm π (oddIdx i.succ)) =
        ∏ i : Fin m, A.submatrix shiftTwo shiftTwo (π (evenIdx i)) (π (oddIdx i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← shiftTwo_evenIdx, ← shiftTwo_oddIdx, shiftTwoPerm_apply_shiftTwo,
        shiftTwoPerm_apply_shiftTwo, submatrix_apply]
    rw [hrest, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    ring

/-- The standard block-diagonal alternating matrix `J_{2m}` with `2 × 2` blocks
`[[0, 1], [-1, 0]]`. -/
@[expose] def stdSkew {R : Type*} [CommRing R] (m : ℕ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.of fun i j =>
    if i.val % 2 = 0 ∧ j.val = i.val + 1 then 1
    else if j.val % 2 = 0 ∧ i.val = j.val + 1 then -1
    else 0

theorem stdSkew_transpose {R : Type*} [CommRing R] (m : ℕ) :
    (stdSkew (R := R) m)ᵀ = -stdSkew m := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, stdSkew, of_apply]
  by_cases h1 : i.val % 2 = 0 ∧ j.val = i.val + 1 <;>
    by_cases h2 : j.val % 2 = 0 ∧ i.val = j.val + 1
  · exfalso; omega
  · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, neg_neg]
  · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, neg_zero]

theorem stdSkew_diag {R : Type*} [CommRing R] (m : ℕ) (i : Fin (2 * m)) :
    stdSkew (R := R) m i i = 0 := by
  simp only [stdSkew, of_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The Pfaffian of the standard symplectic block matrix `stdSkew m` is `1`. -/
@[simp] theorem pfaffian_stdSkew {R : Type*} [CommRing R] (m : ℕ) :
    (stdSkew (R := R) m).pfaffian = 1 := by
  induction m with
  | zero => exact pfaffian_zero _
  | succ m ih =>
    have h0 : ∀ k : Fin (2 * m), stdSkew (R := R) (m + 1) ⟨0, by omega⟩ (shiftTwo k) = 0 := by
      intro k
      simp only [stdSkew, of_apply, shiftTwo]
      have h1 : ¬ (True ∧ k.val + 2 = 0 + 1) := by omega
      have h2 : ¬ ((k.val + 2) % 2 = 0 ∧ 0 = k.val + 2 + 1) := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
    rw [pfaffian_blockDiag h0]
    have h01 : stdSkew (R := R) (m + 1) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
      simp only [stdSkew, of_apply]
      norm_num
    have hsub : (stdSkew (R := R) (m + 1)).submatrix shiftTwo shiftTwo = stdSkew m := by
      ext i j
      simp only [submatrix_apply, stdSkew, of_apply, shiftTwo]
      have hmod1 : (i.val + 2) % 2 = i.val % 2 := by omega
      have hmod2 : (j.val + 2) % 2 = j.val % 2 := by omega
      simp only [hmod1, hmod2]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [h01, one_mul, hsub, ih]

private theorem det_blockDiag_two {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R}
    (h00 : A ⟨0, by omega⟩ ⟨0, by omega⟩ = 0)
    (h11 : A ⟨1, by omega⟩ ⟨1, by omega⟩ = 0)
    (h10 : A ⟨1, by omega⟩ ⟨0, by omega⟩ = -A ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h0 : ∀ k : Fin (2 * m), A ⟨0, by omega⟩ (shiftTwo k) = 0)
    (h1 : ∀ k : Fin (2 * m), A ⟨1, by omega⟩ (shiftTwo k) = 0) :
    A.det = A ⟨0, by omega⟩ ⟨1, by omega⟩ ^ 2 * (A.submatrix shiftTwo shiftTwo).det := by
  let e : Fin (2 * (m + 1)) ≃ Fin 2 ⊕ Fin (2 * m) :=
    (finCongr (by omega : 2 * (m + 1) = 2 + 2 * m)).trans finSumFinEquiv.symm
  have heL (i : Fin 2) : e.symm (Sum.inl i) = ⟨i.val, by omega⟩ := by
    ext; simp [e, finSumFinEquiv]
  have heR (j : Fin (2 * m)) : e.symm (Sum.inr j) = shiftTwo j := by
    ext; simp [e, finSumFinEquiv, shiftTwo]
  have hre : A.reindex e e =
      Matrix.fromBlocks
        (Matrix.of fun i j : Fin 2 => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
        0
        (Matrix.of fun i j => A (shiftTwo i) ⟨j.val, by omega⟩)
        (A.submatrix shiftTwo shiftTwo) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₁, of_apply, heL]
    · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₂, heL, heR]
      fin_cases i
      · exact h0 j
      · exact h1 j
    · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₁, of_apply, heL, heR]
    · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₂, heR]
  rw [← Matrix.det_reindex_self e A, hre, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two]
  simp only [of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, h00, h11, h10]
  ring

/-- Transvection congruence `T N Tᵀ` preserves alternatingness, Pfaffian, determinant, and
off-`r` entries while updating column `r` by `c` times column `u`. -/
private theorem transvection_conj_alternating {R : Type*} [CommRing R] {m : ℕ}
    {r u : Fin (2 * m)} (hru : r ≠ u) (c : R)
    {N : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hN_skew : Nᵀ = -N) (hN_diag : ∀ i, N i i = 0) :
    let N' := transvection r u c * N * (transvection r u c)ᵀ
    N'ᵀ = -N' ∧ (∀ i, N' i i = 0) ∧ N'.pfaffian = N.pfaffian ∧ N'.det = N.det ∧
    (∀ p q, p ≠ r → q ≠ r → N' p q = N p q) ∧
    (∀ p, p ≠ r → N' p r = N p r + c * N p u) := by
  refine ⟨?_, ?_, pfaffian_transvection hN_skew hN_diag hru c, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hN_skew, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · intro i
    rw [transvection_conj_apply, hN_diag, hN_diag]
    by_cases hi : i = r
    · subst hi
      have hskew_ur : N u i = -N i u := by
        have := congrFun (congrFun hN_skew i) u
        simpa only [transpose_apply, Matrix.neg_apply] using this
      simp only [↓reduceIte, and_self]
      rw [hskew_ur]
      ring
    · simp [hi]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_transvection_of_ne r u hru c, one_mul, mul_one]
  · intro p q hp hq
    rw [transvection_conj_apply]
    simp [hp, hq]
  · intro p hp
    rw [transvection_conj_apply]
    simp [hp]

/-- Clear the first `t` tail entries in rows `0` and `1` of an alternating matrix over a field
with nonzero `(0, 1)` pivot via transvection congruences, preserving Pfaffian and determinant. -/
private theorem exists_clear_first_two_rows {F : Type*} [Field F] {m : ℕ}
    (A₁ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) F)
    (hA₁_skew : A₁ᵀ = -A₁) (hA₁_diag : ∀ i, A₁ i i = 0)
    (ha : A₁ ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0) :
    ∀ t ≤ 2 * m,
      ∃ M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) F,
        Mᵀ = -M ∧ (∀ i, M i i = 0) ∧
        M ⟨0, by omega⟩ ⟨1, by omega⟩ = A₁ ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
        M.pfaffian = A₁.pfaffian ∧ M.det = A₁.det ∧
        (∀ k : Fin (2 * m), k.val < t →
          M ⟨0, by omega⟩ (shiftTwo k) = 0 ∧ M ⟨1, by omega⟩ (shiftTwo k) = 0) := by
  set a : F := A₁ ⟨0, by omega⟩ ⟨1, by omega⟩
  intro t ht
  induction t with
  | zero => exact ⟨A₁, hA₁_skew, hA₁_diag, rfl, rfl, rfl, fun k hk => by omega⟩
  | succ t ih =>
    obtain ⟨M, hM_skew, hM_diag, hMa, hMpf, hMdet, hMclr⟩ := ih (by omega)
    let k : Fin (2 * m) := ⟨t, by omega⟩
    let r : Fin (2 * (m + 1)) := shiftTwo k
    have hr0 : r ≠ ⟨0, by omega⟩ := fun h => by
      have := congrArg Fin.val h
      simp [r, shiftTwo] at this
    have hr1 : r ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val h
      simp [r, shiftTwo] at this
    let M₁ := transvection r ⟨1, by omega⟩ (-(M ⟨0, by omega⟩ r) / a) * M *
      (transvection r ⟨1, by omega⟩ (-(M ⟨0, by omega⟩ r) / a))ᵀ
    obtain ⟨hM₁_skew, hM₁_diag, hM₁_pf, hM₁_det, hM₁_eq, hM₁_col⟩ :
        M₁ᵀ = -M₁ ∧ (∀ i, M₁ i i = 0) ∧ M₁.pfaffian = M.pfaffian ∧ M₁.det = M.det ∧
        (∀ p q, p ≠ r → q ≠ r → M₁ p q = M p q) ∧
        (∀ p, p ≠ r → M₁ p r = M p r + (-(M ⟨0, by omega⟩ r) / a) * M p ⟨1, by omega⟩) :=
      transvection_conj_alternating hr1 (-(M ⟨0, by omega⟩ r) / a) hM_skew hM_diag
    have hM₁_a : M₁ ⟨0, by omega⟩ ⟨1, by omega⟩ = a := by
      rw [hM₁_eq _ _ hr0.symm hr1.symm, hMa]
    have hM₁_0r : M₁ ⟨0, by omega⟩ r = 0 := by
      rw [hM₁_col _ hr0.symm, hMa, div_mul_cancel₀ _ ha]
      ring
    let M₂ := transvection r ⟨0, by omega⟩ (M₁ ⟨1, by omega⟩ r / a) * M₁ *
      (transvection r ⟨0, by omega⟩ (M₁ ⟨1, by omega⟩ r / a))ᵀ
    obtain ⟨hM₂_skew, hM₂_diag, hM₂_pf, hM₂_det, hM₂_eq, hM₂_col⟩ :
        M₂ᵀ = -M₂ ∧ (∀ i, M₂ i i = 0) ∧ M₂.pfaffian = M₁.pfaffian ∧ M₂.det = M₁.det ∧
        (∀ p q, p ≠ r → q ≠ r → M₂ p q = M₁ p q) ∧
        (∀ p, p ≠ r → M₂ p r = M₁ p r + (M₁ ⟨1, by omega⟩ r / a) * M₁ p ⟨0, by omega⟩) :=
      transvection_conj_alternating hr0 (M₁ ⟨1, by omega⟩ r / a) hM₁_skew hM₁_diag
    have hM₁_10 : M₁ ⟨1, by omega⟩ ⟨0, by omega⟩ = -a := by
      have := congrFun (congrFun hM₁_skew ⟨0, by omega⟩) ⟨1, by omega⟩
      rw [transpose_apply, Matrix.neg_apply] at this
      change M₁ ⟨1, by omega⟩ ⟨0, by omega⟩ = -M₁ ⟨0, by omega⟩ ⟨1, by omega⟩ at this
      rw [this, hM₁_a]
    refine ⟨M₂, hM₂_skew, hM₂_diag, by rw [hM₂_eq _ _ hr0.symm hr1.symm, hM₁_a],
      hM₂_pf.trans (hM₁_pf.trans hMpf), hM₂_det.trans (hM₁_det.trans hMdet), ?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · have hjr : shiftTwo j ≠ r := fun h => by
        have := congrArg Fin.val h
        simp [r, shiftTwo, k] at this
        omega
      rw [hM₂_eq _ _ hr0.symm hjr, hM₂_eq _ _ hr1.symm hjr,
        hM₁_eq _ _ hr0.symm hjr, hM₁_eq _ _ hr1.symm hjr]
      exact hMclr j hlt
    · have hjk : shiftTwo j = r := Fin.ext (by simp [r, shiftTwo, k, heq])
      rw [hjk]
      refine ⟨?_, ?_⟩
      · rw [hM₂_col _ hr0.symm, hM₁_0r, hM₁_diag ⟨0, by omega⟩, mul_zero, add_zero]
      · rw [hM₂_col _ hr1.symm, hM₁_10, mul_neg, div_mul_cancel₀ _ ha]
        ring

private theorem pfaffian_sq_of_field {F : Type*} [Field F] :
    ∀ {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F),
      Aᵀ = -A → (∀ i, A i i = 0) → A.pfaffian ^ 2 = A.det
  | 0, A, _, _ => by simp [pfaffian_zero]
  | m + 1, A, hA, hdiag => by
    by_cases hrow : ∀ j : Fin (2 * (m + 1)), A ⟨0, by omega⟩ j = 0
    · rw [pfaffian_blockDiag (fun k => hrow (shiftTwo k)), hrow ⟨1, by omega⟩, zero_mul,
        zero_pow two_ne_zero, Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ hrow]
    · push Not at hrow
      obtain ⟨j₀, hj₀⟩ := hrow
      have hj₀_ne0 : j₀ ≠ ⟨0, by omega⟩ := fun h => hj₀ (h ▸ hdiag _)
      have hswap_step : ∃ A₁ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) F,
          A₁ᵀ = -A₁ ∧ (∀ i, A₁ i i = 0) ∧ A₁ ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 ∧
          A₁.pfaffian ^ 2 = A.pfaffian ^ 2 ∧ A₁.det = A.det := by
        by_cases h1 : j₀ = ⟨1, by omega⟩
        · exact ⟨A, hA, hdiag, h1 ▸ hj₀, rfl, rfl⟩
        · let sw : Perm (Fin (2 * (m + 1))) := Equiv.swap ⟨1, by omega⟩ j₀
          refine ⟨A.submatrix sw sw, ?_, fun i => hdiag (sw i), ?_, ?_, ?_⟩
          · ext r s
            simp only [transpose_apply, submatrix_apply, Matrix.neg_apply]
            have := congrFun (congrFun hA (sw r)) (sw s)
            simpa only [transpose_apply, Matrix.neg_apply] using this
          · have h0ne1 : (⟨0, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨1, by omega⟩ := fun h =>
              Nat.zero_ne_one (congrArg Fin.val h)
            have hsw0 : sw ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
              Equiv.swap_apply_of_ne_of_ne h0ne1 hj₀_ne0.symm
            have hsw1 : sw ⟨1, by omega⟩ = j₀ := Equiv.swap_apply_left _ _
            simpa only [submatrix_apply, hsw0, hsw1] using hj₀
          · rw [pfaffian_submatrix_swap hA (Ne.symm h1), neg_sq]
          · exact Matrix.det_submatrix_equiv_self sw A
      obtain ⟨A₁, hA₁_skew, hA₁_diag, ha, hpf1, hdet1⟩ := hswap_step
      obtain ⟨M, hM_skew, hM_diag, _, hMpf, hMdet, hMclr⟩ :=
        exists_clear_first_two_rows A₁ hA₁_skew hA₁_diag ha (2 * m) le_rfl
      have hM0 : ∀ k : Fin (2 * m), M ⟨0, by omega⟩ (shiftTwo k) = 0 :=
        fun k => (hMclr k k.isLt).1
      have hM1 : ∀ k : Fin (2 * m), M ⟨1, by omega⟩ (shiftTwo k) = 0 :=
        fun k => (hMclr k k.isLt).2
      have hM10 : M ⟨1, by omega⟩ ⟨0, by omega⟩ = -M ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        have := congrFun (congrFun hM_skew ⟨0, by omega⟩) ⟨1, by omega⟩
        simpa only [transpose_apply, Matrix.neg_apply] using this
      have hsub_skew : (M.submatrix shiftTwo shiftTwo)ᵀ = -(M.submatrix shiftTwo shiftTwo) := by
        ext r s
        simp only [transpose_apply, submatrix_apply, Matrix.neg_apply]
        have := congrFun (congrFun hM_skew (shiftTwo r)) (shiftTwo s)
        simpa only [transpose_apply, Matrix.neg_apply] using this
      have hih := pfaffian_sq_of_field (M.submatrix shiftTwo shiftTwo) hsub_skew
        (fun i => hM_diag (shiftTwo i))
      rw [← hpf1, ← hdet1, ← hMpf, ← hMdet, pfaffian_blockDiag hM0,
        det_blockDiag_two (hM_diag _) (hM_diag _) hM10 hM0 hM1, mul_pow, hih]

/-- **Cayley's Pfaffian identity** [Cayley1849]: for every alternating `(2 * m) × (2 * m)` matrix
`A` (`Aᵀ = -A` and `∀ i, A i i = 0`) over any commutative ring `R` (including characteristic `2`),
`A.pfaffian ^ 2 = A.det`. -/
theorem pfaffian_sq {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0) :
    A.pfaffian ^ 2 = A.det := by
  let σ := Fin (2 * m) × Fin (2 * m)
  let G : Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial σ ℤ) :=
    Matrix.of fun i j =>
      if i < j then MvPolynomial.X (i, j)
      else if j < i then -MvPolynomial.X (j, i)
      else 0
  have hG_skew : Gᵀ = -G := by
    ext i j
    simp only [transpose_apply, Matrix.neg_apply, G, of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.2 hij.le]
    · simp
    · simp [hji, not_lt.2 hji.le]
  have hG_diag : ∀ i, G i i = 0 := fun i => by simp [G]
  let K := FractionRing (MvPolynomial σ ℤ)
  let ι : MvPolynomial σ ℤ →+* K := algebraMap (MvPolynomial σ ℤ) K
  have hK : (G.map ι).pfaffian ^ 2 = (G.map ι).det := by
    refine pfaffian_sq_of_field (G.map ι) ?_ (fun i => by simp [hG_diag])
    ext i j
    simp only [transpose_apply, map_apply, Matrix.neg_apply, ← map_neg]
    have := congrFun (congrFun hG_skew i) j
    simpa only [transpose_apply, Matrix.neg_apply] using congrArg ι this
  have hK' : ι (G.pfaffian ^ 2) = ι G.det := by
    rw [map_pow, ← pfaffian_map, RingHom.map_det]
    exact hK
  have hG_id : G.pfaffian ^ 2 = G.det := IsFractionRing.injective (MvPolynomial σ ℤ) K hK'
  let ev : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun p => A p.1 p.2
  have hmapG : G.map ev = A := by
    ext i j
    simp only [map_apply, G, of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, ev]
    · simp [hdiag]
    · simp only [not_lt.2 hji.le, ↓reduceIte, hji, map_neg, ev, MvPolynomial.eval₂Hom_X']
      have := congrFun (congrFun hA j) i
      simpa only [transpose_apply, Matrix.neg_apply] using this.symm
  have hres := congrArg ev hG_id
  rw [map_pow, ← pfaffian_map, RingHom.map_det] at hres
  have hmapG' : ev.mapMatrix G = A := hmapG
  rwa [hmapG, hmapG'] at hres

/-! ### Section 4: Univariate polynomial square-root recurrence for `det(stdSkew m + X • B)` -/

/-- Univariate skew perturbation `J_{2m} + X • B` over `Polynomial R`. -/
@[expose] noncomputable def skewPerturb {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) (Polynomial R) :=
  (stdSkew (R := R) m).map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C

theorem skewPerturb_pfaffian_sq {R : Type*} [CommRing R] {m : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hB : Bᵀ = -B) (hdiag : ∀ i, B i i = 0) :
    (skewPerturb B).pfaffian ^ 2 = (skewPerturb B).det := by
  refine pfaffian_sq ?_ ?_
  · apply Matrix.ext
    intro i j
    simp only [skewPerturb, transpose_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.neg_apply]
    have h1 := congrFun (congrFun (stdSkew_transpose (R := R) m) i) j
    have h2 := congrFun (congrFun hB i) j
    simp only [transpose_apply, Matrix.neg_apply] at h1 h2
    rw [h1, h2, map_neg, map_neg]
    ring
  · intro i
    simp [skewPerturb, stdSkew_diag, hdiag]

theorem skewPerturb_pfaffian_coeff_zero {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (skewPerturb B).pfaffian.coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change Polynomial.evalRingHom (0 : R) (skewPerturb B).pfaffian = 1
  rw [← pfaffian_map (Polynomial.evalRingHom (0 : R))]
  have h0 : (skewPerturb B).map (Polynomial.evalRingHom (0 : R)) = stdSkew m := by
    ext i j
    simp [skewPerturb]
  rw [h0, pfaffian_stdSkew]

private theorem prod_linear_degree_and_coeff {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (a b : ι → R) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).natDegree ≤ s.card ∧
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff s.card =
      ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Finset.prod_insert hi]
    set P := ∏ j ∈ s, (Polynomial.C (a j) + Polynomial.X * Polynomial.C (b j))
    have hlin : (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, add_zero]; exact Polynomial.natDegree_X_le)
    refine ⟨(Polynomial.natDegree_mul_le).trans (by omega), ?_⟩
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    have hhi : P.coeff (s.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hhi, mul_zero, zero_add, ih.2]

/-- The degree-`m` coefficient of `(skewPerturb B).pfaffian` is `B.pfaffian`. -/
theorem skewPerturb_pfaffian_coeff_top {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (skewPerturb B).pfaffian.coeff m = B.pfaffian := by
  unfold pfaffian
  change (Polynomial.lcoeff R m) (∑ π ∈ orderedMatchings m, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  change (Perm.sign π • ∏ i : Fin m, skewPerturb B (π (evenIdx i)) (π (oddIdx i))).coeff m = _
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
    ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  congr 1
  have h := (prod_linear_degree_and_coeff Finset.univ
    (fun i : Fin m => stdSkew m (π (evenIdx i)) (π (oddIdx i)))
    (fun i : Fin m => B (π (evenIdx i)) (π (oddIdx i)))).2
  have hentry (r s : Fin (2 * m)) :
      skewPerturb B r s = Polynomial.C (stdSkew m r s) + Polynomial.X * Polynomial.C (B r s) := by
    simp [skewPerturb]
  simp_rw [hentry]
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- The quadratic coefficient recurrence for `Q = (skewPerturb B).pfaffian` and
`P = (skewPerturb B).det`: `2 * Q.coeff j + ∑ i ∈ Ico 1 j, Q.coeff i * Q.coeff (j - i) =
P.coeff j` for every `j ≥ 1`. -/
theorem skewPerturb_pfaffian_recurrence {R : Type*} [CommRing R] {m : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hB : Bᵀ = -B) (hdiag : ∀ i, B i i = 0)
    {j : ℕ} (hj : 1 ≤ j) :
    2 * (skewPerturb B).pfaffian.coeff j +
      ∑ i ∈ Finset.Ico 1 j, (skewPerturb B).pfaffian.coeff i *
        (skewPerturb B).pfaffian.coeff (j - i) =
      (skewPerturb B).det.coeff j := by
  set Q := (skewPerturb B).pfaffian
  have hsq : Q * Q = (skewPerturb B).det := by
    rw [← sq]; exact skewPerturb_pfaffian_sq hB hdiag
  rw [← hsq, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Q.coeff a * Q.coeff b) j]
  have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  rw [Finset.sum_range_succ, Nat.sub_self]
  conv_rhs => rw [← hj1, Finset.sum_range_succ']
  rw [Nat.sub_zero]
  have h0 : Q.coeff 0 = 1 := skewPerturb_pfaffian_coeff_zero B
  have hsub : ∑ x ∈ Finset.range (j - 1), Q.coeff (x + 1) * Q.coeff (j - (x + 1)) =
      ∑ i ∈ Finset.Ico 1 j, Q.coeff i * Q.coeff (j - i) := by
    refine Finset.sum_bij (fun x _ => x + 1) (fun x hx => Finset.mem_Ico.2 ⟨by omega, by
      have := Finset.mem_range.1 hx; omega⟩)
      (fun a _ b _ h => by omega)
      (fun i hi => ⟨i - 1, Finset.mem_range.2 (by have := Finset.mem_Ico.1 hi; omega), by
        have := Finset.mem_Ico.1 hi; omega⟩)
      (fun _ _ => rfl)
  rw [hj1, hsub, h0, one_mul, mul_one]
  ring

end Matrix
