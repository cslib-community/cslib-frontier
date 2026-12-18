/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Walsh–Hadamard matrices and the Boolean Fourier transform

Connects the `2 ^ n × 2 ^ n` Sylvester–Hadamard matrix `Matrix.sylvesterHadamard R n` to the
Boolean Fourier transform under the least-significant-bit indexing `BitString.equivFin n`
[O'Donnell, Exercise 1.12][ODonnell2014]:

* **Block recurrence** (`BitString.sylvesterHadamard_succ_lt_lt`,
  `BitString.sylvesterHadamard_succ_lt_ge`, `BitString.sylvesterHadamard_succ_ge_lt`,
  `BitString.sylvesterHadamard_succ_ge_ge`): verifies O'Donnell's inductive block definition
  `H₁ = [1]`, `H_{2^(n+1)} = [[H_{2^n}, H_{2^n}], [H_{2^n}, -H_{2^n}]]`.
* **Entry formula** (`BitString.sylvesterHadamard_apply_equivFin`, Exercise 1.12(a)):
  under the LSB binary identification `BitString.equivFin n`, the `(γ, x)` entry of
  `sylvesterHadamard R n` is the parity character `χ_γ(x) = (-1)^{γ · x}`.
* **Matrix–vector Fourier transform** (`BitString.inv_two_pow_mul_sylvesterHadamard_mulVec`,
  Exercise 1.12(b)): `2⁻ⁿ (H_{2^n} f)_γ = f̂(γ)`.
* **Fourier involution** (`BitString.fourierCoeff_fourierCoeff`, Exercise 1.12(d)): for any finite
  coordinate type `ι`, applying the Fourier transform twice scales `f` by `2⁻ⁿ`.

The fast Walsh–Hadamard transform (Exercise 1.12(c)) in `n * 2 ^ n` additions and subtractions
lives in `CslibFrontier.Algorithms.Lean.Query.Arith.FWHT`.

## Main results

* `Cslib.BitString.sylvesterHadamard_succ_lt_lt`, `.sylvesterHadamard_succ_lt_ge`,
  `.sylvesterHadamard_succ_ge_lt`, `.sylvesterHadamard_succ_ge_ge`: inductive block recurrence.
* `Cslib.BitString.sylvesterHadamard_apply_equivFin`: `(H_{2^n})_{γ, x} = χ_γ(x)`.
* `Cslib.BitString.inv_two_pow_mul_sylvesterHadamard_mulVec`: `2⁻ⁿ H_{2^n} f = f̂`.
* `Cslib.BitString.fourierCoeff_fourierCoeff`: `(f̂)^ = 2⁻ⁿ f`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Matrix
open scoped BigOperators

/-! ### Inductive block recurrence of `Matrix.sylvesterHadamard` -/

section BlockRecurrence

variable {R : Type*} [CommRing R]

private theorem testBit_add_two_pow {n k : ℕ} (t : ℕ) (ht : t < n) :
    (k + 2 ^ n).testBit t = k.testBit t := by
  have hpow : 2 ^ n = 2 ^ (n - t - 1) * 2 * 2 ^ t := by
    rw [mul_assoc, ← pow_succ', ← pow_add]
    congr 1
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
    Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ t), Nat.add_mul_mod_self_right]

/-- Top-left block of `H_{2^(n+1)}` is `H_{2^n}`. -/
theorem sylvesterHadamard_succ_lt_lt (n : ℕ) (i j : Fin (2 ^ n)) :
    sylvesterHadamard R (n + 1)
      ⟨i.val, by rw [Nat.pow_succ]; omega⟩ ⟨j.val, by rw [Nat.pow_succ]; omega⟩ =
      sylvesterHadamard R n i j := by
  simp only [sylvesterHadamard_apply, prod_range_succ, Nat.testBit_lt_two_pow i.isLt,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one]

/-- Top-right block of `H_{2^(n+1)}` is `H_{2^n}`. -/
theorem sylvesterHadamard_succ_lt_ge (n : ℕ) (i j : Fin (2 ^ n)) :
    sylvesterHadamard R (n + 1)
      ⟨i.val, by rw [Nat.pow_succ]; omega⟩ ⟨j.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩ =
      sylvesterHadamard R n i j := by
  simp only [sylvesterHadamard_apply, prod_range_succ, Nat.testBit_lt_two_pow i.isLt,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one]
  refine prod_congr rfl fun t ht => ?_
  rw [testBit_add_two_pow t (mem_range.mp ht)]

/-- Bottom-left block of `H_{2^(n+1)}` is `H_{2^n}`. -/
theorem sylvesterHadamard_succ_ge_lt (n : ℕ) (i j : Fin (2 ^ n)) :
    sylvesterHadamard R (n + 1)
      ⟨i.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩ ⟨j.val, by rw [Nat.pow_succ]; omega⟩ =
      sylvesterHadamard R n i j := by
  simp only [sylvesterHadamard_apply, prod_range_succ, Nat.testBit_lt_two_pow j.isLt,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one]
  refine prod_congr rfl fun t ht => ?_
  rw [testBit_add_two_pow t (mem_range.mp ht)]

/-- Bottom-right block of `H_{2^(n+1)}` is `-H_{2^n}`. -/
theorem sylvesterHadamard_succ_ge_ge (n : ℕ) (i j : Fin (2 ^ n)) :
    sylvesterHadamard R (n + 1)
      ⟨i.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩ ⟨j.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩ =
      -sylvesterHadamard R n i j := by
  have hi_bit : (i.val + 2 ^ n).testBit n = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (i.val + 2 ^ n) / 2 ^ n = 1 := by
      rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt i.isLt, zero_add]
    simp [hdiv]
  have hj_bit : (j.val + 2 ^ n).testBit n = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (j.val + 2 ^ n) / 2 ^ n = 1 := by
      rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt j.isLt, zero_add]
    simp [hdiv]
  simp only [sylvesterHadamard_apply, prod_range_succ, hi_bit, hj_bit, Bool.and_self, ↓reduceIte,
    mul_neg_one]
  congr 1
  refine prod_congr rfl fun t ht => ?_
  rw [testBit_add_two_pow t (mem_range.mp ht),
    testBit_add_two_pow t (mem_range.mp ht)]

end BlockRecurrence

/-! ### Entries, matrix–vector Fourier transform, and involution (Exercise 1.12(a, b, d)) -/

/-- **Entry formula for Walsh–Hadamard matrices** [O'Donnell, Exercise 1.12(a)][ODonnell2014]:
under the LSB binary indexing `BitString.equivFin n`, the `(γ, x)` entry of
`Matrix.sylvesterHadamard R n` is the parity character `χ_{supp γ}(x) = (-1)^{γ · x}`. -/
theorem sylvesterHadamard_apply_equivFin (R : Type*) [CommRing R] (n : ℕ)
    (γ x : BitString n) :
    sylvesterHadamard R n (equivFin n γ) (equivFin n x) =
      chi R (univ.filter fun t : Fin n => γ t = true) x := by
  rw [sylvesterHadamard_apply, chi_eq_prod_univ, ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun t _ => ?_
  rw [testBit_equivFin γ t, testBit_equivFin x t]
  cases hγ : γ t <;> cases x t <;> simp [hγ]

/-- **Matrix–vector form of the Boolean Fourier transform**
[O'Donnell, Exercise 1.12(b)][ODonnell2014]: multiplying the column vector `f` by
`2⁻ⁿ H_{2^n}` produces the vector of Fourier coefficients `f̂`. -/
theorem inv_two_pow_mul_sylvesterHadamard_mulVec (n : ℕ) (f : BitString n → ℝ) (γ : BitString n) :
    ((2 : ℝ)⁻¹ ^ n • (sylvesterHadamard ℝ n *ᵥ (f ∘ (equivFin n).symm))) (equivFin n γ) =
      fourierCoeff f (univ.filter fun t : Fin n => γ t = true) := by
  rw [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, fourierCoeff_eq_sum, Fintype.card_fin,
    div_eq_inv_mul, inv_pow]
  congr 1
  rw [← (equivFin n).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply, sylvesterHadamard_apply_equivFin,
    mul_comm]

/-- **Involution property of the Boolean Fourier transform**
[O'Donnell, Exercise 1.12(d)][ODonnell2014]: identifying subsets of `ι` with their indicator
strings, taking the Fourier transform twice returns `2⁻ⁿ f`. -/
theorem fourierCoeff_fourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x : ι → Bool => fourierCoeff f (univ.filter fun i => x i = true)) S =
      (2 : ℝ)⁻¹ ^ Fintype.card ι * f (fun i => decide (i ∈ S)) := by
  let e : (ι → Bool) ≃ Finset ι :=
    { toFun := fun x => univ.filter fun i => x i = true
      invFun := fun T i => decide (i ∈ T)
      left_inv := fun x => funext fun i => by simp
      right_inv := fun T => by ext i; simp }
  rw [fourierCoeff_eq_sum, div_eq_inv_mul, inv_pow]
  congr 1
  have hchi (x : ι → Bool) :
      chi ℝ S x = chi ℝ (e x) (fun i => decide (i ∈ S)) := by
    rw [chi_eq_prod_univ, chi_eq_prod_univ]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> cases hx : x i <;> simp [e, hi, hx]
  calc ∑ x : ι → Bool, fourierCoeff f (e x) * chi ℝ S x
      = ∑ x : ι → Bool, fourierCoeff f (e x) * chi ℝ (e x) (fun i => decide (i ∈ S)) :=
        sum_congr rfl fun x _ => by rw [hchi x]
    _ = ∑ T : Finset ι, fourierCoeff f T * chi ℝ T (fun i => decide (i ∈ S)) :=
        e.sum_comp fun T => fourierCoeff f T * chi ℝ T (fun i => decide (i ∈ S))
    _ = f (fun i => decide (i ∈ S)) := sum_fourierCoeff_mul_chi f _

end Cslib.BitString
