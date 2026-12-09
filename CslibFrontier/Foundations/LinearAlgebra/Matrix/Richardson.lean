/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CoinStep
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PowPerturbation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preconditioned Richardson iteration and layered Neumann-series error reduction

Given a square matrix `A` and an approximate inverse (preconditioner) `B`, the `k`-th
*preconditioned Richardson iterate* is the truncated Neumann expansion
`richardsonRight A B k = B * ∑ j < k, (1 - A * B) ^ j`, which equals the left-preconditioned form
`richardsonLeft A B k = (∑ j < k, (1 - B * A) ^ j) * B` over any ring
(`Matrix.richardsonRight_eq_left`). Its exact residual satisfies
`1 - A * richardsonRight A B k = (1 - A * B) ^ k` (`Matrix.one_sub_mul_richardsonRight`), so
whenever `A` is invertible, `A⁻¹ - richardsonRight A B k = A⁻¹ * (1 - A * B) ^ k` and
`A⁻¹ - richardsonLeft A B k = (1 - B * A) ^ k * A⁻¹` (`Matrix.inv_sub_richardsonRight`,
`Matrix.inv_sub_richardsonLeft`).

In explicit row-sum (`∞`-operator) norm, a residual bound `∀ i, ∑ j, |(1 - A * B) i j| ≤ η`
contracts geometrically to `C * η ^ k` when every row of `A⁻¹` has absolute sum at most `C`
(`Matrix.sum_abs_inv_sub_richardson_le`). For a nonnegative substochastic nilpotent matrix `M`
(`M ^ N = 0`), `(1 - M)⁻¹ = ∑ t < N, M ^ t` has every row sum at most `N`
(`Matrix.sum_abs_inv_one_sub_le`), giving `‖(1 - M)⁻¹ - R_k‖_∞ ≤ N * η ^ k`
(`Matrix.sum_abs_inv_one_sub_sub_richardson_le`).

For a layered substochastic transition sequence `M : Fin L → Matrix S S ℝ` on `Fin (L + 1) × S`
(`Matrix.layeredStepMatrix`), the inverse `(1 - layeredStepMatrix M)⁻¹` has `(a, b)`-block equal
to the ordered product `intervalProd M a b = M_a * … * M_{b - 1}` for `a ≤ b`
(`Matrix.inv_one_sub_layeredStepMatrix`). Any block-upper-triangular preconditioner `B` with
identity diagonal blocks and blockwise `∞`-norm error at most `ε₀` has strictly
block-upper-triangular residuals bounded in `∞`-norm by `2 * L * ε₀`
(`Matrix.sum_abs_leftResidual_layered_le`), and the left-preconditioned factorization removes the
ambient `(L + 1)` factor on every individual block:
`∑ t, |intervalProd M a b s t - R_k (a, s) (b, t)| ≤ (2 * L * ε₀) ^ k`
(`Matrix.sum_abs_intervalProd_sub_richardson_le`). Expanding the `(0, L)`-block over strictly
increasing cutpoint tuples `CutTuple L j` (`Matrix.richardsonRight_layered_zero_last_eq_sum`)
drives the weighted pseudorandom generator error-reduction construction of
[ChattopadhyayLiao2020], [Hoza2021], and [Hoza2022].

Cross-reference: `CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.HittingSet`
defines a specialized real-matrix right-only Richardson iterate (`richardsonApprox`) and a
`Finset.sup'` row-`ℓ₁` norm (`matrixRowL1Norm`, requiring `[Nonempty ι]`) coupled to Cheng–Hoza
local consistency. This foundational module works over an arbitrary `Ring` with both right- and
left-preconditioned iterates, avoids `[Nonempty ι]` via explicit universal row-sum hypotheses, and
develops the layered block-upper-triangular cutpoint expansion needed for weighted PRGs.

## Main definitions

* `Matrix.richardsonRight`, `Matrix.richardsonLeft`: right- and left-preconditioned Richardson
  iterates.
* `Matrix.layeredStepMatrix`, `Matrix.intervalProd`, `Matrix.blockUpperMatrix`: layered
  transition matrices, interval transition products, and block-upper-triangular preconditioners.
* `Matrix.CutTuple`, `Matrix.cutBlockProd`: strictly increasing cutpoint tuples and ordered
  residual block products.

## Main results

* `Matrix.richardsonRight_eq_left`, `Matrix.one_sub_mul_richardsonRight`,
  `Matrix.inv_sub_richardsonRight`, `Matrix.inv_sub_richardsonLeft`: exact ring-level Richardson
  identities.
* `Matrix.sum_abs_inv_sub_richardson_le`, `Matrix.sum_abs_inv_one_sub_sub_richardson_le`:
  geometric `∞`-norm error contraction for general invertible and nilpotent substochastic systems.
* `Matrix.inv_one_sub_layeredStepMatrix`: exact block inversion of a layered transition matrix.
* `Matrix.sum_abs_intervalProd_sub_richardson_le`: sharp `(2 * L * ε₀) ^ k` block-by-block
  contraction without an extra `L + 1` factor.
* `Matrix.richardsonRight_layered_zero_last_eq_sum`, `Matrix.card_cutTuple`: exact cutpoint-tuple
  expansion of the `(0, L)`-block and its binomial count `L.choose j`.

## References

* [E. Chattopadhyay and J.-J. Liao, *Optimal Error Pseudodistributions for Read-Once Branching
  Programs*][ChattopadhyayLiao2020]
* [W. M. Hoza, *Better Pseudodistributions and Derandomization for Space-Bounded
  Computation*][Hoza2021]
* [W. M. Hoza, *Recent Progress on Derandomizing Space-Bounded Computation*][Hoza2022]
-/

public section

namespace Matrix

open Finset

/-! ### Exact algebraic Richardson identities -/

section Algebraic

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- The `k`-th right-preconditioned Richardson iterate `B * ∑ j < k, (1 - A * B) ^ j`. -/
@[expose] def richardsonRight (A B : Matrix ι ι R) (k : ℕ) : Matrix ι ι R :=
  B * ∑ j ∈ range k, (1 - A * B) ^ j

/-- The `k`-th left-preconditioned Richardson iterate `(∑ j < k, (1 - B * A) ^ j) * B`. -/
@[expose] def richardsonLeft (A B : Matrix ι ι R) (k : ℕ) : Matrix ι ι R :=
  (∑ j ∈ range k, (1 - B * A) ^ j) * B

@[simp] theorem richardsonRight_zero (A B : Matrix ι ι R) :
    richardsonRight A B 0 = 0 := by
  simp only [richardsonRight, range_zero, sum_empty, mul_zero]

@[simp] theorem richardsonLeft_zero (A B : Matrix ι ι R) :
    richardsonLeft A B 0 = 0 := by
  simp only [richardsonLeft, range_zero, sum_empty, zero_mul]

/-- Intertwining of left and right residuals across `B`. -/
theorem mul_one_sub_mul_pow (A B : Matrix ι ι R) (j : ℕ) :
    B * (1 - A * B) ^ j = (1 - B * A) ^ j * B := by
  induction j with
  | zero => simp only [pow_zero, mul_one, one_mul]
  | succ j ih =>
    calc B * (1 - A * B) ^ (j + 1)
        = (B * (1 - A * B) ^ j) * (1 - A * B) := by rw [pow_succ, Matrix.mul_assoc]
      _ = ((1 - B * A) ^ j * B) * (1 - A * B) := by rw [ih]
      _ = (1 - B * A) ^ j * (B * (1 - A * B)) := by rw [Matrix.mul_assoc]
      _ = (1 - B * A) ^ j * ((1 - B * A) * B) := by
          rw [mul_sub, mul_one, sub_mul, one_mul, Matrix.mul_assoc]
      _ = (1 - B * A) ^ (j + 1) * B := by rw [← Matrix.mul_assoc, ← pow_succ]

/-- The right- and left-preconditioned Richardson iterates are identically equal. -/
theorem richardsonRight_eq_left (A B : Matrix ι ι R) (k : ℕ) :
    richardsonRight A B k = richardsonLeft A B k := by
  simp only [richardsonRight, richardsonLeft, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_one_sub_mul_pow A B j

/-- Additive recurrence for the right Richardson iterate. -/
theorem richardsonRight_succ (A B : Matrix ι ι R) (k : ℕ) :
    richardsonRight A B (k + 1) = richardsonRight A B k + B * (1 - A * B) ^ k := by
  simp only [richardsonRight, sum_range_succ, mul_add]

/-- Iterative fixed-point step `R_{k+1} = B + R_k * (1 - A * B)`. -/
theorem richardsonRight_succ_eq_add_mul (A B : Matrix ι ι R) (k : ℕ) :
    richardsonRight A B (k + 1) = B + richardsonRight A B k * (1 - A * B) := by
  simp only [richardsonRight, sum_range_succ', pow_zero, mul_add, mul_one, Matrix.mul_assoc]
  rw [add_comm, Finset.sum_mul]
  simp only [pow_succ]

/-- **Exact right residual identity**: `1 - A * R_k = (1 - A * B) ^ k`. -/
theorem one_sub_mul_richardsonRight (A B : Matrix ι ι R) (k : ℕ) :
    1 - A * richardsonRight A B k = (1 - A * B) ^ k := by
  induction k with
  | zero => simp only [richardsonRight_zero, mul_zero, sub_zero, pow_zero]
  | succ k ih =>
    calc 1 - A * richardsonRight A B (k + 1)
        = (1 - A * richardsonRight A B k) - (A * B) * (1 - A * B) ^ k := by
          rw [richardsonRight_succ, mul_add, ← Matrix.mul_assoc, sub_add_eq_sub_sub]
      _ = (1 - A * B) ^ k - (A * B) * (1 - A * B) ^ k := by rw [ih]
      _ = (1 - A * B) * (1 - A * B) ^ k := by rw [sub_mul, one_mul]
      _ = (1 - A * B) ^ (k + 1) := by rw [pow_succ']

/-- **Exact left residual identity**: `1 - L_k * A = (1 - B * A) ^ k`. -/
theorem one_sub_richardsonLeft_mul (A B : Matrix ι ι R) (k : ℕ) :
    1 - richardsonLeft A B k * A = (1 - B * A) ^ k := by
  induction k with
  | zero => simp only [richardsonLeft_zero, zero_mul, sub_zero, pow_zero]
  | succ k ih =>
    have hsucc : richardsonLeft A B (k + 1) = richardsonLeft A B k + (1 - B * A) ^ k * B := by
      simp only [richardsonLeft, sum_range_succ, add_mul]
    calc 1 - richardsonLeft A B (k + 1) * A
        = (1 - richardsonLeft A B k * A) - (1 - B * A) ^ k * (B * A) := by
          rw [hsucc, add_mul, Matrix.mul_assoc, sub_add_eq_sub_sub]
      _ = (1 - B * A) ^ k - (1 - B * A) ^ k * (B * A) := by rw [ih]
      _ = (1 - B * A) ^ k * (1 - B * A) := by rw [mul_sub, mul_one]
      _ = (1 - B * A) ^ (k + 1) := by rw [pow_succ]

/-- Exact error formula given any left inverse `Ainv` of `A`:
`Ainv - R_k = Ainv * (1 - A * B) ^ k`. -/
theorem leftInv_sub_richardsonRight {A Ainv : Matrix ι ι R} (hinv : Ainv * A = 1)
    (B : Matrix ι ι R) (k : ℕ) :
    Ainv - richardsonRight A B k = Ainv * (1 - A * B) ^ k := by
  rw [← one_sub_mul_richardsonRight A B k, mul_sub, mul_one, ← Matrix.mul_assoc, hinv, one_mul]

/-- Exact error formula given any right inverse `Ainv` of `A`:
`Ainv - L_k = (1 - B * A) ^ k * Ainv`. -/
theorem rightInv_sub_richardsonLeft {A Ainv : Matrix ι ι R} (hinv : A * Ainv = 1)
    (B : Matrix ι ι R) (k : ℕ) :
    Ainv - richardsonLeft A B k = (1 - B * A) ^ k * Ainv := by
  rw [← one_sub_richardsonLeft_mul A B k, sub_mul, one_mul, Matrix.mul_assoc, hinv, mul_one]

end Algebraic

section CommRingInv

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Exact inverse error (right form)** for a nonsingular matrix `A`:
`A⁻¹ - richardsonRight A B k = A⁻¹ * (1 - A * B) ^ k`. -/
theorem inv_sub_richardsonRight {A : Matrix ι ι R} (hA : IsUnit A.det) (B : Matrix ι ι R) (k : ℕ) :
    A⁻¹ - richardsonRight A B k = A⁻¹ * (1 - A * B) ^ k :=
  leftInv_sub_richardsonRight (nonsing_inv_mul A hA) B k

/-- **Exact inverse error (left form)** for a nonsingular matrix `A`:
`A⁻¹ - richardsonLeft A B k = (1 - B * A) ^ k * A⁻¹`. -/
theorem inv_sub_richardsonLeft {A : Matrix ι ι R} (hA : IsUnit A.det) (B : Matrix ι ι R) (k : ℕ) :
    A⁻¹ - richardsonLeft A B k = (1 - B * A) ^ k * A⁻¹ :=
  rightInv_sub_richardsonLeft (mul_nonsing_inv A hA) B k

/-- If `M ^ N = 0`, then `1 - M` has determinant a unit (hence `1 - M` is invertible). -/
theorem isUnit_det_one_sub_of_pow_eq_zero {M : Matrix ι ι R} {N : ℕ} (hM : M ^ N = 0) :
    IsUnit (1 - M).det := by
  have hmul : (1 - M) * (∑ t ∈ range N, M ^ t) = 1 := by
    rw [mul_neg_geom_sum, hM, sub_zero]
  have hdet : (1 - M).det * (∑ t ∈ range N, M ^ t).det = 1 := by
    rw [← det_mul, hmul, det_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

end CommRingInv

/-! ### Explicit `∞`-operator-norm (row-sum) contraction -/

section RowNorm

/-- Submultiplicativity of the row-`ℓ₁` (`∞`-operator) matrix norm. -/
theorem sum_abs_mul_le {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    {X : Matrix ι κ ℝ} {Y : Matrix κ μ ℝ} {c₁ c₂ : ℝ}
    (hc₂ : 0 ≤ c₂) (hX : ∀ i, ∑ k, |X i k| ≤ c₁) (hY : ∀ k, ∑ j, |Y k j| ≤ c₂) (i : ι) :
    ∑ j, |(X * Y) i j| ≤ c₁ * c₂ := by
  calc ∑ j, |(X * Y) i j|
      = ∑ j, |∑ k, X i k * Y k j| := rfl
    _ ≤ ∑ j, ∑ k, |X i k * Y k j| := Finset.sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
    _ = ∑ k, ∑ j, |X i k| * |Y k j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ = ∑ k, |X i k| * ∑ j, |Y k j| :=
        Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
    _ ≤ ∑ k, |X i k| * c₂ :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hY k) (abs_nonneg _)
    _ = (∑ k, |X i k|) * c₂ := (Finset.sum_mul ..).symm
    _ ≤ c₁ * c₂ := mul_le_mul_of_nonneg_right (hX i) hc₂

/-- Applying a matrix with row-`ℓ₁` norm at most `δ` to a vector in `[-1, 1]` yields entries of
magnitude at most `δ`. -/
theorem abs_mulVec_le_of_sum_abs_le {ι κ : Type*} [Fintype κ]
    {X : Matrix ι κ ℝ} {v : κ → ℝ} {δ : ℝ}
    (hX : ∀ i, ∑ j, |X i j| ≤ δ) (hv : ∀ j, |v j| ≤ 1) (i : ι) :
    |(X *ᵥ v) i| ≤ δ := by
  calc |(X *ᵥ v) i|
      = |∑ j, X i j * v j| := rfl
    _ ≤ ∑ j, |X i j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |X i j| := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hv j)
    _ ≤ δ := hX i

variable {ι : Type*} [Fintype ι]

/-- Power contraction in the row-`ℓ₁` (`∞`-operator) norm: `‖E ^ k‖_∞ ≤ η ^ k`. -/
theorem sum_abs_pow_le [DecidableEq ι] {E : Matrix ι ι ℝ} {η : ℝ}
    (hE : ∀ i, ∑ j, |E i j| ≤ η) (k : ℕ) (i : ι) :
    ∑ j, |(E ^ k) i j| ≤ η ^ k := by
  have hη : 0 ≤ η := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hE i)
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, abs_one, le_refl]
    · intro j _ hji
      simp only [ite_eq_right (Ne.symm hji), abs_zero]
    · intro hi; exact absurd (mem_univ i) hi
  | succ k ih =>
    rw [pow_succ']
    simpa only [pow_succ'] using sum_abs_mul_le (pow_nonneg hη k) hE ih i

/-- **General preconditioned Richardson `∞`-norm contraction**: if `A` is invertible with
`‖A⁻¹‖_∞ ≤ C` and preconditioner `B` satisfies `‖1 - A * B‖_∞ ≤ η`, then
`‖A⁻¹ - richardsonRight A B k‖_∞ ≤ C * η ^ k`. -/
theorem sum_abs_inv_sub_richardson_le [DecidableEq ι] {A B : Matrix ι ι ℝ} {C η : ℝ}
    (hA : IsUnit A.det)
    (hInv : ∀ i, ∑ j, |A⁻¹ i j| ≤ C)
    (hRes : ∀ i, ∑ j, |(1 - A * B) i j| ≤ η) (k : ℕ) (i : ι) :
    ∑ j, |(A⁻¹ - richardsonRight A B k) i j| ≤ C * η ^ k := by
  have hη : 0 ≤ η := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hRes i)
  rw [inv_sub_richardsonRight hA B k]
  exact sum_abs_mul_le (pow_nonneg hη k) hInv (sum_abs_pow_le hRes k) i

/-- **Neumann-series `∞`-norm bound for nilpotent substochastic matrices**: if `M` is entrywise
nonnegative with row sums at most `1` and `M ^ N = 0`, then every row of `(1 - M)⁻¹` has absolute
sum at most `N`. -/
theorem sum_abs_inv_one_sub_le [DecidableEq ι] {M : Matrix ι ι ℝ} {N : ℕ}
    (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i, ∑ j, M i j ≤ 1) (hN : M ^ N = 0) (i : ι) :
    ∑ j, |(1 - M)⁻¹ i j| ≤ N := by
  rw [inv_one_sub_eq_sum_pow hN]
  calc ∑ j, |(∑ t ∈ range N, M ^ t) i j|
      = ∑ j, |∑ t ∈ range N, (M ^ t) i j| := by simp only [Matrix.sum_apply]
    _ ≤ ∑ j, ∑ t ∈ range N, |(M ^ t) i j| :=
        Finset.sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ range N, ∑ j, |(M ^ t) i j| := Finset.sum_comm
    _ ≤ ∑ _t ∈ range N, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
        calc ∑ j, |(M ^ t) i j|
            = ∑ j, (M ^ t) i j :=
              Finset.sum_congr rfl fun j _ => abs_of_nonneg (pow_apply_nonneg h0 t i j)
          _ ≤ 1 := sum_pow_apply_le_one h0 h1 t i
    _ = N := by simp only [Finset.sum_const, card_range, nsmul_eq_mul, mul_one]

/-- **Preconditioned Richardson contraction on nilpotent substochastic systems**: for nonnegative
substochastic `M` with `M ^ N = 0` and any preconditioner `B` with `‖1 - (1 - M) * B‖_∞ ≤ η`,
every row of `(1 - M)⁻¹ - richardsonRight (1 - M) B k` has absolute sum at most `N * η ^ k`. -/
theorem sum_abs_inv_one_sub_sub_richardson_le [DecidableEq ι] {M B : Matrix ι ι ℝ} {N : ℕ}
    {η : ℝ} (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i, ∑ j, M i j ≤ 1) (hN : M ^ N = 0)
    (hRes : ∀ i, ∑ j, |(1 - (1 - M) * B) i j| ≤ η) (k : ℕ) (i : ι) :
    ∑ j, |((1 - M)⁻¹ - richardsonRight (1 - M) B k) i j| ≤ N * η ^ k :=
  sum_abs_inv_sub_richardson_le (isUnit_det_one_sub_of_pow_eq_zero hN)
    (sum_abs_inv_one_sub_le h0 h1 hN) hRes k i

end RowNorm

/-! ### Layered block-upper-triangular transition systems -/

section Layered

variable {S R : Type*}

/-- The strictly block-upper-triangular layered transition matrix on `Fin (L + 1) × S` associated
with a sequence of `L` step matrices `M : Fin L → Matrix S S R`: layer `a` transitions to layer
`a + 1` via `M a`, and the terminal layer `L` has zero rows. -/
@[expose] def layeredStepMatrix [Zero R] {L : ℕ} (M : Fin L → Matrix S S R) :
    Matrix (Fin (L + 1) × S) (Fin (L + 1) × S) R :=
  fun p q =>
    if h : p.1.val < L ∧ p.1.val + 1 = q.1.val then
      M ⟨p.1.val, h.1⟩ p.2 q.2
    else 0

/-- The ordered transition product `M_a * M_{a + 1} * … * M_{b - 1}` on `[a, b)`, defined by
recursion on `b`: it equals `1` whenever `b ≤ a`. -/
@[expose] def intervalProd [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) (a : ℕ) : ℕ → Matrix S S R
  | 0 => 1
  | b + 1 =>
    if h : a ≤ b ∧ b < L then
      intervalProd M a b * M ⟨b, h.2⟩
    else 1

@[simp] theorem intervalProd_self [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) (a : ℕ) :
    intervalProd M a a = 1 := by
  cases a with
  | zero => rfl
  | succ a =>
    have hnot : ¬ (a + 1 ≤ a) := by omega
    simp only [intervalProd, hnot, false_and, ↓reduceDIte]

theorem intervalProd_of_le [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) {a b : ℕ} (h : b ≤ a) :
    intervalProd M a b = 1 := by
  cases b with
  | zero => rfl
  | succ b =>
    have hnot : ¬ a ≤ b := by omega
    simp only [intervalProd, hnot, false_and, ↓reduceDIte]

theorem intervalProd_succ_right [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) {a b : ℕ} (hab : a ≤ b) (hb : b < L) :
    intervalProd M a (b + 1) = intervalProd M a b * M ⟨b, hb⟩ := by
  simp only [intervalProd, hab, hb, and_self, ↓reduceDIte]

/-- Associativity of ordered interval products: `intervalProd M a b * intervalProd M b c =
intervalProd M a c` for `a ≤ b ≤ c ≤ L`. -/
theorem intervalProd_mul [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ L) :
    intervalProd M a b * intervalProd M b c = intervalProd M a c := by
  induction c with
  | zero =>
    obtain rfl : b = 0 := Nat.eq_zero_of_le_zero hbc
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    simp only [intervalProd_self, mul_one]
  | succ c ih =>
    rcases Nat.eq_or_lt_of_le hbc with rfl | hlt
    · simp only [intervalProd_self, mul_one]
    · have hbc' : b ≤ c := Nat.lt_succ_iff.mp hlt
      have hac' : a ≤ c := hab.trans hbc'
      have hc' : c < L := Nat.lt_of_succ_le hc
      rw [intervalProd_succ_right M hbc' hc', intervalProd_succ_right M hac' hc',
        ← Matrix.mul_assoc, ih hbc' hc'.le]

theorem intervalProd_succ_left [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) {a b : ℕ} (hab : a < b) (hb : b ≤ L) :
    intervalProd M a b = M ⟨a, hab.trans_le hb⟩ * intervalProd M (a + 1) b := by
  have h1 : intervalProd M a (a + 1) = M ⟨a, hab.trans_le hb⟩ := by
    rw [intervalProd_succ_right M le_rfl (hab.trans_le hb), intervalProd_self, one_mul]
  rw [← h1]
  exact (intervalProd_mul M (Nat.le_succ a) hab hb).symm

/-- Powers of `layeredStepMatrix M` shift layers forward by exactly `k` and evaluate the
corresponding `k`-step ordered matrix product. -/
theorem layeredStepMatrix_pow_apply [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) (k : ℕ) (p q : Fin (L + 1) × S) :
    (layeredStepMatrix M ^ k) p q =
      if p.1.val + k = q.1.val then intervalProd M p.1.val q.1.val p.2 q.2 else 0 := by
  induction k generalizing q with
  | zero =>
    rcases p with ⟨a, s⟩
    rcases q with ⟨b, t⟩
    simp only [pow_zero, Nat.add_zero, Matrix.one_apply, Prod.mk.injEq]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, true_and, intervalProd_self, Matrix.one_apply]
    · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      simp only [hab, false_and, ↓reduceIte, hne]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hq : p.1.val + (k + 1) = q.1.val
    · rw [ite_eq_left hq]
      have hmidLt : p.1.val + k < L := by
        have := q.1.isLt; omega
      let c : Fin (L + 1) := ⟨p.1.val + k, by omega⟩
      have hcval : c.val = p.1.val + k := rfl
      rw [Finset.sum_eq_single c]
      · have hEq : intervalProd M p.1.val q.1.val =
            intervalProd M p.1.val c.val * M ⟨c.val, hmidLt⟩ := by
          rw [show q.1.val = c.val + 1 by omega]
          exact intervalProd_succ_right M (by omega) hmidLt
        rw [hEq, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [ih (c, u), ite_eq_left hcval.symm]
        have hcond : c.val < L ∧ c.val + 1 = q.1.val := ⟨hmidLt, by omega⟩
        simp only [layeredStepMatrix, dite_eq_left hcond]
      · intro r _ hrc
        refine Finset.sum_eq_zero fun u _ => ?_
        have hne : p.1.val + k ≠ r.val := fun h => hrc (Fin.ext h.symm)
        rw [ih (r, u), ite_eq_right hne, zero_mul]
      · intro hc; exact absurd (mem_univ c) hc
    · rw [ite_eq_right hq]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun u _ => ?_
      by_cases hr : p.1.val + k = r.val
      · have hnot : ¬ (r.val < L ∧ r.val + 1 = q.1.val) := by omega
        simp only [layeredStepMatrix, dite_eq_right hnot, mul_zero]
      · rw [ih (r, u), ite_eq_right hr, zero_mul]

/-- A layered transition matrix of length `L` is nilpotent of index at most `L + 1`. -/
theorem layeredStepMatrix_pow_eq_zero [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) :
    layeredStepMatrix M ^ (L + 1) = 0 := by
  ext p q
  rw [layeredStepMatrix_pow_apply, Matrix.zero_apply]
  exact ite_eq_right (by have := q.1.isLt; omega)

/-- **Exact block inverse of a layered transition matrix**:
`((1 - layeredStepMatrix M)⁻¹) (a, s) (b, t) = intervalProd M a b s t` for `a ≤ b`, and `0`
for `b < a`. -/
theorem inv_one_sub_layeredStepMatrix [Fintype S] [DecidableEq S] [CommRing R] {L : ℕ}
    (M : Fin L → Matrix S S R) (p q : Fin (L + 1) × S) :
    (1 - layeredStepMatrix M)⁻¹ p q =
      if p.1.val ≤ q.1.val then intervalProd M p.1.val q.1.val p.2 q.2 else 0 := by
  rw [inv_one_sub_eq_sum_pow (layeredStepMatrix_pow_eq_zero M), Matrix.sum_apply]
  by_cases hpq : p.1.val ≤ q.1.val
  · rw [ite_eq_left hpq]
    have hk : q.1.val - p.1.val ∈ range (L + 1) := by
      rw [mem_range]; have := q.1.isLt; omega
    rw [Finset.sum_eq_single (q.1.val - p.1.val)]
    · rw [layeredStepMatrix_pow_apply, ite_eq_left (by omega)]
    · intro k _ hne
      rw [layeredStepMatrix_pow_apply, ite_eq_right (by omega)]
    · intro hmem; exact absurd hk hmem
  · rw [ite_eq_right hpq]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [layeredStepMatrix_pow_apply, ite_eq_right (by omega)]

/-- A block-upper-triangular matrix on `Fin (L + 1) × S` with identity blocks on the diagonal
(`a = b`), supplied blocks `P a b` for `a < b`, and zero below the diagonal (`b < a`). -/
@[expose] def blockUpperMatrix [DecidableEq S] [Zero R] [One R] {L : ℕ}
    (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R) :
    Matrix (Fin (L + 1) × S) (Fin (L + 1) × S) R :=
  fun p q =>
    if p.1 = q.1 then (1 : Matrix S S R) p.2 q.2
    else if p.1 < q.1 then P p.1 q.1 p.2 q.2
    else 0

/-- The `(a, b)`-block of `blockUpperMatrix P`: `1` for `a = b`, `P a b` for `a < b`, `0`
otherwise. -/
@[expose] def blockUpperBlock [DecidableEq S] [Zero R] [One R] {L : ℕ}
    (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R) (a b : Fin (L + 1)) : Matrix S S R :=
  if a = b then 1 else if a < b then P a b else 0

theorem blockUpperMatrix_apply [DecidableEq S] [Zero R] [One R] {L : ℕ}
    (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R) (p q : Fin (L + 1) × S) :
    blockUpperMatrix P p q = blockUpperBlock P p.1 q.1 p.2 q.2 := by
  unfold blockUpperMatrix blockUpperBlock
  split_ifs <;> rfl

private theorem blockUpperBlock_of_gt [DecidableEq S] [Zero R] [One R] {L : ℕ}
    (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R) {a b : Fin (L + 1)} (h : b.val < a.val) :
    blockUpperBlock P a b = 0 := by
  simp only [blockUpperBlock, Fin.ext_iff, Fin.lt_def]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Exact block formula for the left residual `1 - B * (1 - layeredStepMatrix M)`: it vanishes
on and below the block diagonal (`b ≤ a`), and on `a < b` equals
`B_{a, b - 1} * M_{b - 1} - B_{a, b}`. -/
theorem leftResidual_layered_apply [Fintype S] [DecidableEq S] [Ring R] {L : ℕ}
    (M : Fin L → Matrix S S R) (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R)
    (a b : Fin (L + 1)) (s t : S) :
    (1 - blockUpperMatrix P * (1 - layeredStepMatrix M)) (a, s) (b, t) =
      if h : a.val < b.val then
        (blockUpperBlock P a ⟨b.val - 1, by omega⟩ *
            M ⟨b.val - 1, by have := b.isLt; omega⟩ -
          blockUpperBlock P a b) s t
      else 0 := by
  have hmul : (blockUpperMatrix P * layeredStepMatrix M) (a, s) (b, t) =
      if h : 0 < b.val then
        (blockUpperBlock P a ⟨b.val - 1, by omega⟩ *
          M ⟨b.val - 1, by have := b.isLt; omega⟩) s t
      else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    split_ifs with hb
    · let c : Fin (L + 1) := ⟨b.val - 1, by omega⟩
      rw [Finset.sum_eq_single c]
      · have hcond : c.val < L ∧ c.val + 1 = b.val :=
          ⟨by have := b.isLt; simp only [c]; omega, by simp only [c]; omega⟩
        simp only [blockUpperMatrix_apply, layeredStepMatrix, dite_eq_left hcond]
        rfl
      · exact fun r _ hrc => Finset.sum_eq_zero fun u _ => by
          have hnot : ¬ (r.val < L ∧ r.val + 1 = b.val) := fun h =>
            hrc (Fin.ext (by simp only [c]; omega))
          simp only [layeredStepMatrix, dite_eq_right hnot, mul_zero]
      · exact fun hc => absurd (mem_univ c) hc
    · exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun u _ => by
        have hnot : ¬ (r.val < L ∧ r.val + 1 = b.val) := by omega
        simp only [layeredStepMatrix, dite_eq_right hnot, mul_zero]
  rw [mul_sub, mul_one, sub_sub_eq_add_sub, Matrix.sub_apply, Matrix.add_apply, hmul,
    blockUpperMatrix_apply]
  by_cases hab : a.val < b.val
  · rw [dite_eq_left hab, dite_eq_left (by omega : 0 < b.val), Matrix.one_apply,
      ite_eq_right (fun h => by
        have hv : a.val = b.val := congrArg (fun x : Fin (L + 1) × S => x.1.val) h
        omega),
      zero_add, Matrix.sub_apply]
  · rw [dite_eq_right hab]
    rcases Nat.eq_or_lt_of_le (not_lt.mp hab) with heq | hba
    · obtain rfl : a = b := Fin.ext heq.symm
      have hblk : blockUpperBlock P a a = 1 := by simp only [blockUpperBlock, ↓reduceIte]
      have hterm : (if h : 0 < a.val then
          (blockUpperBlock P a ⟨a.val - 1, by omega⟩ *
            M ⟨a.val - 1, by have := a.isLt; omega⟩) s t else 0) = 0 := by
        split_ifs
        · rw [blockUpperBlock_of_gt P (by dsimp only; omega), zero_mul, Matrix.zero_apply]
        · rfl
      rw [hterm, hblk]
      simp only [Matrix.one_apply, Prod.mk.injEq, true_and, add_zero, sub_self]
    · rw [Matrix.one_apply,
        ite_eq_right (fun h => by
          have hv : a.val = b.val := congrArg (fun x : Fin (L + 1) × S => x.1.val) h
          omega),
        blockUpperBlock_of_gt P hba, Matrix.zero_apply, zero_add, sub_zero]
      split_ifs
      · rw [blockUpperBlock_of_gt P (by dsimp only; omega), zero_mul, Matrix.zero_apply]
      · rfl

/-- Exact block formula for the right residual `1 - (1 - layeredStepMatrix M) * B`: it vanishes
on and below the block diagonal (`b ≤ a`), and on `a < b` equals
`M_a * B_{a + 1, b} - B_{a, b}`. -/
theorem rightResidual_layered_apply [Fintype S] [DecidableEq S] [Ring R] {L : ℕ}
    (M : Fin L → Matrix S S R) (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R)
    (a b : Fin (L + 1)) (s t : S) :
    (1 - (1 - layeredStepMatrix M) * blockUpperMatrix P) (a, s) (b, t) =
      if h : a.val < b.val then
        (M ⟨a.val, by have := b.isLt; omega⟩ *
            blockUpperBlock P ⟨a.val + 1, by have := b.isLt; omega⟩ b -
          blockUpperBlock P a b) s t
      else 0 := by
  have hmul : (layeredStepMatrix M * blockUpperMatrix P) (a, s) (b, t) =
      if h : a.val < L then
        (M ⟨a.val, h⟩ * blockUpperBlock P ⟨a.val + 1, by omega⟩ b) s t
      else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases ha : a.val < L
    · rw [dite_eq_left ha, Finset.sum_eq_single (⟨a.val + 1, by omega⟩ : Fin (L + 1))]
      · simp only [layeredStepMatrix, blockUpperMatrix_apply, ha, and_self, ↓reduceDIte]
        rfl
      · intro r _ hrc
        exact Finset.sum_eq_zero fun u _ => by
          have hnot : ¬ (a.val < L ∧ a.val + 1 = r.val) := fun h => hrc (Fin.ext h.2.symm)
          simp only [layeredStepMatrix, dite_eq_right hnot, zero_mul]
      · intro hc; exact absurd (mem_univ _) hc
    · rw [dite_eq_right ha]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun u _ => by
        have hnot : ¬ (a.val < L ∧ a.val + 1 = r.val) := fun h => ha h.1
        simp only [layeredStepMatrix, dite_eq_right hnot, zero_mul]
  rw [sub_mul, one_mul, sub_sub_eq_add_sub, Matrix.sub_apply, Matrix.add_apply, hmul,
    blockUpperMatrix_apply]
  by_cases hab : a.val < b.val
  · have haL : a.val < L := by have := b.isLt; omega
    have hne : (a, s) ≠ (b, t) := fun h => by
      have hv : a.val = b.val := congrArg (fun x : Fin (L + 1) × S => x.1.val) h
      omega
    rw [dite_eq_left hab, dite_eq_left haL, Matrix.one_apply, ite_eq_right hne, zero_add,
      Matrix.sub_apply]
  · rw [dite_eq_right hab]
    have hterm : (if h : a.val < L then
        (M ⟨a.val, h⟩ * blockUpperBlock P ⟨a.val + 1, by omega⟩ b) s t else 0) = 0 := by
      split_ifs with haL
      · rw [blockUpperBlock_of_gt P (by dsimp only; omega), mul_zero, Matrix.zero_apply]
      · rfl
    rw [hterm, add_zero]
    rcases Nat.eq_or_lt_of_le (not_lt.mp hab) with heq | hba
    · obtain rfl : a = b := Fin.ext heq.symm
      have hblk : blockUpperBlock P a a = 1 := by simp only [blockUpperBlock, ↓reduceIte]
      simp only [hblk, Matrix.one_apply, Prod.mk.injEq, true_and, sub_self]
    · have hne : (a, s) ≠ (b, t) := fun h => by
        have hv : a.val = b.val := congrArg (fun x : Fin (L + 1) × S => x.1.val) h
        omega
      rw [Matrix.one_apply, ite_eq_right hne, blockUpperBlock_of_gt P hba, Matrix.zero_apply,
        sub_zero]

/-- Every interval product of nonnegative substochastic matrices is nonnegative and
substochastic. -/
theorem intervalProd_nonneg_and_sum_le_one [Fintype S] [DecidableEq S] {L : ℕ}
    {M : Fin L → Matrix S S ℝ}
    (h0 : ∀ i s t, 0 ≤ M i s t) (h1 : ∀ i s, ∑ t, M i s t ≤ 1)
    (a b : ℕ) :
    (∀ s t, 0 ≤ intervalProd M a b s t) ∧ (∀ s, ∑ t, intervalProd M a b s t ≤ 1) := by
  induction b with
  | zero =>
    refine ⟨fun s t => by simp only [intervalProd, Matrix.one_apply]; split_ifs <;> norm_num,
      fun s => ?_⟩
    simp only [intervalProd, Matrix.one_apply]
    rw [Finset.sum_eq_single s]
    · simp only [↓reduceIte, le_refl]
    · intro t _ hts; exact ite_eq_right (Ne.symm hts)
    · intro hs; exact absurd (mem_univ s) hs
  | succ b ih =>
    unfold intervalProd
    split_ifs with h
    · refine ⟨fun s t => Finset.sum_nonneg fun u _ => mul_nonneg (ih.1 s u) (h0 _ u t),
        fun s => ?_⟩
      have h1' : ∀ u, ∑ t, |M ⟨b, h.2⟩ u t| ≤ 1 := fun u =>
        (Finset.sum_congr rfl fun t _ => abs_of_nonneg (h0 _ u t)).trans_le (h1 _ u)
      have hih' : ∀ u, ∑ t, |intervalProd M a b u t| ≤ 1 := fun u =>
        (Finset.sum_congr rfl fun t _ => abs_of_nonneg (ih.1 u t)).trans_le (ih.2 u)
      calc ∑ t, (intervalProd M a b * M ⟨b, h.2⟩) s t
          ≤ ∑ t, |(intervalProd M a b * M ⟨b, h.2⟩) s t| :=
            Finset.sum_le_sum fun t _ => le_abs_self _
        _ ≤ 1 * 1 := sum_abs_mul_le zero_le_one hih' h1' s
        _ = 1 := one_mul 1
    · refine ⟨fun s t => by simp only [Matrix.one_apply]; split_ifs <;> norm_num, fun s => ?_⟩
      simp only [Matrix.one_apply]
      rw [Finset.sum_eq_single s]
      · simp only [↓reduceIte, le_refl]
      · intro t _ hts; exact ite_eq_right (Ne.symm hts)
      · intro hs; exact absurd (mem_univ s) hs

/-- **Left-residual `∞`-norm bound for a layered preconditioner**: if every step matrix `M i`
is substochastic and every strictly upper block `P a b` (`a < b`) approximates
`intervalProd M a b` within `ε₀` in row-`ℓ₁` norm, then the left residual
`E_L = 1 - blockUpperMatrix P * (1 - layeredStepMatrix M)` has every row sum at most
`2 * L * ε₀`. -/
theorem sum_abs_leftResidual_layered_le [Fintype S] [DecidableEq S] {L : ℕ}
    {M : Fin L → Matrix S S ℝ} {P : Fin (L + 1) → Fin (L + 1) → Matrix S S ℝ} {ε₀ : ℝ}
    (h0 : ∀ i s t, 0 ≤ M i s t) (h1 : ∀ i s, ∑ t, M i s t ≤ 1)
    (hP : ∀ (a b : Fin (L + 1)), a < b → ∀ s,
      ∑ t, |P a b s t - intervalProd M a.val b.val s t| ≤ ε₀)
    (p : Fin (L + 1) × S) :
    ∑ q, |(1 - blockUpperMatrix P * (1 - layeredStepMatrix M)) p q| ≤ 2 * L * ε₀ := by
  rcases p with ⟨a, s⟩
  have hMabs : ∀ i u, ∑ t, |M i u t| ≤ 1 := fun i u =>
    (Finset.sum_congr rfl fun t _ => abs_of_nonneg (h0 i u t)).trans_le (h1 i u)
  have hblk_err (hε₀ : 0 ≤ ε₀) : ∀ (b : Fin (L + 1)), a.val ≤ b.val → ∀ u,
      ∑ t, |(blockUpperBlock P a b - intervalProd M a.val b.val) u t| ≤ ε₀ := by
    intro b hab u
    rcases Nat.eq_or_lt_of_le hab with heq | hlt
    · obtain rfl : a = b := Fin.ext heq
      simp only [blockUpperBlock, ↓reduceIte, intervalProd_self, sub_self, Matrix.zero_apply,
        abs_zero, sum_const_zero, hε₀]
    · have hab' : a < b := hlt
      have hne : a ≠ b := ne_of_lt hab'
      have hblk : blockUpperBlock P a b = P a b := by
        dsimp only [blockUpperBlock]
        rw [ite_eq_right hne, ite_eq_left hab']
      rw [hblk]
      exact hP a b hab' u
  have hstep_block (hε₀ : 0 ≤ ε₀) : ∀ (b : Fin (L + 1)) (hab : a.val < b.val),
      ∑ t, |(1 - blockUpperMatrix P * (1 - layeredStepMatrix M)) (a, s) (b, t)| ≤ 2 * ε₀ := by
    intro b hab
    let b' : Fin (L + 1) := ⟨b.val - 1, by omega⟩
    let bi : Fin L := ⟨b.val - 1, by have := b.isLt; omega⟩
    have hprod : intervalProd M a.val b'.val * M bi = intervalProd M a.val b.val := by
      have hEq : b'.val + 1 = b.val := by dsimp only [b']; omega
      have ha' : a.val ≤ b'.val := by dsimp only [b']; omega
      have hb' : b'.val < L := by dsimp only [b']; have := b.isLt; omega
      rw [← hEq, intervalProd_succ_right M ha' hb']
    have hrew : blockUpperBlock P a b' * M bi - blockUpperBlock P a b =
        (blockUpperBlock P a b' - intervalProd M a.val b'.val) * M bi -
          (blockUpperBlock P a b - intervalProd M a.val b.val) := by
      rw [sub_mul, hprod]
      abel
    have hterm1 : ∑ t, |((blockUpperBlock P a b' - intervalProd M a.val b'.val) * M bi) s t| ≤
        ε₀ := by
      simpa only [mul_one] using
        sum_abs_mul_le zero_le_one (hblk_err hε₀ b' (by simp only [b']; omega)) (hMabs bi) s
    have hterm2 : ∑ t, |(blockUpperBlock P a b - intervalProd M a.val b.val) s t| ≤ ε₀ :=
      hblk_err hε₀ b hab.le s
    calc ∑ t, |(1 - blockUpperMatrix P * (1 - layeredStepMatrix M)) (a, s) (b, t)|
        = ∑ t, |(blockUpperBlock P a b' * M bi - blockUpperBlock P a b) s t| :=
          Finset.sum_congr rfl fun t _ => by rw [leftResidual_layered_apply, dite_eq_left hab]
      _ = ∑ t, |((blockUpperBlock P a b' - intervalProd M a.val b'.val) * M bi -
            (blockUpperBlock P a b - intervalProd M a.val b.val)) s t| := by rw [hrew]
      _ ≤ ∑ t, (|((blockUpperBlock P a b' - intervalProd M a.val b'.val) * M bi) s t| +
            |(blockUpperBlock P a b - intervalProd M a.val b.val) s t|) :=
          Finset.sum_le_sum fun t _ => by
            simpa only [Matrix.sub_apply] using abs_sub _ _
      _ = (∑ t, |((blockUpperBlock P a b' - intervalProd M a.val b'.val) * M bi) s t|) +
            (∑ t, |(blockUpperBlock P a b - intervalProd M a.val b.val) s t|) :=
          Finset.sum_add_distrib
      _ ≤ ε₀ + ε₀ := add_le_add hterm1 hterm2
      _ = 2 * ε₀ := by ring
  rw [Fintype.sum_prod_type]
  have hfilter : ∑ b : Fin (L + 1),
      ∑ t : S, |(1 - blockUpperMatrix P * (1 - layeredStepMatrix M)) (a, s) (b, t)| =
      ∑ b ∈ Finset.univ.filter (fun b : Fin (L + 1) => a.val < b.val),
        ∑ t : S, |(1 - blockUpperMatrix P * (1 - layeredStepMatrix M)) (a, s) (b, t)| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · rfl
    · exact Finset.sum_eq_zero fun t _ => by
        rw [leftResidual_layered_apply, dite_eq_right hab, abs_zero]
  rw [hfilter]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hempty : Finset.univ.filter (fun b : Fin (0 + 1) => a.val < b.val) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun b _ => by have := Fin.isLt b; omega
    simp
  · have hε₀ : 0 ≤ ε₀ :=
      (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
        (hP ⟨0, Nat.succ_pos L⟩ ⟨1, Nat.succ_lt_succ hL⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one) s)
    have hcard : #(Finset.univ.filter fun b : Fin (L + 1) => a.val < b.val) ≤ L := by
      have hsub : Finset.univ.filter (fun b : Fin (L + 1) => a.val < b.val) ⊆
          Finset.univ.erase (0 : Fin (L + 1)) := by
        intro b hb
        rw [mem_erase, mem_filter] at *
        refine ⟨?_, mem_univ b⟩
        intro h0b
        rw [h0b, Fin.val_zero] at hb
        omega
      exact (Finset.card_le_card hsub).trans_eq <| by
        rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel]
    calc ∑ b ∈ Finset.univ.filter (fun b : Fin (L + 1) => a.val < b.val),
          ∑ t : S, |(1 - blockUpperMatrix P * (1 - layeredStepMatrix M)) (a, s) (b, t)|
        ≤ ∑ _b ∈ Finset.univ.filter (fun b : Fin (L + 1) => a.val < b.val), (2 * ε₀) :=
          Finset.sum_le_sum fun b hb => hstep_block hε₀ b (mem_filter.mp hb).2
      _ = (#(Finset.univ.filter fun b : Fin (L + 1) => a.val < b.val) : ℝ) * (2 * ε₀) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (2 * ε₀) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * L * ε₀ := by ring

/-- **Sharp block-by-block Richardson contraction (zero extra `L + 1` factor)**: for any layered
substochastic sequence `M : Fin L → Matrix S S ℝ` and any block-upper-triangular preconditioner
`B = blockUpperMatrix P` with block error `ε₀` in `∞`-norm, every `(a, b)`-block (`a ≤ b`) of
the `k`-th Richardson iterate satisfies
`∑ t, |intervalProd M a b s t - richardsonRight (1 - layeredStepMatrix M) B k (a, s) (b, t)|`
is at most `(2 * L * ε₀) ^ k`.

Crucially, factoring the error via the left-preconditioned form
`(1 - B * (1 - M_lay)) ^ k * (1 - M_lay)⁻¹` avoids multiplying by the ambient inverse norm `L + 1`
because each column block of `(1 - M_lay)⁻¹` consists of substochastic transition matrices
`intervalProd M c b`. -/
theorem sum_abs_intervalProd_sub_richardson_le [Fintype S] [DecidableEq S] {L : ℕ}
    {M : Fin L → Matrix S S ℝ} {P : Fin (L + 1) → Fin (L + 1) → Matrix S S ℝ} {ε₀ : ℝ}
    (h0 : ∀ i s t, 0 ≤ M i s t) (h1 : ∀ i s, ∑ t, M i s t ≤ 1)
    (hP : ∀ (a b : Fin (L + 1)), a < b → ∀ s,
      ∑ t, |P a b s t - intervalProd M a.val b.val s t| ≤ ε₀)
    (k : ℕ) {a b : Fin (L + 1)} (hab : a.val ≤ b.val) (s : S) :
    ∑ t, |intervalProd M a.val b.val s t -
        richardsonRight (1 - layeredStepMatrix M) (blockUpperMatrix P) k (a, s) (b, t)| ≤
      (2 * L * ε₀) ^ k := by
  let A := 1 - layeredStepMatrix M
  let B := blockUpperMatrix P
  let E := 1 - B * A
  have hA : IsUnit A.det := isUnit_det_one_sub_of_pow_eq_zero (layeredStepMatrix_pow_eq_zero M)
  have hE : ∀ p, ∑ q, |E p q| ≤ 2 * L * ε₀ := sum_abs_leftResidual_layered_le h0 h1 hP
  have hEk : ∀ p, ∑ q, |(E ^ k) p q| ≤ (2 * L * ε₀) ^ k := sum_abs_pow_le hE k
  have herr_eq : ∀ t, intervalProd M a.val b.val s t - richardsonRight A B k (a, s) (b, t) =
      (E ^ k * A⁻¹) (a, s) (b, t) := fun t => by
    rw [richardsonRight_eq_left, ← inv_sub_richardsonLeft hA B k, Matrix.sub_apply,
      inv_one_sub_layeredStepMatrix M (a, s) (b, t), ite_eq_left hab]
  have hinv_sum : ∀ (c : Fin (L + 1)) (u : S), ∑ t : S, |A⁻¹ (c, u) (b, t)| ≤ 1 := by
    intro c u
    by_cases hcb : c.val ≤ b.val
    · have hnn := (intervalProd_nonneg_and_sum_le_one h0 h1 c.val b.val).1
      have hle := (intervalProd_nonneg_and_sum_le_one h0 h1 c.val b.val).2
      calc ∑ t : S, |A⁻¹ (c, u) (b, t)|
          = ∑ t : S, |intervalProd M c.val b.val u t| :=
            Finset.sum_congr rfl fun t _ => by
              rw [inv_one_sub_layeredStepMatrix M (c, u) (b, t), ite_eq_left hcb]
        _ = ∑ t : S, intervalProd M c.val b.val u t :=
            Finset.sum_congr rfl fun t _ => abs_of_nonneg (hnn u t)
        _ ≤ 1 := hle u
    · calc ∑ t : S, |A⁻¹ (c, u) (b, t)|
          = ∑ _t : S, (0 : ℝ) := Finset.sum_congr rfl fun t _ => by
              rw [inv_one_sub_layeredStepMatrix M (c, u) (b, t), ite_eq_right hcb, abs_zero]
        _ ≤ 1 := by simp only [sum_const_zero, zero_le_one]
  calc ∑ t, |intervalProd M a.val b.val s t - richardsonRight A B k (a, s) (b, t)|
      = ∑ t, |(E ^ k * A⁻¹) (a, s) (b, t)| := Finset.sum_congr rfl fun t _ => by rw [herr_eq t]
    _ = ∑ t, |∑ q : Fin (L + 1) × S, (E ^ k) (a, s) q * A⁻¹ q (b, t)| := rfl
    _ ≤ ∑ t, ∑ q : Fin (L + 1) × S, |(E ^ k) (a, s) q * A⁻¹ q (b, t)| :=
        Finset.sum_le_sum fun t _ => abs_sum_le_sum_abs _ _
    _ = ∑ q : Fin (L + 1) × S, |(E ^ k) (a, s) q| * ∑ t : S, |A⁻¹ q (b, t)| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => abs_mul _ _
    _ ≤ ∑ q : Fin (L + 1) × S, |(E ^ k) (a, s) q| * 1 :=
        Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (hinv_sum q.1 q.2) (abs_nonneg _)
    _ = ∑ q : Fin (L + 1) × S, |(E ^ k) (a, s) q| := by simp only [mul_one]
    _ ≤ (2 * L * ε₀) ^ k := hEk (a, s)

/-! ### Exact cutpoint-tuple expansion of the `(0, L)`-block -/

/-- Strictly increasing `j`-tuples of cutpoints in `Fin n`, bijective with `j`-element subsets
of `Fin n`. -/
abbrev CutTuple (n j : ℕ) : Type := {f : Fin j → Fin n // StrictMono f}

/-- All cutpoint tuples in `Fin L` of length strictly less than `k`. -/
abbrev CutConfig (L k : ℕ) : Type := Σ j : Fin k, CutTuple L j.val

/-- Drop the last cutpoint of a `(j + 1)`-tuple in `Fin n`, landing in `Fin (f (Fin.last j))`. -/
@[expose] def cutInit {n j : ℕ} (f : CutTuple n (j + 1)) :
    CutTuple (f.val (Fin.last j)).val j :=
  ⟨fun i => ⟨(f.val i.castSucc).val, f.property (Fin.castSucc_lt_last i)⟩,
    fun _ _ h => f.property (Fin.castSucc_lt_castSucc_iff.mpr h)⟩

/-- Append a final cutpoint `c : Fin n` to a `j`-tuple in `Fin c.val`. -/
@[expose] def cutSnoc {n j : ℕ} (c : Fin n) (g : CutTuple c.val j) : CutTuple n (j + 1) :=
  ⟨Fin.snoc (α := fun _ => Fin n)
      (fun i => ⟨(g.val i).val, (g.val i).isLt.trans c.isLt⟩) c, by
    intro x y hxy
    refine Fin.lastCases ?_ (fun y' => ?_) y hxy
    · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun x' _ => ?_) x
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.lt_def] using (g.val x').isLt
    · refine Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last _))) (fun x' h => ?_) x
      have h' : x' < y' := Fin.castSucc_lt_castSucc_iff.mp h
      simpa only [Fin.snoc_castSucc, Fin.lt_def] using g.property h'⟩

/-- Splitting a `(j + 1)`-tuple at its last cutpoint gives an equivalence
`CutTuple n (j + 1) ≃ Σ c : Fin n, CutTuple c.val j`. -/
@[expose] def cutTupleSuccEquiv (n j : ℕ) :
    CutTuple n (j + 1) ≃ Σ c : Fin n, CutTuple c.val j where
  toFun f := ⟨f.val (Fin.last j), cutInit f⟩
  invFun p := cutSnoc p.1 p.2
  left_inv f := by
    ext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [cutSnoc, Fin.snoc_last]
    · simp only [cutSnoc, cutInit, Fin.snoc_castSucc]
  right_inv p := by
    rcases p with ⟨c, g⟩
    have hlast : (cutSnoc c g).val (Fin.last j) = c := by simp only [cutSnoc, Fin.snoc_last]
    refine Sigma.ext hlast ?_
    have hval : ∀ (a₁ a₂ : ℕ) (ha : a₁ = a₂) (u : CutTuple a₁ j) (v : CutTuple a₂ j),
        (∀ i : Fin j, (u.val i).val = (v.val i).val) → HEq u v := by
      rintro a₁ _ rfl u v huv
      exact heq_of_eq (Subtype.ext (funext fun i => Fin.ext (huv i)))
    exact hval _ _ (congrArg Fin.val hlast) (cutInit (cutSnoc c g)) g fun i => by
      simp only [cutInit, cutSnoc, Fin.snoc_castSucc]

/-- Strictly increasing `j`-tuples in `Fin n` are in bijection with `j`-element subsets of
`Fin n`, so there are `n.choose j` of them. -/
theorem card_cutTuple (n j : ℕ) : Fintype.card (CutTuple n j) = n.choose j := by
  classical
  let e : CutTuple n j ≃ ↥(Finset.powersetCard j (Finset.univ : Finset (Fin n))) :=
    { toFun := fun f => ⟨Finset.univ.image f.val, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ f.property.injective, Finset.card_univ,
            Fintype.card_fin]⟩⟩
      invFun := fun T =>
        have hT : T.val.card = j := (Finset.mem_powersetCard.mp T.property).2
        ⟨T.val.orderEmbOfFin hT, (T.val.orderEmbOfFin hT).strictMono⟩
      left_inv := fun f => by
        apply Subtype.ext
        have hcard : (Finset.univ.image f.val).card = j := by
          rw [Finset.card_image_of_injective _ f.property.injective, Finset.card_univ,
            Fintype.card_fin]
        exact (Finset.orderEmbOfFin_unique hcard
          (fun i => Finset.mem_image_of_mem f.val (mem_univ i)) f.property).symm
      right_inv := fun T => by
        apply Subtype.ext
        have hT : T.val.card = j := (Finset.mem_powersetCard.mp T.property).2
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact Finset.orderEmbOfFin_mem T.val hT i
        · intro hx
          have hmem : x ∈ Set.range (T.val.orderEmbOfFin hT) := by
            rw [Finset.range_orderEmbOfFin]
            exact hx
          exact hmem }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- The total number of cutpoint configurations in `Fin L` of size `< k` is
`∑ j ∈ range k, L.choose j`. -/
theorem card_cutConfig (L k : ℕ) :
    Fintype.card (CutConfig L k) = ∑ j ∈ range k, L.choose j := by
  rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun j => Fintype.card (CutTuple L j))]
  exact Finset.sum_congr rfl fun j _ => card_cutTuple L j

/-- Rough upper bound `∑ j < k, L.choose j ≤ (L + 1) ^ k`. -/
theorem card_cutConfig_le_pow (L k : ℕ) :
    Fintype.card (CutConfig L k) ≤ (L + 1) ^ k := by
  rw [card_cutConfig]
  have hchoose_le : ∀ j, L.choose j ≤ L ^ j := fun j => by
    calc L.choose j
        ≤ j.factorial * L.choose j := Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
      _ = L.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose L j).symm
      _ ≤ L ^ j := Nat.descFactorial_le_pow L j
  induction k with
  | zero => simp only [range_zero, sum_empty, pow_zero, Nat.zero_le]
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · cases k with
      | zero => simp only [range_zero, sum_empty, Nat.choose_zero_right, zero_add, pow_zero,
          mul_one, le_refl]
      | succ k' =>
        rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos k'), add_zero]
        exact ih.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos 0))
    · have hpow : L ^ k ≤ (L + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ L) k
      have h1 : 1 ≤ (L + 1) ^ k := Nat.one_le_pow k (L + 1) (Nat.succ_pos L)
      have hstep : (L + 1) ^ k + (L + 1) ^ k ≤ (L + 1) ^ k * (L + 1) := by nlinarith
      exact (Nat.add_le_add ih ((hchoose_le k).trans hpow)).trans hstep

/-- Ordered block product `B_{0, t₁} * E_{t₁, t₂} * … * E_{t_j, b}` associated with a strictly
increasing tuple `f : CutTuple b.val j`. -/
@[expose] def cutBlockProd [Fintype S] [DecidableEq S] [Semiring R] (L : ℕ)
    (B E : Fin (L + 1) → Fin (L + 1) → Matrix S S R) :
    ∀ {j : ℕ} (b : Fin (L + 1)), CutTuple b.val j → Matrix S S R
  | 0, b, _ => B 0 b
  | _ + 1, b, f =>
    let c : Fin (L + 1) := ⟨(f.val (Fin.last _)).val, (f.val (Fin.last _)).isLt.trans b.isLt⟩
    cutBlockProd L B E c (cutInit f) * E c b

/-- Expanding `(BM * EM ^ j)` at block `(0, b)` when `EM` is strictly block-upper-triangular
yields the sum of `cutBlockProd` over all `j`-tuples in `CutTuple b.val j`. -/
theorem block_mul_pow_eq_sum_cutBlockProd [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (BM EM : Matrix (Fin (L + 1) × S) (Fin (L + 1) × S) R)
    (B E : Fin (L + 1) → Fin (L + 1) → Matrix S S R)
    (hB : ∀ a b s t, BM (a, s) (b, t) = B a b s t)
    (hE : ∀ a b s t, EM (a, s) (b, t) = if a.val < b.val then E a b s t else 0)
    (j : ℕ) (b : Fin (L + 1)) (s t : S) :
    (BM * EM ^ j) (0, s) (b, t) = ∑ f : CutTuple b.val j, (cutBlockProd L B E b f) s t := by
  induction j generalizing b t with
  | zero =>
    have huniq : Unique (CutTuple b.val 0) :=
      { default := ⟨Fin.elim0, fun i => i.elim0⟩
        uniq := fun f => Subtype.ext (funext fun i => i.elim0) }
    rw [pow_zero, mul_one, hB, Fintype.sum_unique]
    rfl
  | succ j ih =>
    rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    have hsum_lt :
        ∑ c : Fin (L + 1), ∑ u : S, (BM * EM ^ j) (0, s) (c, u) * EM (c, u) (b, t) =
        ∑ c : Fin b.val, ∑ u : S,
          (BM * EM ^ j) (0, s) (⟨c.val, c.isLt.trans b.isLt⟩, u) *
            E ⟨c.val, c.isLt.trans b.isLt⟩ b u t := by
      have hfilter :
          ∑ c : Fin (L + 1), ∑ u : S, (BM * EM ^ j) (0, s) (c, u) * EM (c, u) (b, t) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (L + 1) => c.val < b.val),
            ∑ u : S, (BM * EM ^ j) (0, s) (c, u) * E c b u t := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs with hc
        · exact Finset.sum_congr rfl fun u _ => by rw [hE, ite_eq_left hc]
        · exact Finset.sum_eq_zero fun u _ => by rw [hE, ite_eq_right hc, mul_zero]
      rw [hfilter]
      symm
      refine Finset.sum_bij (fun (c : Fin b.val) _ => (⟨c.val, c.isLt.trans b.isLt⟩ : Fin (L + 1)))
        (fun c _ => mem_filter.mpr ⟨mem_univ _, c.isLt⟩)
        (fun c₁ _ c₂ _ h => Fin.ext (congrArg (fun x : Fin (L + 1) => x.val) h))
        (fun c hc => ⟨⟨c.val, (mem_filter.mp hc).2⟩, mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_lt]
    have hsum_eqv :
        ∑ f : CutTuple b.val (j + 1), (cutBlockProd L B E b f) s t =
        ∑ c : Fin b.val, ∑ g : CutTuple c.val j,
          (cutBlockProd L B E b (cutSnoc c g)) s t := by
      rw [Fintype.sum_equiv (cutTupleSuccEquiv b.val j)
        (fun f => (cutBlockProd L B E b f) s t)
        (fun p => (cutBlockProd L B E b (cutSnoc p.1 p.2)) s t)
        (fun f => by
          change (cutBlockProd L B E b f) s t =
            (cutBlockProd L B E b ((cutTupleSuccEquiv b.val j).symm
              (cutTupleSuccEquiv b.val j f))) s t
          rw [Equiv.symm_apply_apply])]
      exact Fintype.sum_sigma fun p : Σ c : Fin b.val, CutTuple c.val j =>
        (cutBlockProd L B E b (cutSnoc p.1 p.2)) s t
    rw [hsum_eqv]
    refine Finset.sum_congr rfl fun c _ => ?_
    let c' : Fin (L + 1) := ⟨c.val, c.isLt.trans b.isLt⟩
    have hterm : ∀ g : CutTuple c.val j,
        (cutBlockProd L B E b (cutSnoc c g)) s t =
          (cutBlockProd L B E c' g * E c' b) s t := by
      intro g
      have hlast : (cutSnoc c g).val (Fin.last j) = c := by simp only [cutSnoc, Fin.snoc_last]
      have hprod_eq : ∀ (c₁ c₂ : Fin b.val) (hc : c₁ = c₂) (g₁ : CutTuple c₁.val j)
          (g₂ : CutTuple c₂.val j), (∀ i, (g₁.val i).val = (g₂.val i).val) →
          cutBlockProd L B E ⟨c₁.val, c₁.isLt.trans b.isLt⟩ g₁ *
            E ⟨c₁.val, c₁.isLt.trans b.isLt⟩ b =
          cutBlockProd L B E ⟨c₂.val, c₂.isLt.trans b.isLt⟩ g₂ *
            E ⟨c₂.val, c₂.isLt.trans b.isLt⟩ b := by
        rintro c₁ _ rfl g₁ g₂ hg
        have : g₁ = g₂ := Subtype.ext (funext fun i => Fin.ext (hg i))
        rw [this]
      exact congrArg (fun X : Matrix S S R => X s t)
        (hprod_eq ((cutSnoc c g).val (Fin.last j)) c hlast (cutInit (cutSnoc c g)) g fun i => by
          simp only [cutInit, cutSnoc, Fin.snoc_castSucc])
    calc ∑ u : S, (BM * EM ^ j) (0, s) (c', u) * E c' b u t
        = ∑ u : S, (∑ g : CutTuple c.val j, (cutBlockProd L B E c' g) s u) * E c' b u t :=
          Finset.sum_congr rfl fun u _ => by rw [ih c' u]
      _ = ∑ g : CutTuple c.val j, ∑ u : S, (cutBlockProd L B E c' g) s u * E c' b u t := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
      _ = ∑ g : CutTuple c.val j, (cutBlockProd L B E b (cutSnoc c g)) s t :=
          Finset.sum_congr rfl fun g _ => (hterm g).symm

/-- **Exact cutpoint-configuration expansion of the `(0, L)`-block of layered Richardson**:
for `B = blockUpperMatrix P` and `E_R = 1 - (1 - layeredStepMatrix M) * B`, the `(0, L)`-block
of `richardsonRight (1 - layeredStepMatrix M) B k` equals the sum over all cutpoint configurations
`⟨j, f⟩ : CutConfig L k` of `cutBlockProd L B_blk E_blk (Fin.last L) f`. -/
theorem richardsonRight_layered_zero_last_eq_sum [Fintype S] [DecidableEq S] [Ring R] {L : ℕ}
    (M : Fin L → Matrix S S R) (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R) (k : ℕ) (s t : S) :
    let Bblk := blockUpperBlock P
    let Eblk : Fin (L + 1) → Fin (L + 1) → Matrix S S R := fun a b =>
      if h : a.val < b.val then
        M ⟨a.val, by have := b.isLt; omega⟩ *
            Bblk ⟨a.val + 1, by have := b.isLt; omega⟩ b -
          Bblk a b
      else 0
    richardsonRight (1 - layeredStepMatrix M) (blockUpperMatrix P) k
        (0, s) (Fin.last L, t) =
      ∑ cfg : CutConfig L k, (cutBlockProd L Bblk Eblk (Fin.last L) cfg.2) s t := by
  intro Bblk Eblk
  simp only [richardsonRight, Finset.mul_sum, Matrix.sum_apply]
  have hrhs : ∑ cfg : CutConfig L k, (cutBlockProd L Bblk Eblk (Fin.last L) cfg.2) s t =
      ∑ j ∈ range k, ∑ f : CutTuple L j, (cutBlockProd L Bblk Eblk (Fin.last L) f) s t := by
    rw [Fintype.sum_sigma (f := fun cfg : CutConfig L k =>
      (cutBlockProd L Bblk Eblk (Fin.last L) cfg.2) s t)]
    exact Fin.sum_univ_eq_sum_range (fun j =>
      ∑ f : CutTuple L j, (cutBlockProd L Bblk Eblk (Fin.last L) f) s t) k
  rw [hrhs]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact block_mul_pow_eq_sum_cutBlockProd (blockUpperMatrix P)
    (1 - (1 - layeredStepMatrix M) * blockUpperMatrix P) Bblk Eblk
    (fun a b u v => blockUpperMatrix_apply P (a, u) (b, v))
    (fun a b u v => by
      rw [rightResidual_layered_apply]
      by_cases hab : a.val < b.val
      · simp only [dite_eq_left hab, ite_eq_left hab, Eblk, Bblk]
      · simp only [dite_eq_right hab, ite_eq_right hab])
    j (Fin.last L) s t

end Layered

end Matrix
