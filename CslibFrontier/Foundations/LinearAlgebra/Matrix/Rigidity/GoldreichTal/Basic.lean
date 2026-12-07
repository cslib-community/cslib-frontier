/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import CslibFrontier.Probability.SmallBias
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Primitives for Code-Masked Matrix Rigidity Barriers

Shared binary Fourier, XOR-convolution, `k`-wise independence, and `ZMod 2` matrix rigidity
primitives for the refutation of Goldreich–Tal Open Problem 6.3 ([GoldreichTal2018]) and the
degree-`d` polynomial-PRG rigidity barrier. All rigidity statements use `CslibFrontier`'s canonical
`Matrix.rigidity` and `Matrix.diffCount` ([Lokam2009], [Valiant1977]), and
`isSmallBias_toBitMatrixPMF_iff` bridges matrix-level `IsEpsBiasedMat` directly to
`Cslib.BitString.IsSmallBias` ([NaorNaor1993], [AlonGoldreichHastadPeralta1992]).

## Main definitions

* `Cslib.GoldreichTalRigidity.IsProbDist`: discrete probability distribution on a finite type.
* `Cslib.GoldreichTalRigidity.signBit`: real character sign `(-1)^b ∈ {+1, -1}` on `ZMod 2`.
* `Cslib.GoldreichTalRigidity.vecInner`, `Cslib.GoldreichTalRigidity.matInner`: `𝔽₂` vector and
  Frobenius matrix inner products.
* `Cslib.GoldreichTalRigidity.vecFourier`, `Cslib.GoldreichTalRigidity.matFourier`: binary Fourier
  coefficients on vectors and `n × n` matrices.
* `Cslib.GoldreichTalRigidity.IsEpsBiasedVec`, `Cslib.GoldreichTalRigidity.IsEpsBiasedMat`:
  `ε`-biased distribution predicates over `ZMod 2`.
* `Cslib.GoldreichTalRigidity.IsKWiseIndepMat`: entry-wise `k`-wise independence on binary
  matrices.
* `Cslib.GoldreichTalRigidity.xorConv`, `Cslib.GoldreichTalRigidity.xorConvFin`,
  `Cslib.GoldreichTalRigidity.xorConvPow`: additive group / XOR convolutions.
* `Cslib.GoldreichTalRigidity.toPMF`, `Cslib.GoldreichTalRigidity.toBitMatrixPMF`: conversions to
  canonical `PMF` distributions on `Fin n × Fin n → Bool`.

## Main results

* `Cslib.GoldreichTalRigidity.isSmallBias_toBitMatrixPMF_iff`: exact equivalence between
  `IsEpsBiasedMat μ ε` and `Cslib.BitString.IsSmallBias ε (toBitMatrixPMF μ hμ)`.
* `Cslib.GoldreichTalRigidity.rigidity_le_iff_diffCount`,
  `Cslib.GoldreichTalRigidity.rigidity_add_le`: Hamming-weight characterization and subadditivity
  of `Matrix.rigidity` over `ZMod 2`.
* `Cslib.GoldreichTalRigidity.isProbDist_xorConv`,
  `Cslib.GoldreichTalRigidity.matFourier_xorConv`,
  `Cslib.GoldreichTalRigidity.vecFourier_xorConv`: probability and Fourier multiplicativity under
  XOR convolution.

## References

* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
* [O. Goldreich, A. Tal, *Matrix rigidity of random Toeplitz matrices*][GoldreichTal2018]
* [S. V. Lokam, *Complexity lower bounds using linear algebra*][Lokam2009]
* [J. Naor, M. Naor, *Small-bias probability spaces: efficient constructions and
  applications*][NaorNaor1993]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

namespace Cslib.GoldreichTalRigidity

open Finset Matrix
open scoped BigOperators

/-! ### Core Definitions -/

/-- A discrete probability distribution on a finite type `α`. -/
@[expose] def IsProbDist {α : Type*} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ a, 0 ≤ μ a) ∧ ∑ a : α, μ a = 1

/-- Real character sign `(-1)^b ∈ {+1, -1}` for `b ∈ 𝔽₂`. -/
@[expose] def signBit (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

/-- Inner product `⟨x, y⟩ = ∑_i x_i y_i` over `𝔽₂`. -/
@[expose] def vecInner {α : Type*} [Fintype α] (x y : α → ZMod 2) : ZMod 2 :=
  ∑ i : α, x i * y i

/-- Frobenius inner product `⟨M, A⟩ = ∑_{i, j} M_{i,j} A_{i,j}` over `𝔽₂`. -/
@[expose] def matInner {n : ℕ} (M A : Matrix (Fin n) (Fin n) (ZMod 2)) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n, M i j * A i j

/-- Fourier coefficient `𝔼_{x ∼ μ}[(-1)^{⟨γ, x⟩}]` on binary vectors. -/
@[expose] def vecFourier {α : Type*} [Fintype α] [DecidableEq α] (μ : (α → ZMod 2) → ℝ)
    (γ : α → ZMod 2) : ℝ :=
  ∑ x : α → ZMod 2, μ x * signBit (vecInner γ x)

/-- Fourier coefficient `𝔼_{A ∼ μ}[(-1)^{⟨M, A⟩}]` on `n × n` binary matrices. -/
@[expose] def matFourier {n : ℕ} (μ : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) : ℝ :=
  ∑ A : Matrix (Fin n) (Fin n) (ZMod 2), μ A * signBit (matInner M A)

/-- Predicate that a binary vector distribution `μ` is `ε`-biased. -/
@[expose] def IsEpsBiasedVec {α : Type*} [Fintype α] [DecidableEq α] (μ : (α → ZMod 2) → ℝ)
    (ε : ℝ) : Prop :=
  ∀ γ : α → ZMod 2, γ ≠ 0 → |vecFourier μ γ| ≤ ε

/-- Predicate that a binary matrix distribution `μ` is `ε`-biased. -/
@[expose] def IsEpsBiasedMat {n : ℕ} (μ : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ) (ε : ℝ) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), M ≠ 0 → |matFourier μ M| ≤ ε

/-- Entry-wise `k`-wise independence of a binary matrix distribution `μ`: every subset of at most
`k` matrix entries is uniformly distributed on `𝔽₂^|S|`. -/
@[expose] def IsKWiseIndepMat {n : ℕ} (μ : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ) (k : ℕ) : Prop :=
  ∀ (S : Finset (Fin n × Fin n)), S.card ≤ k → ∀ (a : Fin n × Fin n → ZMod 2),
    (∑ A : Matrix (Fin n) (Fin n) (ZMod 2),
        if ∀ p ∈ S, A p.1 p.2 = a p then μ A else 0) = ((2 : ℝ) ^ S.card)⁻¹

/-- Group convolution `(μ * ν)(z) = ∑_x μ(x) ν(z - x)` (law of independent sum over an additive
finite abelian group, in particular XOR sum over `𝔽₂`). -/
@[expose] def xorConv {G : Type*} [Fintype G] [AddCommGroup G] (μ ν : G → ℝ) (z : G) : ℝ :=
  ∑ x : G, μ x * ν (z - x)

/-- Iterated independent XOR convolution of a `d`-tuple of distributions. -/
@[expose] def xorConvFin {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] :
    {d : ℕ} → (Fin d → G → ℝ) → (G → ℝ)
  | 0, _ => fun z => if z = 0 then 1 else 0
  | _ + 1, μs => xorConv (μs 0) (xorConvFin (fun i => μs i.succ))

/-- `d`-fold independent XOR power `X₁ + ⋯ + X_d` of a distribution `μ`. -/
@[expose] def xorConvPow {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (μ : G → ℝ) (d : ℕ) : G → ℝ :=
  xorConvFin (fun _ : Fin d => μ)

/-- Outer product `u vᵀ` of two binary vectors in `𝔽₂^n`. -/
@[expose] def outerProd {n : ℕ} (u v : Fin n → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => u i * v j

/-! ### `ZMod 2` and `signBit` Lemmas -/

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Over `ZMod 2`, `a + b = 0` implies `a = b`. -/
theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b :=
  (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) a b h

/-- Over `ZMod 2`, every nonzero element equals `1`. -/
theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · exact absurd rfl ha
  · rfl

/-- Over `ZMod 2`, `a + a = 0`. -/
@[simp] theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

/-- Over `ZMod 2`, negation is the identity. -/
theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

/-- Over `ZMod 2`, subtraction equals addition. -/
theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

/-- Summing over `ZMod 2` evaluates at `0` and `1`. -/
theorem sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    (∑ b : ZMod 2, f b) = f 0 + f 1 :=
  Fin.sum_univ_two f

@[simp] theorem signBit_zero : signBit 0 = 1 := by
  simp only [signBit, ↓reduceIte]

@[simp] theorem signBit_one : signBit 1 = -1 := by
  simp only [signBit, one_ne_zero, ↓reduceIte]

/-- `signBit` is a group homomorphism from `(ZMod 2, +)` to `(ℝ, *)`. -/
theorem signBit_add (a b : ZMod 2) : signBit (a + b) = signBit a * signBit b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp only [add_zero, signBit_zero, mul_one]
  · simp only [zero_add, signBit_one, signBit_zero, one_mul]
  · simp only [add_zero, signBit_one, signBit_zero, mul_one]
  · simp only [h11, signBit_zero, signBit_one, mul_neg, mul_one, neg_neg]

theorem signBit_neg (a : ZMod 2) : signBit (-a) = signBit a := by
  rw [zmod2_neg_eq]

@[simp] theorem signBit_mul_self (a : ZMod 2) : signBit a * signBit a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num

@[simp] theorem signBit_sq (a : ZMod 2) : signBit a ^ 2 = 1 := by
  rw [sq, signBit_mul_self]

@[simp] theorem abs_signBit (a : ZMod 2) : |signBit a| = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num

/-- `signBit` turns finite sums over `ZMod 2` into products. -/
theorem signBit_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signBit (∑ i ∈ s, f i) = ∏ i ∈ s, signBit (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, signBit_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, signBit_add, ih]

/-- Character orthogonality on a single bit `ZMod 2`. -/
theorem sum_signBit_mul_zmod2 (c : ZMod 2) :
    (∑ b : ZMod 2, signBit (c * b)) = if c = 0 then 2 else 0 := by
  rw [sum_zmod2]
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp only [zero_mul, signBit_zero, ↓reduceIte]
    norm_num
  · simp only [one_mul, mul_zero, signBit_zero, signBit_one, one_ne_zero, ↓reduceIte,
      add_neg_cancel]

/-- Character orthogonality on `α → ZMod 2`. -/
theorem sum_signBit_vecInner {α : Type*} [Fintype α] [DecidableEq α] (c : α → ZMod 2) :
    (∑ x : α → ZMod 2, signBit (vecInner c x)) =
      if c = 0 then (2 : ℝ) ^ Fintype.card α else 0 := by
  have h1 : (∑ x : α → ZMod 2, signBit (vecInner c x)) =
      ∏ a : α, ∑ b : ZMod 2, signBit (c a * b) := by
    calc (∑ x : α → ZMod 2, signBit (vecInner c x))
        = ∑ x : α → ZMod 2, ∏ a : α, signBit (c a * x a) :=
            Finset.sum_congr rfl fun x _ => signBit_sum Finset.univ (fun a => c a * x a)
      _ = ∏ a : α, ∑ b : ZMod 2, signBit (c a * b) :=
            (Fintype.prod_sum (fun a b => signBit (c a * b))).symm
  rw [h1]
  simp_rw [sum_signBit_mul_zmod2]
  by_cases hc : c = 0
  · subst hc
    simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ]
  · simp only [hc, ↓reduceIte]
    have hex : ∃ a : α, c a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (funext hall)
    rcases hex with ⟨a, ha⟩
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp only [ha, ↓reduceIte])

/-! ### Inner Product, Cardinality, Weight, and Rigidity Helpers -/

theorem vecInner_comm {α : Type*} [Fintype α] (x y : α → ZMod 2) :
    vecInner x y = vecInner y x :=
  Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

@[simp] theorem vecInner_zero_left {α : Type*} [Fintype α] (x : α → ZMod 2) :
    vecInner 0 x = 0 := by
  simp only [vecInner, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

@[simp] theorem vecInner_zero_right {α : Type*} [Fintype α] (x : α → ZMod 2) :
    vecInner x 0 = 0 := by
  simp only [vecInner, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

theorem vecInner_add_left {α : Type*} [Fintype α] (x y z : α → ZMod 2) :
    vecInner (x + y) z = vecInner x z + vecInner y z := by
  simp only [vecInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem vecInner_add_right {α : Type*} [Fintype α] (x y z : α → ZMod 2) :
    vecInner x (y + z) = vecInner x y + vecInner x z := by
  simp only [vecInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem matInner_add_right {n : ℕ} (M A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matInner M (A + B) = matInner M A + matInner M B := by
  simp only [matInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem matInner_zero_left {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matInner 0 A = 0 := by
  simp only [matInner, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]

theorem matInner_mul_left_adj {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (U : Matrix (Fin n) (Fin r) (ZMod 2))
    (V : Matrix (Fin r) (Fin n) (ZMod 2)) :
    matInner M (U * V) = ∑ p : Fin r × Fin n, (U.transpose * M) p.1 p.2 * V p.1 p.2 := by
  simp only [matInner, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  calc (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin r, M i j * (U i k * V k j))
      = ∑ i : Fin n, ∑ k : Fin r, ∑ j : Fin n, M i j * (U i k * V k j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin r, ∑ i : Fin n, ∑ j : Fin n, M i j * (U i k * V k j) := Finset.sum_comm
    _ = ∑ k : Fin r, ∑ j : Fin n, ∑ i : Fin n, M i j * (U i k * V k j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin r, ∑ j : Fin n, (∑ i : Fin n, U i k * M i j) * V k j :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring

theorem matInner_mul_right {n m : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (X : Matrix (Fin n) (Fin m) (ZMod 2)) (G : Matrix (Fin m) (Fin n) (ZMod 2)) :
    matInner M (X * G) = ∑ i : Fin n, ∑ k : Fin m, (M * G.transpose) i k * X i k := by
  simp only [matInner, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ j : Fin n, M i j * ∑ k : Fin m, X i k * G k j
      = ∑ j : Fin n, ∑ k : Fin m, M i j * (X i k * G k j) :=
          Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
    _ = ∑ k : Fin m, ∑ j : Fin n, M i j * (X i k * G k j) := Finset.sum_comm
    _ = ∑ k : Fin m, (∑ j : Fin n, M i j * G k j) * X i k :=
          Finset.sum_congr rfl fun k _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring

theorem matInner_transpose_mul {n m : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (G : Matrix (Fin m) (Fin n) (ZMod 2)) (Y : Matrix (Fin m) (Fin n) (ZMod 2)) :
    matInner M (G.transpose * Y) = ∑ k : Fin m, ∑ j : Fin n, (G * M) k j * Y k j := by
  rw [matInner_mul_left_adj M G.transpose Y, Matrix.transpose_transpose, Fintype.sum_prod_type]

/-- Summing a function weighted by fiber cardinalities equals summing its pullback. -/
theorem sum_card_filter_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (f : β → ℝ) :
    (∑ b : β, ((Finset.univ.filter fun a : α => g a = b).card : ℝ) * f b) =
      ∑ a : α, f (g a) := by
  calc (∑ b : β, ((Finset.univ.filter fun a : α => g a = b).card : ℝ) * f b)
      = ∑ b : β, ∑ _a ∈ Finset.univ.filter (fun a : α => g a = b), f b :=
          Finset.sum_congr rfl fun b _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a : α => g a = b), f (g a) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => by
            rw [(Finset.mem_filter.mp ha).2]
    _ = ∑ a : α, f (g a) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (fun a => f (g a))

/-- The space `Matrix (Fin m) (Fin n) (ZMod 2)` has cardinality `2 ^ (m * n)`. -/
theorem card_matrix_zmod2 (m n : ℕ) :
    Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) = 2 ^ (m * n) := by
  change Fintype.card (Fin m → Fin n → ZMod 2) = 2 ^ (m * n)
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
  rw [mul_comm]

/-- Entry-wise Hamming weight `Matrix.diffCount A 0` expressed as a filtered `Finset` card. -/
theorem diffCount_zero_eq_card_filter {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix.diffCount A 0 = (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0).card :=
  Matrix.diffCount_eq_card_filter A 0

/-- `Matrix.diffCount A 0` is at most `n * n`. -/
theorem diffCount_zero_le_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix.diffCount A 0 ≤ n * n := by
  simpa only [Fintype.card_fin] using Matrix.diffCount_le_card A 0

/-- `Matrix.diffCount A 0` equals the sum of column Hamming weights `hammingNorm`. -/
theorem diffCount_zero_eq_sum_col {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix.diffCount M 0 = ∑ j : Fin n, hammingNorm (fun i : Fin n => M i j) := by
  rw [diffCount_zero_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hammingNorm, Finset.card_filter]

/-- `Matrix.diffCount (A - B) 0 = Matrix.diffCount A B`. -/
theorem diffCount_sub_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix.diffCount (A - B) 0 = Matrix.diffCount A B := by
  rw [Matrix.diffCount_eq_card_filter, Matrix.diffCount_eq_card_filter]
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  simp only [Matrix.sub_apply, Matrix.zero_apply, sub_ne_zero]

/-- Subadditivity of entry-wise Hamming weight `Matrix.diffCount · 0`. -/
theorem diffCount_zero_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix.diffCount (A + B) 0 ≤ Matrix.diffCount A 0 + Matrix.diffCount B 0 := by
  rw [diffCount_zero_eq_card_filter, diffCount_zero_eq_card_filter, diffCount_zero_eq_card_filter]
  have hsub : (Finset.univ.filter fun p : Fin n × Fin n => (A + B) p.1 p.2 ≠ 0) ⊆
      (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0) ∪
      (Finset.univ.filter fun p : Fin n × Fin n => B p.1 p.2 ≠ 0) := by
    intro p hp
    have hp' : A p.1 p.2 + B p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    push Not at h
    exact hp' (by rw [h.1, h.2, add_zero])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- `A.rigidity r ≤ s` iff `A` decomposes as `L + E` with `L.rank ≤ r` and `diffCount E 0 ≤ s`. -/
theorem rigidity_le_iff_diffCount {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} {r s : ℕ} :
    A.rigidity r ≤ s ↔
      ∃ L : Matrix (Fin n) (Fin n) (ZMod 2), L.rank ≤ r ∧ Matrix.diffCount (A - L) 0 ≤ s := by
  constructor
  · intro h
    obtain ⟨L, hLr, hAL⟩ := Matrix.exists_rigidity_eq A r
    exact ⟨L, hLr, by rw [diffCount_sub_zero, hAL]; exact h⟩
  · rintro ⟨L, hLr, hAL⟩
    rw [diffCount_sub_zero] at hAL
    exact (Matrix.rigidity_le hLr).trans hAL

/-- Subadditivity of `Matrix.rigidity` under matrix addition over `ZMod 2`. -/
theorem rigidity_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2))
    {r₁ r₂ s₁ s₂ : ℕ} (hA : A.rigidity r₁ ≤ s₁) (hB : B.rigidity r₂ ≤ s₂) :
    (A + B).rigidity (r₁ + r₂) ≤ s₁ + s₂ := by
  rw [rigidity_le_iff_diffCount] at hA hB ⊢
  rcases hA with ⟨LA, hLA, hEA⟩
  rcases hB with ⟨LB, hLB, hEB⟩
  refine ⟨LA + LB, (Matrix.rank_add_le LA LB).trans (Nat.add_le_add hLA hLB), ?_⟩
  have hsub : A + B - (LA + LB) = (A - LA) + (B - LB) := by abel
  rw [hsub]
  exact (diffCount_zero_add_le (A - LA) (B - LB)).trans (Nat.add_le_add hEA hEB)

/-- The product of an `n × m` and an `m × n` matrix has rank at most `m`. -/
theorem rank_mul_le_middle {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (A * B).rank ≤ m :=
  (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)

/-- Every nonzero `n × n` matrix has rank at least `1`. -/
theorem rank_pos_of_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hM : M ≠ 0) :
    1 ≤ M.rank := by
  have hne : M.rank ≠ 0 := mt Matrix.rank_eq_zero_iff.mp hM
  omega

/-- An outer product `u vᵀ` of nonzero vectors over `ZMod 2` has rank `1`. -/
theorem outerProd_rank {n : ℕ} {u v : Fin n → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    (outerProd u v).rank = 1 := by
  have hv_ex : ∃ j : Fin n, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hv_ex with ⟨j0, hj0⟩
  have hvj0 : v j0 = 1 := zmod2_eq_one_of_ne_zero hj0
  have hrange : LinearMap.range (outerProd u v).mulVecLin = Submodule.span (ZMod 2) {u} := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hmul : (outerProd u v).mulVecLin x = (∑ j : Fin n, v j * x j) • u := by
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, outerProd, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single j0 1, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, outerProd, Matrix.of_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hvj0]
  rw [← Matrix.finrank_range_mulVecLin, hrange]
  exact finrank_span_singleton hu

/-! ### XOR Convolution and Fourier Lemmas -/

/-- The Dirac mass at `0` is a probability distribution. -/
theorem isProbDist_dirac {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] :
    IsProbDist (fun z : G => if z = 0 then (1 : ℝ) else 0) := by
  constructor
  · intro z
    dsimp only
    split_ifs <;> norm_num
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- XOR convolution preserves probability distributions. -/
theorem isProbDist_xorConv {G : Type*} [Fintype G] [AddCommGroup G]
    {μ ν : G → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    IsProbDist (xorConv μ ν) := by
  constructor
  · intro z
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (hν.1 (z - x))
  · calc ∑ z : G, xorConv μ ν z
        = ∑ x : G, ∑ z : G, μ x * ν (z - x) := Finset.sum_comm
      _ = ∑ x : G, μ x * ∑ z : G, ν (z - x) :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
      _ = ∑ x : G, μ x * 1 :=
            Finset.sum_congr rfl fun x _ =>
              congrArg (μ x * ·) ((Equiv.sum_comp (Equiv.subRight x) ν).trans hν.2)
      _ = 1 := by simp only [mul_one]; exact hμ.2

/-- Iterated XOR convolution preserves probability distributions. -/
theorem isProbDist_xorConvFin {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] :
    ∀ {d : ℕ} {μs : Fin d → G → ℝ}, (∀ i : Fin d, IsProbDist (μs i)) →
      IsProbDist (xorConvFin μs)
  | 0, _, _ => isProbDist_dirac
  | _ + 1, _, h => isProbDist_xorConv (h 0) (isProbDist_xorConvFin fun i => h i.succ)

/-- `d`-fold XOR power preserves probability distributions. -/
theorem isProbDist_xorConvPow {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    {μ : G → ℝ} (hμ : IsProbDist μ) (d : ℕ) : IsProbDist (xorConvPow μ d) :=
  isProbDist_xorConvFin fun _ => hμ

/-- Convolution on the right with the Dirac mass at `0` is the identity. -/
theorem xorConv_dirac_right {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (μ : G → ℝ) : xorConv μ (fun z => if z = 0 then (1 : ℝ) else 0) = μ := by
  funext z
  simp only [xorConv, sub_eq_zero]
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte, mul_one]
  · intro x _ hxz
    simp only [Ne.symm hxz, ↓reduceIte, mul_zero]
  · intro hz
    exact absurd (Finset.mem_univ z) hz

/-- Every element in the support of `xorConv μ ν` is a sum from `supp(μ)` and `supp(ν)`. -/
theorem exists_add_of_xorConv_ne_zero {G : Type*} [Fintype G] [AddCommGroup G]
    {μ ν : G → ℝ} {z : G} (h : xorConv μ ν z ≠ 0) :
    ∃ x y : G, μ x ≠ 0 ∧ ν y ≠ 0 ∧ x + y = z := by
  have hex : ∃ x ∈ (Finset.univ : Finset G), μ x * ν (z - x) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h (Finset.sum_eq_zero hall)
  rcases hex with ⟨x, _, hx⟩
  exact ⟨x, z - x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx, add_sub_cancel x z⟩

/-- Vector Fourier coefficients multiply under XOR convolution. -/
theorem vecFourier_xorConv {α : Type*} [Fintype α] [DecidableEq α]
    (μ ν : (α → ZMod 2) → ℝ) (γ : α → ZMod 2) :
    vecFourier (xorConv μ ν) γ = vecFourier μ γ * vecFourier ν γ := by
  simp only [vecFourier, xorConv]
  calc ∑ z, (∑ x, μ x * ν (z - x)) * signBit (vecInner γ z)
      = ∑ z, ∑ x, μ x * ν (z - x) * signBit (vecInner γ z) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_mul ..
    _ = ∑ x, ∑ z, μ x * ν (z - x) * signBit (vecInner γ z) := Finset.sum_comm
    _ = ∑ x, (μ x * signBit (vecInner γ x)) *
          ∑ z, ν (z - x) * signBit (vecInner γ (z - x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hsb : signBit (vecInner γ z) =
              signBit (vecInner γ x) * signBit (vecInner γ (z - x)) := by
            conv_lhs => rw [← add_sub_cancel x z]
            rw [vecInner_add_right, signBit_add]
          rw [hsb]; ring
    _ = ∑ x, (μ x * signBit (vecInner γ x)) * ∑ y, ν y * signBit (vecInner γ y) :=
          Finset.sum_congr rfl fun x _ =>
            congrArg _ (Equiv.sum_comp (Equiv.subRight x) (fun y => ν y * signBit (vecInner γ y)))
    _ = (∑ x, μ x * signBit (vecInner γ x)) * ∑ y, ν y * signBit (vecInner γ y) :=
          (Finset.sum_mul ..).symm

/-- Matrix Fourier coefficients multiply under XOR convolution. -/
theorem matFourier_xorConv {n : ℕ}
    (μ ν : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matFourier (xorConv μ ν) M = matFourier μ M * matFourier ν M := by
  simp only [matFourier, xorConv]
  calc ∑ z, (∑ x, μ x * ν (z - x)) * signBit (matInner M z)
      = ∑ z, ∑ x, μ x * ν (z - x) * signBit (matInner M z) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_mul ..
    _ = ∑ x, ∑ z, μ x * ν (z - x) * signBit (matInner M z) := Finset.sum_comm
    _ = ∑ x, (μ x * signBit (matInner M x)) *
          ∑ z, ν (z - x) * signBit (matInner M (z - x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hsb : signBit (matInner M z) =
              signBit (matInner M x) * signBit (matInner M (z - x)) := by
            conv_lhs => rw [← add_sub_cancel x z]
            rw [matInner_add_right, signBit_add]
          rw [hsb]; ring
    _ = ∑ x, (μ x * signBit (matInner M x)) * ∑ y, ν y * signBit (matInner M y) :=
          Finset.sum_congr rfl fun x _ =>
            congrArg _ (Equiv.sum_comp (Equiv.subRight x) (fun y => ν y * signBit (matInner M y)))
    _ = (∑ x, μ x * signBit (matInner M x)) * ∑ y, ν y * signBit (matInner M y) :=
          (Finset.sum_mul ..).symm

@[simp] theorem matFourier_zero {n : ℕ} {μ : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ}
    (hμ : IsProbDist μ) : matFourier μ 0 = 1 := by
  simp only [matFourier, matInner_zero_left, signBit_zero, mul_one]
  exact hμ.2

@[simp] theorem vecFourier_zero {α : Type*} [Fintype α] [DecidableEq α]
    {μ : (α → ZMod 2) → ℝ} (hμ : IsProbDist μ) : vecFourier μ 0 = 1 := by
  simp only [vecFourier, vecInner_zero_left, signBit_zero, mul_one]
  exact hμ.2

theorem abs_matFourier_le_one {n : ℕ} {μ : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ}
    (hμ : IsProbDist μ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    |matFourier μ M| ≤ 1 := by
  calc |matFourier μ M|
      ≤ ∑ A, |μ A * signBit (matInner M A)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ A, μ A := Finset.sum_congr rfl fun A _ => by
          rw [abs_mul, abs_of_nonneg (hμ.1 A), abs_signBit, mul_one]
    _ = 1 := hμ.2

/-! ### Canonical `PMF` and `Cslib.BitString.IsSmallBias` Bridge -/

/-- Convert a real-valued `IsProbDist` on a finite type into a Mathlib `PMF`. -/
@[expose] noncomputable def toPMF {α : Type*} [Fintype α] (μ : α → ℝ) (hμ : IsProbDist μ) :
    PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (μ a)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hμ.1 a), hμ.2, ENNReal.ofReal_one]

@[simp] theorem toPMF_apply_toReal {α : Type*} [Fintype α] (μ : α → ℝ) (hμ : IsProbDist μ)
    (a : α) : ((toPMF μ hμ) a).toReal = μ a := by
  simp only [toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hμ.1 a)]

/-- Pushforward of a `ZMod 2` matrix distribution to a `PMF` on `Fin n × Fin n → Bool`. -/
@[expose] noncomputable def toBitMatrixPMF {n : ℕ} (μ : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ)
    (hμ : IsProbDist μ) : PMF (Fin n × Fin n → Bool) :=
  (toPMF μ hμ).map fun A p => decide (A p.1 p.2 = 1)

private theorem signBit_eq_signVal_decide (b : ZMod 2) :
    signBit b = Cslib.BitString.signVal (decide (b = 1)) := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [Cslib.BitString.signVal]

/-- The `Cslib.BitString.bias` of `toBitMatrixPMF μ hμ` at a coordinate subset `S` equals the
matrix Fourier coefficient `matFourier μ (1_S)`. -/
theorem bias_toBitMatrixPMF {n : ℕ} (μ : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ) (hμ : IsProbDist μ)
    (S : Finset (Fin n × Fin n)) :
    Cslib.BitString.bias (toBitMatrixPMF μ hμ) S =
      matFourier μ (Matrix.of fun i j => if (i, j) ∈ S then 1 else 0) := by
  rw [toBitMatrixPMF, Cslib.BitString.bias_map]
  simp only [toPMF_apply_toReal, matFourier]
  refine Finset.sum_congr rfl fun A _ => congrArg (μ A * ·) ?_
  rw [Cslib.BitString.chi_eq_prod_signVal]
  have hinner : matInner (Matrix.of fun i j => if (i, j) ∈ S then 1 else 0) A =
      ∑ p ∈ S, A p.1 p.2 := by
    simp only [matInner, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n => if p ∈ S then A p.1 p.2 else 0)]
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hinner, signBit_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  exact (signBit_eq_signVal_decide (A p.1 p.2)).symm

/-- Matrix `ε`-bias `IsEpsBiasedMat μ ε` is equivalent to canonical `Cslib.BitString.IsSmallBias`
for the pushed-forward `PMF (Fin n × Fin n → Bool)`. -/
theorem isSmallBias_toBitMatrixPMF_iff {n : ℕ} {μ : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ}
    (hμ : IsProbDist μ) {ε : ℝ} :
    Cslib.BitString.IsSmallBias ε (toBitMatrixPMF μ hμ) ↔ IsEpsBiasedMat μ ε := by
  constructor
  · intro h M hM
    let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => M p.1 p.2 ≠ 0
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hM
      ext i j
      by_contra hij
      have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    have hMeq : (Matrix.of fun i j => if (i, j) ∈ S then (1 : ZMod 2) else 0) = M := by
      ext i j
      simp only [Matrix.of_apply, S, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h0
      · exact (zmod2_eq_one_of_ne_zero h0).symm
      · push Not at h0; exact h0.symm
    have hb := h S hSne
    rw [bias_toBitMatrixPMF, hMeq] at hb
    exact hb
  · intro h S hSne
    rw [bias_toBitMatrixPMF]
    refine h _ ?_
    obtain ⟨⟨i, j⟩, hij⟩ := hSne
    intro h0
    have := congrFun (congrFun h0 i) j
    simp only [Matrix.of_apply, hij, ↓reduceIte, Matrix.zero_apply, one_ne_zero] at this

end Cslib.GoldreichTalRigidity
