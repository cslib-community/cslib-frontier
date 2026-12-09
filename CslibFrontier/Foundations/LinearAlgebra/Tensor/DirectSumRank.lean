/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Order.Lattice.Nat
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Indicator

/-!
# Zero-`Real` Direct Sums of Matrix-Multiplication Tensors and Tensor Rank

Shared strictly zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
definitions and basic lemmas for sigma-typed direct sums of rectangular matrix-multiplication
tensors (`dsumMM`) and minimum bilinear tensor rank (`tensorRank`), reused across
`Foundations.LinearAlgebra.Tensor.SchonhageASI`,
`Foundations.LinearAlgebra.Tensor.GroupAlgebraMM`, and
`Computability.Circuit.Arithmetic.MatrixMultiplication.BilinearOmegaAndDirectSum`.

## Main definitions

* `Cslib.Tensor.dsumMM`: sigma-typed direct sum of a family of matrix-multiplication tensors
  `⟨a i, b i, c i⟩`.
* `Cslib.Tensor.tensorRank`: minimum bilinear rank `R_K(T)` of an order-3 tensor over a commutative
  semiring.

## Main results

* `Cslib.Tensor.dsumMM_apply`, `Cslib.Tensor.dsumMM_apply_same`: pointwise formulas for `dsumMM`.
* `Cslib.Tensor.rank_card_mul_card`: every finite tensor `T : Tensor R X Y Z` has rank at most
  `|X| * |Y|`.
* `Cslib.Tensor.rank_tensorRank`, `Cslib.Tensor.tensorRank_le_of_rank`,
  `Cslib.Tensor.tensorRank_le_of_isRestriction`: attainment, upper bound, and restriction
  monotonicity for `tensorRank`.
* `Cslib.Tensor.rank_dsumMM`: rank subadditivity across blocks of `dsumMM`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Tensor

open Matrix Finset

/-! ### Direct sums of matrix-multiplication tensors -/

/-- Direct sum of a family of matrix-multiplication tensors `⟨a i, b i, c i⟩` indexed by
`Σ i : ι, Fin (a i) × Fin (b i)` on the left, `Σ i : ι, Fin (b i) × Fin (c i)` on the right, and
`Σ i : ι, Fin (a i) × Fin (c i)` on the output. -/
@[expose] def dsumMM {R : Type*} [Zero R] [One R] {ι : Type*} [DecidableEq ι]
    (a b c : ι → ℕ) :
    Tensor R (Σ i : ι, Fin (a i) × Fin (b i))
             (Σ i : ι, Fin (b i) × Fin (c i))
             (Σ i : ι, Fin (a i) × Fin (c i))
  | ⟨i, (p₁, q₁)⟩, ⟨j, (q₂, r₁)⟩, ⟨k, (p₂, r₂)⟩ =>
      if i = j ∧ j = k ∧ p₁.val = p₂.val ∧ q₁.val = q₂.val ∧ r₁.val = r₂.val then 1 else 0

@[simp] theorem dsumMM_apply {R : Type*} [Zero R] [One R] {ι : Type*} [DecidableEq ι]
    (a b c : ι → ℕ) (i j k : ι) (p₁ : Fin (a i)) (q₁ : Fin (b i))
    (q₂ : Fin (b j)) (r₁ : Fin (c j)) (p₂ : Fin (a k)) (r₂ : Fin (c k)) :
    dsumMM (R := R) a b c ⟨i, (p₁, q₁)⟩ ⟨j, (q₂, r₁)⟩ ⟨k, (p₂, r₂)⟩ =
      if i = j ∧ j = k ∧ p₁.val = p₂.val ∧ q₁.val = q₂.val ∧ r₁.val = r₂.val then 1 else 0 :=
  rfl

theorem dsumMM_apply_same {R : Type*} [Zero R] [One R] {ι : Type*} [DecidableEq ι]
    (a b c : ι → ℕ) (i : ι) (u : Fin (a i) × Fin (b i))
    (v : Fin (b i) × Fin (c i)) (w : Fin (a i) × Fin (c i)) :
    dsumMM (R := R) a b c ⟨i, u⟩ ⟨i, v⟩ ⟨i, w⟩ = mm (a i) (b i) (c i) u v w := by
  obtain ⟨p₁, q₁⟩ := u
  obtain ⟨q₂, r₁⟩ := v
  obtain ⟨p₂, r₂⟩ := w
  simp only [dsumMM_apply, mm_apply, true_and, Fin.ext_iff]

/-! ### Minimum bilinear tensor rank -/

/-- Minimum bilinear rank `R_R(T)` of an order-3 tensor `T` over a commutative semiring.
By the `Nat.sInf ∅ = 0` convention, this returns `0` if no finite-rank decomposition exists;
every tensor on finite index types `X, Y` has finite rank (`rank_card_mul_card`,
`rank_tensorRank`). -/
@[expose] noncomputable def tensorRank {R X Y Z : Type*} [CommSemiring R]
    (T : Tensor R X Y Z) : ℕ :=
  sInf {r : ℕ | Rank r T}

/-- Every finite order-3 tensor `T : Tensor R X Y Z` has rank at most `|X| * |Y|`. -/
theorem rank_card_mul_card {R X Y Z : Type*} [CommSemiring R]
    [Fintype X] [Fintype Y] (T : Tensor R X Y Z) :
    Rank (Fintype.card X * Fintype.card Y) T :=
  rank_of_factors_left_mid id id T

/-- `tensorRank T` is achieved by a bilinear decomposition. -/
theorem rank_tensorRank {R X Y Z : Type*} [CommSemiring R]
    [Finite X] [Finite Y] (T : Tensor R X Y Z) :
    Rank (tensorRank T) T := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact show tensorRank T ∈ {r : ℕ | Rank r T} from
    Nat.sInf_mem ⟨Fintype.card X * Fintype.card Y, rank_card_mul_card T⟩

/-- Any rank witness bounds `tensorRank T` from above. -/
theorem tensorRank_le_of_rank {R X Y Z : Type*} [CommSemiring R]
    {T : Tensor R X Y Z} {r : ℕ}
    (h : Rank r T) : tensorRank T ≤ r :=
  Nat.sInf_le h

/-- Tensor rank is monotone under tensor restriction. -/
theorem tensorRank_le_of_isRestriction {R X Y Z X' Y' Z' : Type*} [CommSemiring R]
    [Fintype X'] [Fintype Y'] [Fintype Z'] {T : Tensor R X Y Z} {S : Tensor R X' Y' Z'}
    (h : IsRestriction T S) : tensorRank T ≤ tensorRank S :=
  tensorRank_le_of_rank ((rank_tensorRank S).of_isRestriction h)

/-- Block-diagonal bilinear rank witness for `dsumMM`: if each block `mm (a i) (b i) (c i)` has
rank at most `r i`, then `dsumMM a b c` has rank at most `∑ i, r i`. -/
theorem rank_dsumMM {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {a b c r : ι → ℕ} (hr : ∀ i : ι, Rank (r i) (mm (a i) (b i) (c i) : Tensor R _ _ _)) :
    Rank (∑ i : ι, r i) (dsumMM (R := R) a b c) := by
  classical
  choose α β γ hαβγ using hr
  let eqv : (Σ i : ι, Fin (r i)) ≃ Fin (∑ i : ι, r i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let A : Matrix (Fin (∑ i : ι, r i)) (Σ i : ι, Fin (a i) × Fin (b i)) R :=
    Matrix.of fun t ⟨i, u⟩ =>
      if h : (eqv.symm t).1 = i then α i (h ▸ (eqv.symm t).2) u else 0
  let B : Matrix (Fin (∑ i : ι, r i)) (Σ j : ι, Fin (b j) × Fin (c j)) R :=
    Matrix.of fun t ⟨j, v⟩ =>
      if h : (eqv.symm t).1 = j then β j (h ▸ (eqv.symm t).2) v else 0
  let C : Matrix (Σ k : ι, Fin (a k) × Fin (c k)) (Fin (∑ i : ι, r i)) R :=
    Matrix.of fun ⟨k, w⟩ t =>
      if h : (eqv.symm t).1 = k then γ k w (h ▸ (eqv.symm t).2) else 0
  refine ⟨A, B, C, ?_⟩
  funext ⟨i, u⟩ ⟨j, v⟩ ⟨k, w⟩
  rw [restrict_unit]
  refine (Fintype.sum_equiv eqv.symm _
    (fun s : Σ l : ι, Fin (r l) =>
      (if h1 : s.1 = i then α i (h1 ▸ s.2) u else 0) *
      (if h2 : s.1 = j then β j (h2 ▸ s.2) v else 0) *
      (if h3 : s.1 = k then γ k w (h3 ▸ s.2) else 0)) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      rw [Fintype.sum_eq_single i]
      · simp only [↓reduceDIte]
        have hpt := congrFun (congrFun (congrFun (hαβγ i) u) v) w
        rw [restrict_unit] at hpt
        rw [hpt]
        exact (dsumMM_apply_same a b c i u v w).symm
      · intro l hl
        simp [hl]
    · rw [Finset.sum_eq_zero]
      · rcases u with ⟨p₁, q₁⟩; rcases v with ⟨q₂, r₁⟩; rcases w with ⟨p₂, r₂⟩
        simp [dsumMM_apply, hik]
      · intro l _
        by_cases hli : l = i
        · subst hli; simp [hik]
        · simp [hli]
  · rw [Finset.sum_eq_zero]
    · rcases u with ⟨p₁, q₁⟩; rcases v with ⟨q₂, r₁⟩; rcases w with ⟨p₂, r₂⟩
      simp [dsumMM_apply, hij]
    · intro l _
      by_cases hli : l = i
      · subst hli; simp [hij]
      · simp [hli]

end Cslib.Tensor

end
