/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.DirectProductDiscrepancy
public import CslibFrontier.Computability.Communication.SignRank
import CslibFrontier.Computability.Communication.SignRankMarginSeparation.SparseForster
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensor Powers and One-Sided Direct-Sum Theorem for `OR`-Composition

Develops spectral and `ℓ¹` tensor-power bounds for `Cslib.Communication.tensorPow`, defines the
`k`-fold `OR`-composition `orCompose`, and proves the general direct-sum lower bound
`oneSided_directSum_orCompose` via `oneSided_sparse_forster_bound`.

## Main definitions

* `Cslib.Communication.orCompose`: `k`-fold `OR`-composition of a two-party Boolean function.

## Main results

* `Cslib.Communication.tensorPow_sum_mulVec_sq_le`,
  `Cslib.Communication.tensorPow_abs_sum_mul_le`,
  `Cslib.Communication.tensorPow_sum_abs`: submultiplicative spectral and `ℓ¹` bounds for
  `tensorPow W k`.
* `Cslib.Communication.card_orCompose_true_le`: union bound on the `true`-support of
  `orCompose (k + 1) f`.
* `Cslib.Communication.oneSided_directSum_orCompose`: general `OR`-composition direct-sum theorem
  for `signRank (orCompose k f)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Matrix
open scoped BigOperators

public section

namespace Cslib.Communication

/-! ### Section 4: Spectral and `ℓ¹` Bounds for `tensorPow` -/

/-- Entrywise evaluation of `tensorPow W k`. -/
private theorem tensorPow_entry {α β : Type*} (W : Matrix α β ℝ) (k : ℕ)
    (x : Fin k → α) (y : Fin k → β) :
    tensorPow W k x y = ∏ i : Fin k, W (x i) (y i) :=
  rfl

/-- Successor step for matrix-vector multiplication by `tensorPow W (k + 1)`. -/
private theorem tensorPow_succ_mulVec {α β : Type*} [Fintype β]
    (W : Matrix α β ℝ) (k : ℕ) (q : (Fin (k + 1) → β) → ℝ) (a : α) (x : Fin k → α) :
    (tensorPow W (k + 1) *ᵥ q) (Fin.cons a x) =
      (W *ᵥ fun b => (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x) a := by
  let eB : (β × (Fin k → β)) ≃ (Fin (k + 1) → β) :=
    Fin.consEquiv (fun _ : Fin (k + 1) => β)
  simp only [Matrix.mulVec, dotProduct, tensorPow_entry]
  rw [← Equiv.sum_comp eB, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hprod : (∏ i : Fin (k + 1),
        W (Fin.cons (α := fun _ => α) a x i) (eB (b, y) i)) =
      W a b * ∏ i : Fin k, W (x i) (y i) := by
    rw [Fin.prod_univ_succ]
    simp only [eB, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  rw [hprod]
  simp only [eB, Fin.consEquiv_apply]
  ring

/-- Submultiplicativity of the `ℓ²` row-sum-of-squares operator bound under `tensorPow`. -/
theorem tensorPow_sum_mulVec_sq_le {α β : Type*} [Fintype α] [Fintype β]
    (W : Matrix α β ℝ) {lam : ℝ}
    (hW : ∀ q : β → ℝ, ∑ x : α, (W *ᵥ q) x ^ 2 ≤ lam ^ 2 * ∑ y : β, q y ^ 2) :
    ∀ (k : ℕ) (q : (Fin k → β) → ℝ),
      ∑ x : Fin k → α, (tensorPow W k *ᵥ q) x ^ 2 ≤
        (lam ^ k) ^ 2 * ∑ y : Fin k → β, q y ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro q
    simp only [pow_zero, one_pow, one_mul, Matrix.mulVec, dotProduct, tensorPow_entry,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
  | succ k ih =>
    intro q
    let eA : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) :=
      Fin.consEquiv (fun _ : Fin (k + 1) => α)
    let eB : (β × (Fin k → β)) ≃ (Fin (k + 1) → β) :=
      Fin.consEquiv (fun _ : Fin (k + 1) => β)
    rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
    have hstep1 : (∑ a : α, ∑ x : Fin k → α, (tensorPow W (k + 1) *ᵥ q) (eA (a, x)) ^ 2) ≤
        lam ^ 2 * ∑ b : β, ∑ x : Fin k → α,
          (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2 := by
      rw [sum_comm]
      calc (∑ x : Fin k → α, ∑ a : α, (tensorPow W (k + 1) *ᵥ q) (eA (a, x)) ^ 2)
          = ∑ x : Fin k → α, ∑ a : α,
              (W *ᵥ fun b => (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x) a ^ 2 :=
            sum_congr rfl fun x _ => sum_congr rfl fun a _ => by
              simp only [eA, Fin.consEquiv_apply, tensorPow_succ_mulVec]
        _ ≤ ∑ x : Fin k → α, lam ^ 2 * ∑ b : β,
              (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2 :=
            sum_le_sum fun x _ => hW _
        _ = lam ^ 2 * ∑ x : Fin k → α, ∑ b : β,
              (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2 := (mul_sum _ _ _).symm
        _ = lam ^ 2 * ∑ b : β, ∑ x : Fin k → α,
              (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2 := by rw [sum_comm]
    have hstep2 : (∑ b : β, ∑ x : Fin k → α,
          (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2) ≤
        (lam ^ k) ^ 2 * ∑ y : Fin (k + 1) → β, q y ^ 2 := by
      calc (∑ b : β, ∑ x : Fin k → α,
              (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2)
          ≤ ∑ b : β, (lam ^ k) ^ 2 * ∑ y : Fin k → β, q (Fin.cons b y) ^ 2 :=
            sum_le_sum fun b _ => ih _
        _ = (lam ^ k) ^ 2 * ∑ b : β, ∑ y : Fin k → β, q (Fin.cons b y) ^ 2 := (mul_sum _ _ _).symm
        _ = (lam ^ k) ^ 2 * ∑ y : Fin (k + 1) → β, q y ^ 2 := by
            congr 1
            rw [← Equiv.sum_comp eB, Fintype.sum_prod_type]
            exact sum_congr rfl fun b _ => sum_congr rfl fun y _ => by
              simp only [eB, Fin.consEquiv_apply]
    calc (∑ a : α, ∑ x : Fin k → α, (tensorPow W (k + 1) *ᵥ q) (eA (a, x)) ^ 2)
        ≤ lam ^ 2 * ∑ b : β, ∑ x : Fin k → α,
            (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2 := hstep1
      _ ≤ lam ^ 2 * ((lam ^ k) ^ 2 * ∑ y : Fin (k + 1) → β, q y ^ 2) :=
          mul_le_mul_of_nonneg_left hstep2 (sq_nonneg lam)
      _ = (lam ^ (k + 1)) ^ 2 * ∑ y : Fin (k + 1) → β, q y ^ 2 := by ring

/-- Bilinear spectral norm bound for `tensorPow W k` from the single-copy row-sum bound. -/
theorem tensorPow_abs_sum_mul_le {α β : Type*} [Fintype α] [Fintype β]
    (W : Matrix α β ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hW : ∀ q : β → ℝ, ∑ x : α, (W *ᵥ q) x ^ 2 ≤ lam ^ 2 * ∑ y : β, q y ^ 2)
    (k : ℕ) (p : (Fin k → α) → ℝ) (q : (Fin k → β) → ℝ) :
    |∑ x, ∑ y, p x * tensorPow W k x y * q y| ≤
      lam ^ k * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by
  have h1 := Matrix.abs_sum_mul_le_sqrt_mul_sqrt (tensorPow W k) p q
  have h2 := tensorPow_sum_mulVec_sq_le W hW k q
  have h3 : √(∑ x, (tensorPow W k *ᵥ q) x ^ 2) ≤ lam ^ k * √(∑ y, q y ^ 2) := by
    calc √(∑ x, (tensorPow W k *ᵥ q) x ^ 2)
        ≤ √((lam ^ k) ^ 2 * ∑ y, q y ^ 2) := Real.sqrt_le_sqrt h2
      _ = √((lam ^ k) ^ 2) * √(∑ y, q y ^ 2) := Real.sqrt_mul (sq_nonneg _) _
      _ = lam ^ k * √(∑ y, q y ^ 2) := by rw [Real.sqrt_sq (pow_nonneg hlam k)]
  calc |∑ x, ∑ y, p x * tensorPow W k x y * q y|
      ≤ √(∑ x, p x ^ 2) * √(∑ x, (tensorPow W k *ᵥ q) x ^ 2) := h1
    _ ≤ √(∑ x, p x ^ 2) * (lam ^ k * √(∑ y, q y ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = lam ^ k * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by ring

/-- Entrywise `ℓ¹` norm of `tensorPow W k` equals the `k`-th power of the `ℓ¹` norm of `W`. -/
theorem tensorPow_sum_abs {α β : Type*} [Fintype α] [Fintype β]
    (W : Matrix α β ℝ) (k : ℕ) :
    (∑ x : Fin k → α, ∑ y : Fin k → β, |tensorPow W k x y|) =
      (∑ a : α, ∑ b : β, |W a b|) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, tensorPow_entry, Finset.univ_eq_empty, Finset.prod_empty, abs_one]
    rw [Fintype.sum_unique, Fintype.sum_unique]
  | succ k ih =>
    let eA : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) :=
      Fin.consEquiv (fun _ : Fin (k + 1) => α)
    let eB : (β × (Fin k → β)) ≃ (Fin (k + 1) → β) :=
      Fin.consEquiv (fun _ : Fin (k + 1) => β)
    rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
    have hsplit : ∀ (a : α) (x : Fin k → α),
        (∑ y : Fin (k + 1) → β, |tensorPow W (k + 1) (eA (a, x)) y|) =
          (∑ b : β, |W a b|) * ∑ y : Fin k → β, |tensorPow W k x y| := by
      intro a x
      rw [← Equiv.sum_comp eB, Fintype.sum_prod_type, Finset.sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [tensorPow_entry, Fin.prod_univ_succ, eA, eB, Fin.consEquiv_apply, Fin.cons_zero,
        Fin.cons_succ, abs_mul]
    simp_rw [hsplit]
    calc (∑ a : α, ∑ x : Fin k → α, (∑ b : β, |W a b|) * ∑ y : Fin k → β, |tensorPow W k x y|)
        = (∑ a : α, ∑ b : β, |W a b|) * ∑ x : Fin k → α, ∑ y : Fin k → β, |tensorPow W k x y| := by
          rw [Finset.sum_mul]
          exact sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ a : α, ∑ b : β, |W a b|) ^ (k + 1) := by rw [ih, pow_succ']

/-! ### Section 5: `OR`-Composition and General Direct-Sum Theorem -/

/-- The `k`-fold `OR`-composition of a two-party Boolean function `f : X → Y → Bool`: outputs
`true` iff at least one of the `k` coordinates evaluates to `true`. -/
@[expose] def orCompose {X Y : Type*} (k : ℕ) (f : X → Y → Bool) :
    (Fin k → X) → (Fin k → Y) → Bool :=
  fun x y => decide (∃ i : Fin k, f (x i) (y i) = true)

/-- Characterization of `orCompose k f x y = true` as existence of a `true` coordinate. -/
theorem orCompose_eq_true_iff {X Y : Type*} {k : ℕ} {f : X → Y → Bool}
    {x : Fin k → X} {y : Fin k → Y} :
    orCompose k f x y = true ↔ ∃ i : Fin k, f (x i) (y i) = true := by
  simp only [orCompose, decide_eq_true_eq]

/-- Characterization of `orCompose k f x y = false` as all coordinates evaluating to `false`. -/
theorem orCompose_eq_false_iff {X Y : Type*} {k : ℕ} {f : X → Y → Bool}
    {x : Fin k → X} {y : Fin k → Y} :
    orCompose k f x y = false ↔ ∀ i : Fin k, f (x i) (y i) = false := by
  simp only [orCompose, decide_eq_false_iff_not, not_exists, Bool.not_eq_true]

/-- Base case (`k = 0`) for the `true`-support cardinality of `orCompose`. -/
private theorem card_orCompose_one_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) :
    #{p : (Fin 1 → X) × (Fin 1 → Y) | orCompose 1 f p.1 p.2 = true} =
      #{p : X × Y | f p.1 p.2 = true} := by
  classical
  refine Finset.card_bij (fun p _ => (p.1 0, p.2 0)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and, orCompose_eq_true_iff, Fin.exists_fin_one] at hp
    exact mem_filter.2 ⟨mem_univ _, hp⟩
  · intro p₁ _ p₂ _ h
    ext i
    · rw [Fin.eq_zero i]
      exact congrArg Prod.fst h
    · rw [Fin.eq_zero i]
      exact congrArg Prod.snd h
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    refine ⟨(fun _ => p.1, fun _ => p.2), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, orCompose_eq_true_iff, Fin.exists_fin_one, hp]

/-- Inductive step (`k + 2` from `k + 1`) for the union bound on `orCompose` `true`-entries. -/
private theorem card_orCompose_succ_le {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (k : ℕ) :
    #{p : (Fin (k + 2) → X) × (Fin (k + 2) → Y) | orCompose (k + 2) f p.1 p.2 = true} ≤
      #{p : X × Y | f p.1 p.2 = true} * (Fintype.card X * Fintype.card Y) ^ (k + 1) +
        (Fintype.card X * Fintype.card Y) *
          #{p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) |
            orCompose (k + 1) f p.1 p.2 = true} := by
  classical
  let eX : (X × (Fin (k + 1) → X)) ≃ (Fin (k + 2) → X) :=
    Fin.consEquiv (fun _ : Fin (k + 2) => X)
  let eY : (Y × (Fin (k + 1) → Y)) ≃ (Fin (k + 2) → Y) :=
    Fin.consEquiv (fun _ : Fin (k + 2) => Y)
  let e : ((X × Y) × ((Fin (k + 1) → X) × (Fin (k + 1) → Y))) ≃
      ((Fin (k + 2) → X) × (Fin (k + 2) → Y)) :=
    { toFun := fun q => (eX (q.1.1, q.2.1), eY (q.1.2, q.2.2))
      invFun := fun p => ((p.1 0, p.2 0), (Fin.tail p.1, Fin.tail p.2))
      left_inv := fun ⟨⟨a, b⟩, ⟨x, y⟩⟩ => by ext <;> simp [eX, eY, Fin.tail]
      right_inv := fun ⟨x, y⟩ => by
        ext i <;> refine Fin.cases ?_ ?_ i <;> simp [eX, eY, Fin.tail] }
  have hor : ∀ q : (X × Y) × ((Fin (k + 1) → X) × (Fin (k + 1) → Y)),
      orCompose (k + 2) f (e q).1 (e q).2 = true ↔
        f q.1.1 q.1.2 = true ∨ orCompose (k + 1) f q.2.1 q.2.2 = true := by
    intro ⟨⟨a, b⟩, ⟨x, y⟩⟩
    simp only [e, eX, eY, orCompose_eq_true_iff, Equiv.coe_fn_mk, Fin.consEquiv_apply,
      Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
  set S₁ : Finset ((X × Y) × ((Fin (k + 1) → X) × (Fin (k + 1) → Y))) :=
    (univ.filter fun ab : X × Y => f ab.1 ab.2 = true) ×ˢ univ
  set S₂ : Finset ((X × Y) × ((Fin (k + 1) → X) × (Fin (k + 1) → Y))) :=
    univ ×ˢ (univ.filter fun xy : (Fin (k + 1) → X) × (Fin (k + 1) → Y) =>
      orCompose (k + 1) f xy.1 xy.2 = true)
  have hbij : #{p : (Fin (k + 2) → X) × (Fin (k + 2) → Y) |
        orCompose (k + 2) f p.1 p.2 = true} = #(S₁ ∪ S₂) := by
    refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      have h' : orCompose (k + 2) f (e (e.symm p)).1 (e (e.symm p)).2 = true := by
        simpa only [Equiv.apply_symm_apply] using hp
      rw [hor] at h'
      rcases h' with h1 | h2
      · exact mem_union_left _ (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_univ _⟩)
      · exact mem_union_right _ (mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h2⟩⟩)
    · intro p₁ _ p₂ _ h
      exact e.symm.injective h
    · intro q hq
      refine ⟨e q, ?_, e.symm_apply_apply q⟩
      simp only [mem_filter, mem_univ, true_and, hor]
      rcases mem_union.1 hq with h1 | h2
      · exact Or.inl (mem_filter.1 (mem_product.1 h1).1).2
      · exact Or.inr (mem_filter.1 (mem_product.1 h2).2).2
  have hS1 : S₁.card = #{p : X × Y | f p.1 p.2 = true} *
      (Fintype.card X * Fintype.card Y) ^ (k + 1) := by
    simp only [S₁, card_product, card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, mul_pow]
  have hS2 : S₂.card = (Fintype.card X * Fintype.card Y) *
      #{p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) | orCompose (k + 1) f p.1 p.2 = true} := by
    simp only [S₂, card_product, card_univ, Fintype.card_prod]
  calc #{p : (Fin (k + 2) → X) × (Fin (k + 2) → Y) | orCompose (k + 2) f p.1 p.2 = true}
      = #(S₁ ∪ S₂) := hbij
    _ ≤ S₁.card + S₂.card := card_union_le S₁ S₂
    _ = #{p : X × Y | f p.1 p.2 = true} * (Fintype.card X * Fintype.card Y) ^ (k + 1) +
          (Fintype.card X * Fintype.card Y) *
            #{p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) |
              orCompose (k + 1) f p.1 p.2 = true} := by
        rw [hS1, hS2]

/-- Union bound on the number of `true` entries of `orCompose (k + 1) f`. -/
theorem card_orCompose_true_le {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) : ∀ k : ℕ,
      #{p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) | orCompose (k + 1) f p.1 p.2 = true} ≤
        (k + 1) * #{p : X × Y | f p.1 p.2 = true} * (Fintype.card X * Fintype.card Y) ^ k := by
  intro k
  induction k with
  | zero =>
    rw [card_orCompose_one_eq, pow_zero, mul_one, zero_add, one_mul]
  | succ k ih =>
    calc #{p : (Fin (k + 2) → X) × (Fin (k + 2) → Y) | orCompose (k + 2) f p.1 p.2 = true}
        ≤ #{p : X × Y | f p.1 p.2 = true} * (Fintype.card X * Fintype.card Y) ^ (k + 1) +
            (Fintype.card X * Fintype.card Y) *
              ((k + 1) * #{p : X × Y | f p.1 p.2 = true} *
                (Fintype.card X * Fintype.card Y) ^ k) :=
          (card_orCompose_succ_le f k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _)
      _ = (k + 2) * #{p : X × Y | f p.1 p.2 = true} *
            (Fintype.card X * Fintype.card Y) ^ (k + 1) := by
          rw [pow_succ']
          ring

/-- Real-valued union bound on the `true`-support of `orCompose k f` for `k ≥ 1`. -/
private theorem card_orCompose_true_real_ub {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) {k : ℕ} (hk : 1 ≤ k) :
    let N : ℝ := (Fintype.card X : ℝ) * Fintype.card Y
    let p₀ : ℝ := (#{p : X × Y | f p.1 p.2 = true} : ℝ) / N
    (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ) ≤
      (k : ℝ) * p₀ * N ^ k := by
  classical
  intro N p₀
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hNpos : 0 < N := mul_pos hXpos hYpos
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hcast : (#{p : (Fin (k' + 1) → X) × (Fin (k' + 1) → Y) |
        orCompose (k' + 1) f p.1 p.2 = true} : ℝ) ≤
      ((k' + 1 : ℕ) : ℝ) * (#{p : X × Y | f p.1 p.2 = true} : ℝ) * N ^ k' := by
    have h := (Nat.cast_le (α := ℝ)).2 (card_orCompose_true_le f k')
    simpa only [N, Nat.cast_mul, Nat.cast_pow] using h
  calc (#{p : (Fin (k' + 1) → X) × (Fin (k' + 1) → Y) |
          orCompose (k' + 1) f p.1 p.2 = true} : ℝ)
      ≤ ((k' + 1 : ℕ) : ℝ) * (#{p : X × Y | f p.1 p.2 = true} : ℝ) * N ^ k' := hcast
    _ = ((k' + 1 : ℕ) : ℝ) * p₀ * N ^ (k' + 1) := by
        simp only [p₀, pow_succ]
        rw [mul_assoc ((k' + 1 : ℕ) : ℝ) (_ / N), mul_comm (N ^ k') N, ← mul_assoc (_ / N),
          div_mul_cancel₀ _ hNpos.ne', ← mul_assoc]

/-- Positive `ℓ¹` mass bound on `tensorPow W k` over the `true`-support of `orCompose k f`. -/
private theorem tensorPow_pos_mass_ub {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (W : Matrix X Y ℝ) {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L)
    (hW_l1 : ∑ x : X, ∑ y : Y, |W x y| ≤ L * √((Fintype.card X : ℝ) * Fintype.card Y))
    (k : ℕ) :
    let N : ℝ := (Fintype.card X : ℝ) * Fintype.card Y
    (lam / L) ^ k *
        (∑ x : Fin k → X, ∑ y : Fin k → Y,
          if orCompose k f x y = true then max 0 (tensorPow W k x y) else 0) ≤
      lam ^ k * (√N) ^ k := by
  intro N
  have h1 : (∑ x : Fin k → X, ∑ y : Fin k → Y,
        if orCompose k f x y = true then max 0 (tensorPow W k x y) else 0) ≤
      ∑ x : Fin k → X, ∑ y : Fin k → Y, |tensorPow W k x y| := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split_ifs
    · exact max_le (abs_nonneg _) (le_abs_self _)
    · exact abs_nonneg _
  have h2 : (∑ x : Fin k → X, ∑ y : Fin k → Y, |tensorPow W k x y|) ≤ L ^ k * (√N) ^ k := by
    rw [tensorPow_sum_abs, ← mul_pow]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hW_l1 k
  calc (lam / L) ^ k *
        (∑ x : Fin k → X, ∑ y : Fin k → Y,
          if orCompose k f x y = true then max 0 (tensorPow W k x y) else 0)
      ≤ (lam / L) ^ k * (L ^ k * (√N) ^ k) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg (div_pos hlam hL).le k)
    _ = lam ^ k * (√N) ^ k := by
        rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hL k).ne']

/-- Covering-number bad-rectangle bound for `orCompose k f`. -/
private theorem tensorPow_bad_term_ub {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) {lam L : ℝ} (hlam : 0 < lam)
    {k d : ℕ} (hk : 1 ≤ k)
    (hcov : ((Nat.ceil (2 * √(d : ℝ) / (lam / L) ^ k) + 1 : ℕ) : ℝ) ^ d *
      ((k : ℝ) * ((#{p : X × Y | f p.1 p.2 = true} : ℝ) /
        ((Fintype.card X : ℝ) * Fintype.card Y))) ≤ 1) :
    let N : ℝ := (Fintype.card X : ℝ) * Fintype.card Y
    lam ^ k *
        √(((Nat.ceil (2 * √(d : ℝ) / (lam / L) ^ k) + 1 : ℕ) : ℝ) ^ d *
          (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ)) ≤
      lam ^ k * (√N) ^ k := by
  classical
  intro N
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hNpos : 0 < N := mul_pos hXpos hYpos
  have hsqrt_pow : √(N ^ k) = (√N) ^ k := by
    have hsq : ((√N) ^ k) ^ 2 = N ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hNpos.le]
    rw [← hsq, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg N) k)]
  set m₀ : ℝ := ((Nat.ceil (2 * √(d : ℝ) / (lam / L) ^ k) + 1 : ℕ) : ℝ)
  have hinside : m₀ ^ d *
        (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ) ≤ N ^ k := by
    calc m₀ ^ d * (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ)
        ≤ m₀ ^ d * ((k : ℝ) * ((#{p : X × Y | f p.1 p.2 = true} : ℝ) / N) * N ^ k) :=
          mul_le_mul_of_nonneg_left (card_orCompose_true_real_ub f hk) (by positivity)
      _ = (m₀ ^ d * ((k : ℝ) * ((#{p : X × Y | f p.1 p.2 = true} : ℝ) / N))) * N ^ k := by ring
      _ ≤ 1 * N ^ k := mul_le_mul_of_nonneg_right hcov (pow_nonneg hNpos.le k)
      _ = N ^ k := one_mul _
  calc lam ^ k * √(m₀ ^ d *
          (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ))
      ≤ lam ^ k * √(N ^ k) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinside) (pow_nonneg hlam.le k)
    _ = lam ^ k * (√N) ^ k := by rw [hsqrt_pow]

/-- Sparse-mass error bound for `orCompose k f`. -/
private theorem tensorPow_sparse_mass_ub {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k)
    (hsparse_mass :
      (μ * √((Fintype.card X : ℝ) * Fintype.card Y) / lam) ^ k *
        ((k : ℝ) * ((#{p : X × Y | f p.1 p.2 = true} : ℝ) /
          ((Fintype.card X : ℝ) * Fintype.card Y))) ≤ 1) :
    let N : ℝ := (Fintype.card X : ℝ) * Fintype.card Y
    μ ^ k * (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ) ≤
      lam ^ k * (√N) ^ k := by
  classical
  intro N
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hNpos : 0 < N := mul_pos hXpos hYpos
  have hNk : N ^ k = (√N) ^ k * (√N) ^ k := by rw [← mul_pow, Real.mul_self_sqrt hNpos.le]
  have hμ_eq : μ ^ k * (√N) ^ k = (μ * √N / lam) ^ k * lam ^ k := by
    simp only [div_pow, mul_pow, div_mul_cancel₀ _ (pow_pos hlam k).ne']
  calc μ ^ k * (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ)
      ≤ μ ^ k * ((k : ℝ) * ((#{p : X × Y | f p.1 p.2 = true} : ℝ) / N) * N ^ k) :=
        mul_le_mul_of_nonneg_left (card_orCompose_true_real_ub f hk) (pow_nonneg hμ k)
    _ = (μ ^ k * (√N) ^ k) * ((k : ℝ) * ((#{p : X × Y | f p.1 p.2 = true} : ℝ) / N)) *
          (√N) ^ k := by
        rw [hNk]
        ring
    _ = ((μ * √N / lam) ^ k * ((k : ℝ) * ((#{p : X × Y | f p.1 p.2 = true} : ℝ) / N))) *
          (lam ^ k * (√N) ^ k) := by
        rw [hμ_eq]
        ring
    _ ≤ 1 * (lam ^ k * (√N) ^ k) := mul_le_mul_of_nonneg_right hsparse_mass (by positivity)
    _ = lam ^ k * (√N) ^ k := one_mul _

/-- **General direct-sum theorem for `signRank (orCompose k f)` via the one-sided sparse Forster
bound.**
Given a base function `f : X → Y → Bool` with sparse `true`-density
`p₀ = #{p | f p.1 p.2 = true} / (|X| * |Y|)` and a single-copy real matrix `W : Matrix X Y ℝ`
having row-sum spectral bound `lam > 0`, false-entry lower bound `μ ≥ 0`, and normalized `ℓ¹` mass
`∑ |W| ≤ L * √(|X| * |Y|)`, let `α = μ * √(|X| * |Y|) / lam`. For any `k ≥ 1`, whenever `p₀` is
small enough that both the covering-number error and the sparse-mass error are at most `1` for all
dimensions `d` with `4 d < α ^ k`, we have `α ^ k ≤ 4 * signRank (orCompose k f)`. -/
theorem oneSided_directSum_orCompose {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (W : Matrix X Y ℝ)
    {μ lam L : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam) (hL : 0 < L)
    (hW_spec : ∀ q : Y → ℝ, ∑ x : X, (W *ᵥ q) x ^ 2 ≤ lam ^ 2 * ∑ y : Y, q y ^ 2)
    (hW_false : ∀ x y, f x y = false → μ ≤ W x y)
    (hW_l1 : ∑ x : X, ∑ y : Y, |W x y| ≤ L * √((Fintype.card X : ℝ) * Fintype.card Y))
    {k : ℕ} (hk : 1 ≤ k)
    (hsparse_cov : ∀ d : ℕ,
      4 * (d : ℝ) < (μ * √((Fintype.card X : ℝ) * Fintype.card Y) / lam) ^ k →
      ((Nat.ceil (2 * √(d : ℝ) / (lam / L) ^ k) + 1 : ℕ) : ℝ) ^ d *
        ((k : ℝ) * ((#{p : X × Y | f p.1 p.2 = true} : ℝ) /
          ((Fintype.card X : ℝ) * Fintype.card Y))) ≤ 1)
    (hsparse_mass :
      (μ * √((Fintype.card X : ℝ) * Fintype.card Y) / lam) ^ k *
        ((k : ℝ) * ((#{p : X × Y | f p.1 p.2 = true} : ℝ) /
          ((Fintype.card X : ℝ) * Fintype.card Y))) ≤ 1) :
    (μ * √((Fintype.card X : ℝ) * Fintype.card Y) / lam) ^ k ≤
      4 * (signRank (orCompose k f) : ℝ) := by
  classical
  set d := signRank (orCompose k f)
  set N : ℝ := (Fintype.card X : ℝ) * Fintype.card Y
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hNpos : 0 < N := mul_pos hXpos hYpos
  set α : ℝ := μ * √N / lam
  by_contra hlt
  push Not at hlt
  have hε_pos : 0 < (lam / L) ^ k := pow_pos (div_pos hlam hL) k
  have hforster := oneSided_sparse_forster_bound (orCompose k f) (tensorPow W k)
    (μ := μ ^ k) (lam := lam ^ k) (ε := (lam / L) ^ k)
    (pow_nonneg hμ k) hε_pos
    (fun x y hxy => by
      rw [tensorPow_entry]
      rw [orCompose_eq_false_iff] at hxy
      calc μ ^ k = ∏ _i : Fin k, μ := by rw [prod_const, card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin k, W (x i) (y i) := by
            gcongr with i
            exact hW_false _ _ (hxy i))
    (tensorPow_abs_sum_mul_le W hlam.le hW_spec k)
  have hcard_prod : (Fintype.card (Fin k → X) : ℝ) * Fintype.card (Fin k → Y) = N ^ k := by
    simp only [N, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_pow]
  have hsqrt_pow : √(N ^ k) = (√N) ^ k := by
    have hsq : ((√N) ^ k) ^ 2 = N ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hNpos.le]
    rw [← hsq, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg N) k)]
  have hSpos_ub := tensorPow_pos_mass_ub f W hlam hL hW_l1 k
  have hBad_ub := tensorPow_bad_term_ub f hlam hk (hsparse_cov d hlt)
  have hMass_ub := tensorPow_sparse_mass_ub f hμ hlam hk hsparse_mass
  have hNk : N ^ k = (√N) ^ k * (√N) ^ k := by rw [← mul_pow, Real.mul_self_sqrt hNpos.le]
  have hμ_eq : μ ^ k * (√N) ^ k = α ^ k * lam ^ k := by
    simp only [α, div_pow, mul_pow, div_mul_cancel₀ _ (pow_pos hlam k).ne']
  have hscale_pos : 0 < lam ^ k * (√N) ^ k :=
    mul_pos (pow_pos hlam k) (pow_pos (Real.sqrt_pos.2 hNpos) k)
  have hlhs_eq : μ ^ k * (Fintype.card (Fin k → X) : ℝ) * Fintype.card (Fin k → Y) =
      α ^ k * (lam ^ k * (√N) ^ k) := by
    rw [mul_assoc, hcard_prod, hNk, ← mul_assoc, hμ_eq]
    ring
  rw [hlhs_eq, hcard_prod, hsqrt_pow] at hforster
  have hsum4 : lam ^ k * (√N) ^ k +
        (lam / L) ^ k * (∑ x : Fin k → X, ∑ y : Fin k → Y,
          if orCompose k f x y = true then max 0 (tensorPow W k x y) else 0) +
        lam ^ k * √(((Nat.ceil (2 * √(d : ℝ) / (lam / L) ^ k) + 1 : ℕ) : ℝ) ^ d *
          (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ)) +
        μ ^ k * (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ) ≤
      4 * (lam ^ k * (√N) ^ k) := by linarith
  have hfinal : α ^ k * (lam ^ k * (√N) ^ k) ≤ (4 * (d : ℝ)) * (lam ^ k * (√N) ^ k) := by
    calc α ^ k * (lam ^ k * (√N) ^ k)
        ≤ (d : ℝ) * (4 * (lam ^ k * (√N) ^ k)) :=
          hforster.trans (mul_le_mul_of_nonneg_left hsum4 (Nat.cast_nonneg d))
      _ = (4 * (d : ℝ)) * (lam ^ k * (√N) ^ k) := by ring
  have hle : α ^ k ≤ 4 * (d : ℝ) := le_of_mul_le_mul_right hfinal hscale_pos
  linarith

end Cslib.Communication
