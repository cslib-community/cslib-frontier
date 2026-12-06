/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Frobenius sums and Artin–Schreier solution counts

The binary Frobenius sum `u + u² + ⋯ + u ^ 2 ^ (n - 1)` can be formed on any commutative ring.
In characteristic two it satisfies the telescoping identity `S(u)² + S(u) = u ^ 2 ^ n + u`.
Over a field with `2 ^ n` elements this sum takes values in `{0, 1}`. For `a ≠ 0`,
`y² + a y = v` has two solutions if the sum at `v / a²` is zero and no solutions otherwise.
-/

public section

noncomputable section

namespace Cslib

open Polynomial

/-! ### The trace polynomial -/

section Trace

variable {R : Type*} [CommRing R]

/-- The sum of the first `n` powers under the squaring map. On a field with `2 ^ n`
elements this gives the field trace to `𝔽₂` after inclusion into the field
(`FiniteField.algebraMap_trace_eq_sum_pow`). The sum also applies to polynomials. -/
@[expose] def frobeniusSum (n : ℕ) (u : R) : R := ∑ i ∈ Finset.range n, u ^ 2 ^ i

variable [CharP R 2]

/-- `tr(u)² + tr(u) = u ^ 2 ^ n + u` in characteristic two. -/
lemma frobeniusSum_sq_add (n : ℕ) (u : R) :
    frobeniusSum n u ^ 2 + frobeniusSum n u = u ^ 2 ^ n + u := by
  induction n with
  | zero =>
    simp only [frobeniusSum, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one]
    linear_combination (-u) * CharTwo.two_eq_zero (R := R)
  | succ n ih =>
    have hv : (u ^ 2 ^ n) ^ 2 = u ^ 2 ^ (n + 1) := by rw [← pow_mul, pow_succ]
    rw [frobeniusSum, Finset.sum_range_succ, ← frobeniusSum, CharTwo.add_sq]
    linear_combination ih + hv + (u ^ 2 ^ n) * CharTwo.two_eq_zero (R := R)

/-- `tr(z² + z) = z ^ 2 ^ n + z` in characteristic two. -/
private lemma frobeniusSum_sq_add_self (n : ℕ) (z : R) :
    frobeniusSum n (z ^ 2 + z) = z ^ 2 ^ n + z := by
  induction n with
  | zero =>
    simp only [frobeniusSum, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one]
    linear_combination (-z) * CharTwo.two_eq_zero (R := R)
  | succ n ih =>
    rw [frobeniusSum, Finset.sum_range_succ, ← frobeniusSum, ih, add_pow_char_pow]
    have h1 : (z ^ 2) ^ 2 ^ n = z ^ 2 ^ (n + 1) := by ring
    rw [h1]
    linear_combination (z ^ 2 ^ n) * CharTwo.two_eq_zero (R := R)

end Trace

/-! ### Solutions of `y² + a y = v` -/

section ArtinSchreier

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {n : ℕ} {a : F}

omit [Fintype F] [CharP F 2] in
/-- Evaluating the Frobenius sum of a polynomial gives the sum of its evaluations. -/
lemma eval_frobeniusSum (u : F[X]) (x : F) :
    (frobeniusSum n u).eval x = frobeniusSum n (u.eval x) := by
  simp only [frobeniusSum, eval_finsetSum, eval_pow]

/-- Over `F` the trace takes only the values `0` and `1`. -/
lemma frobeniusSum_eq_zero_or_one (hq : Fintype.card F = 2 ^ n) (v : F) :
    frobeniusSum n v = 0 ∨ frobeniusSum n v = 1 := by
  have h := frobeniusSum_sq_add n v
  rw [← hq, FiniteField.pow_card] at h
  have h' : frobeniusSum n v * (frobeniusSum n v + 1) = 0 := by
    linear_combination h + v * CharTwo.two_eq_zero (R := F)
  rcases mul_eq_zero.1 h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linear_combination h1 - CharTwo.two_eq_zero (R := F))

omit [Fintype F] in
/-- `y ↦ y² + a y` identifies exactly `y` and `y + a`. -/
private lemma sq_add_mul_eq_iff (y y' : F) :
    y' ^ 2 + a * y' = y ^ 2 + a * y ↔ y' = y ∨ y' = y + a := by
  constructor
  · intro h
    have h' : (y' - y) * (y' - (y + a)) = 0 := by
      linear_combination h + (y ^ 2 + a * y - a * y' - y * y') * CharTwo.two_eq_zero (R := F)
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact Or.inl (sub_eq_zero.1 h0)
    · exact Or.inr (sub_eq_zero.1 h0)
  · rintro (rfl | rfl)
    · rfl
    · linear_combination (a * y + a ^ 2) * CharTwo.two_eq_zero (R := F)

private lemma card_filter_sq_add_mul_eq [DecidableEq F] (ha : a ≠ 0) (y₀ : F) :
    (Finset.univ.filter fun y ↦ y ^ 2 + a * y = y₀ ^ 2 + a * y₀).card = 2 := by
  have h : (Finset.univ.filter fun y ↦ y ^ 2 + a * y = y₀ ^ 2 + a * y₀) = {y₀, y₀ + a} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact sq_add_mul_eq_iff y₀ y
  rw [h, Finset.card_pair (fun h ↦ ha (by linear_combination -h))]

/-- A value `y² + a y` has trace `0` after division by `a²`. -/
private lemma trace_eq_zero_of_eq (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) (y : F) :
    frobeniusSum n (a⁻¹ ^ 2 * (y ^ 2 + a * y)) = 0 := by
  have h : a⁻¹ ^ 2 * (y ^ 2 + a * y) = (a⁻¹ * y) ^ 2 + a⁻¹ * y := by field_simp
  rw [h, frobeniusSum_sq_add_self, ← hq, FiniteField.pow_card, CharTwo.add_self_eq_zero]

omit [Fintype F] [CharP F 2] in
/-- The trace polynomial `tr(X / a²)`, whose roots are the values with trace `0`. -/
private lemma natDegree_tracePoly_le (n : ℕ) (a : F) :
    (frobeniusSum n (C (a⁻¹ ^ 2) * X)).natDegree ≤ 2 ^ (n - 1) := by
  unfold frobeniusSum
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ natDegree_pow_le.trans ?_
  have hi : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
  calc 2 ^ i * (C (a⁻¹ ^ 2) * X).natDegree ≤ 2 ^ i * 1 :=
        Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    _ ≤ 2 ^ (n - 1) := by rw [mul_one]; exact Nat.pow_le_pow_right two_pos hi

omit [Fintype F] [CharP F 2] in
private lemma tracePoly_ne_zero (ha : a ≠ 0) (hn : 0 < n) :
    frobeniusSum n (C (a⁻¹ ^ 2) * X) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : F[X] ↦ p.coeff 1) h
  simp only [frobeniusSum, finsetSum_coeff, mul_pow, ← C_pow, coeff_C_mul_X_pow, coeff_zero] at h1
  rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by
      rw [ite_eq_right (by have := Nat.one_lt_two_pow hi; omega)])
    (fun h0 ↦ absurd (Finset.mem_range.2 hn) h0)] at h1
  simp only [pow_zero, pow_one, ite_true] at h1
  exact pow_ne_zero 2 (inv_ne_zero ha) h1

/-- Every value of trace `0` is of the form `y² + a y`. -/
private lemma exists_sq_add_mul_eq (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) {v : F}
    (hv : frobeniusSum n (a⁻¹ ^ 2 * v) = 0) : ∃ y, y ^ 2 + a * y = v := by
  classical
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := Fintype.one_lt_card (α := F); rw [hq] at this; simp at this
    · exact h
  set φ : F → F := fun y ↦ y ^ 2 + a * y
  set Z : Finset F := Finset.univ.filter fun v ↦ frobeniusSum n (a⁻¹ ^ 2 * v) = 0
  have hsub : Finset.univ.image φ ⊆ Z := fun w hw ↦ by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, trace_eq_zero_of_eq ha hq y⟩
  -- every fibre of `φ` over its image has two elements
  have hfib : ∀ w ∈ Finset.univ.image φ, (Finset.univ.filter fun y ↦ φ y = w).card = 2 := by
    intro w hw
    obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.1 hw
    exact card_filter_sq_add_mul_eq ha y₀
  have himg : 2 * (Finset.univ.image φ).card = Fintype.card F := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image φ Finset.univ,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  -- the values of trace `0` are roots of a nonzero polynomial of degree `≤ q / 2`
  have hZ : 2 * Z.card ≤ Fintype.card F := by
    set P := frobeniusSum n (C (a⁻¹ ^ 2) * X)
    have hP := tracePoly_ne_zero ha hn
    have hZP : Z ⊆ P.roots.toFinset := fun w hw ↦ by
      rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_frobeniusSum]
      simpa [Z] using hw
    have h1 := (Finset.card_le_card hZP).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' P))
    have h2 : P.natDegree ≤ 2 ^ (n - 1) := natDegree_tracePoly_le n a
    have h3 : 2 * 2 ^ (n - 1) = 2 ^ n := by
      rw [← pow_succ']; congr 1; omega
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hvZ : v ∈ Z := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
  rw [← heq] at hvZ
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hvZ
  exact ⟨y, hy⟩

/-- **Artin–Schreier count.** `y² + a y = v` has `2` solutions if `tr(v / a²) = 0`, and none
otherwise. -/
theorem natCard_sq_add_mul_eq [DecidableEq F] (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) (v : F) :
    Nat.card {y : F // y ^ 2 + a * y = v} = if frobeniusSum n (a⁻¹ ^ 2 * v) = 0 then 2 else 0 := by
  split_ifs with hv
  · obtain ⟨y₀, rfl⟩ := exists_sq_add_mul_eq ha hq hv
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_filter_sq_add_mul_eq ha y₀
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun ⟨y, hy⟩ ↦ hv (hy ▸ trace_eq_zero_of_eq ha hq y)⟩

end ArtinSchreier

end Cslib
