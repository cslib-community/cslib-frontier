/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Correlations of balanced index characters

Bob chooses a uniformly random half of the alphabet at each coordinate.
The sign read at any fixed letter has mean zero. Two distinct letters have
correlation `-1 / (q - 1)`, where `q` is the alphabet size. This follows from
permutation invariance and the fact that every row sum is zero.
Independence gives a product formula, with orthogonality across distinct
supports.
-/

public section

namespace Cslib.Communication.Lifting

open Finset
open scoped BigOperators

/-- A balanced Boolean table is specified by the half of the alphabet mapped to one. -/
abbrev BalancedTable (A : Type*) [Fintype A] := {Y : Finset A // Y.card * 2 = Fintype.card A}

variable {ι A : Type*} [Fintype A]

/-- There is a balanced table over every even-sized alphabet. -/
theorem nonempty_balancedTable (h : Even (Fintype.card A)) : Nonempty (BalancedTable A) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset A).card by simp [hm])
  exact ⟨⟨s, by omega⟩⟩

variable [DecidableEq A]

/-- The sign obtained by reading the table at `a`. -/
@[expose] noncomputable def balancedSign (a : A) (Y : BalancedTable A) : ℝ :=
  if a ∈ Y.val then -1 else 1

/-- The parity character of the table lookups indexed by `S`. -/
@[expose] noncomputable def balancedChar (S : Finset ι) (x : ι → A)
    (Y : ι → BalancedTable A) : ℝ :=
  ∏ i ∈ S, balancedSign (x i) (Y i)

/-- In every balanced table the signs sum to zero. -/
theorem sum_balancedSign (Y : BalancedTable A) : ∑ a, balancedSign a Y = 0 := by
  have h : (Fintype.card A : ℝ) = Y.val.card * (2 : ℝ) := by exact_mod_cast Y.property.symm
  calc
    _ = ∑ a, ((1 : ℝ) - if a ∈ Y.val then 2 else 0) := by
      refine sum_congr rfl fun a _ => ?_
      unfold balancedSign
      split <;> norm_num
    _ = 0 := by
      rw [sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
        nsmul_eq_mul, nsmul_eq_mul, mul_one, h, sub_self]

/-- A fixed letter gives an unbiased sign under the uniform distribution. -/
theorem expect_balancedSign (a : A) : (𝔼 Y, balancedSign a Y) = 0 := by
  let f (Y : BalancedTable A) : BalancedTable A := ⟨Y.valᶜ, by
    rw [card_compl]
    have := Y.property
    omega⟩
  have hf : Function.Involutive f := fun Y => Subtype.ext (compl_compl Y.val)
  have he : (𝔼 Y, balancedSign a Y) = 𝔼 Y, -balancedSign a Y := by
    refine Fintype.expect_equiv ⟨f, f, hf, hf⟩ _ _ fun Y => ?_
    change balancedSign a Y = -balancedSign a (f Y)
    by_cases ha : a ∈ Y.val <;> simp [balancedSign, f, ha]
  rw [expect_neg_distrib] at he
  linarith

private theorem expect_balancedSign_mul_eq (a b c : A) (hb : a ≠ b) (hc : a ≠ c) :
    (𝔼 Y, balancedSign a Y * balancedSign b Y) =
      𝔼 Y, balancedSign a Y * balancedSign c Y := by
  let e := Equiv.swap b c
  let E : BalancedTable A ≃ BalancedTable A :=
    e.finsetCongr.subtypeEquiv fun Y => by simp
  refine Fintype.expect_equiv E _ _ fun Y => ?_
  change balancedSign a Y * balancedSign b Y =
    (if a ∈ e.finsetCongr Y.val then (-1 : ℝ) else 1) *
    (if c ∈ e.finsetCongr Y.val then (-1 : ℝ) else 1)
  simp only [Equiv.finsetCongr_apply, mem_map_equiv, e, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne hb hc, Equiv.swap_apply_right, balancedSign]

/-- The two-point correlation of uniformly balanced lookups is the normalized
projection onto mean-zero functions of the letter. -/
theorem expect_balancedSign_mul (h : Even (Fintype.card A)) (a b : A) :
    (𝔼 Y, balancedSign a Y * balancedSign b Y) =
      ((if a = b then (Fintype.card A : ℝ) else 0) - 1) / (Fintype.card A - 1 : ℝ) := by
  have := nonempty_balancedTable h
  have hpos : 1 < Fintype.card A := by
    have : Nonempty A := ⟨a⟩
    have := Fintype.card_pos (α := A)
    obtain ⟨m, hm⟩ := h
    omega
  have hne : (Fintype.card A : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hpos))
  let C (c : A) := 𝔼 Y, balancedSign a Y * balancedSign c Y
  have ha : C a = 1 := by
    have hs (Y : BalancedTable A) : balancedSign a Y * balancedSign a Y = 1 := by
      unfold balancedSign
      split <;> simp
    simp [C, hs]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, div_self hne]
    exact ha
  have hs : ∑ c, C c = 0 := by
    unfold C
    rw [← expect_sum_comm]
    simp [← mul_sum, sum_balancedSign]
  have hc : ∑ c ∈ univ.erase a, C c = ∑ _c ∈ univ.erase a, C b := by
    exact sum_congr rfl fun c hc =>
      expect_balancedSign_mul_eq a c b (mem_erase.mp hc).1.symm hab
  rw [← sum_erase_add _ _ (mem_univ a), hc, ha, sum_const, nsmul_eq_mul,
    card_erase_of_mem (mem_univ a), card_univ, Nat.cast_sub hpos.le, Nat.cast_one] at hs
  rw [ite_eq_right hab, eq_div_iff hne]
  change C b * _ = _
  linarith

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq A] in
private theorem expect_table_product (f : ι → BalancedTable A → ℝ) :
    (𝔼 Y : ι → BalancedTable A, ∏ i, f i (Y i)) = ∏ i, 𝔼 y, f i y := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow,
    prod_div_distrib, prod_const, card_univ]
  rw [Fintype.prod_sum]

/-- Correlations vanish between distinct supports. On equal supports, the
kernel factors as the product of the one-coordinate correlations. -/
theorem expect_balancedChar_mul (h : Even (Fintype.card A))
    (S T : Finset ι) (x x' : ι → A) :
    (𝔼 Y, balancedChar S x Y * balancedChar T x' Y) =
      if S = T then ∏ i ∈ S,
        ((if x i = x' i then (Fintype.card A : ℝ) else 0) - 1) / (Fintype.card A - 1 : ℝ)
      else 0 := by
  have := nonempty_balancedTable h
  let f (i : ι) (y : BalancedTable A) :=
    (if i ∈ S then balancedSign (x i) y else 1) * (if i ∈ T then balancedSign (x' i) y else 1)
  have he (Y : ι → BalancedTable A) :
      balancedChar S x Y * balancedChar T x' Y = ∏ i, f i (Y i) := by
    simp only [f, prod_mul_distrib, prod_ite_mem, univ_inter, balancedChar]
  simp_rw [he]
  rw [expect_table_product]
  by_cases hST : S = T
  · subst T
    rw [ite_eq_left rfl]
    rw [← prod_subset (subset_univ S) (f := fun i => 𝔼 y, f i y) (by
      intro i _ hi
      simp [f, hi])]
    refine prod_congr rfl fun i hi => ?_
    simpa only [f, ite_eq_left hi] using expect_balancedSign_mul h (x i) (x' i)
  rw [ite_eq_right hST]
  by_contra hp
  apply hST
  ext i
  have hi : (𝔼 y, f i y) ≠ 0 := fun hz => hp (prod_eq_zero (mem_univ i) hz)
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [hs, ht, f, expect_balancedSign] at hi ⊢

end Cslib.Communication.Lifting
