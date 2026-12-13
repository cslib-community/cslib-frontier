/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Philipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Foundations.Data.BitString.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Block-Composition Operator and One-Sided Correlation Preservation

This module defines the dual block-composition operator `dualComp Ψ ψ` (denoted `Ψ ★ ψ` in
[Bun and Thaler, Section 3.2, eq. (12)–(17)][BunThaler2015]) together with `signBit` and the
one-sided conditional error masses `falsePosMass` and `falseNegMass`.

## Main definitions

* `Cslib.QueryComplexity.signBit`: sign-bit extraction `decide (r < 0)` satisfying
  `signVal (signBit r) * |r| = r` for every `r : ℝ`.
* `Cslib.QueryComplexity.dualComp`: the dual block-composition operator `Ψ ★ ψ` on
  `BitString (m * n)`.
* `Cslib.QueryComplexity.falsePosMass`, `Cslib.QueryComplexity.falseNegMass`: conditional
  one-sided error masses of a dual witness with respect to a Boolean function.

## Main results

* `Cslib.QueryComplexity.sum_abs_dualComp`: exact `ℓ¹` normalization of `dualComp`.
* `Cslib.QueryComplexity.fourierCoeff_dualComp_eq_zero`: pure high degree `> (D + 1) * (d + 1) - 1`.
* `Cslib.QueryComplexity.isDualPoly_dualComp_and`,
  `Cslib.QueryComplexity.isDualPoly_dualComp_or`: Bun–Thaler sharp `m`-independent one-sided
  correlation preservation for `AND_m ∘ g` and `OR_m ∘ g`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.QueryComplexity

open Finset BitString Communication

/-- Sign-bit extraction on `ℝ`: `false` for `r ≥ 0` (`signVal = +1`) and `true` for `r < 0`
(`signVal = -1`). Zero-weight points map to `false` while preserving `signVal (signBit r) * |r| = r`
identically for every `r : ℝ`. -/
@[expose] noncomputable def signBit (r : ℝ) : Bool :=
  decide (r < 0)

@[simp] theorem signBit_eq_true_iff {r : ℝ} : signBit r = true ↔ r < 0 :=
  decide_eq_true_iff

@[simp] theorem signBit_eq_false_iff {r : ℝ} : signBit r = false ↔ 0 ≤ r :=
  decide_eq_false_iff_not.trans not_lt

theorem signVal_signBit_mul_abs (r : ℝ) : signVal (signBit r) * |r| = r := by
  unfold signBit
  by_cases hr : r < 0
  · rw [decide_eq_true hr, signVal_true, abs_of_neg hr]
    ring
  · rw [decide_eq_false hr, signVal_false, abs_of_nonneg (not_lt.mp hr)]
    ring

/-- A function with zero degree-`0` Fourier coefficient is balanced (`∑ z, ψ z = 0`). -/
theorem sum_eq_zero_of_fourierCoeff_empty {n : ℕ} {ψ : BitString n → ℝ}
    (h0 : fourierCoeff ψ ∅ = 0) : ∑ z : BitString n, ψ z = 0 := by
  rw [fourierCoeff_empty, Fintype.expect_eq_sum_div_card] at h0
  exact (div_eq_zero_iff.mp h0).resolve_right (by positivity)

/-- Every balanced `ℓ¹`-unit function (`∑ ψ = 0`, `∑ |ψ| = 1`) splits its `ℓ¹` mass equally
(`1 / 2` and `1 / 2`) across the two sign-bit classes `{z | signBit (ψ z) = false}` and
`{z | signBit (ψ z) = true}`, even when `ψ` has zero-weight points. -/
private theorem sum_abs_filter_signBit_eq_half {n : ℕ} {ψ : BitString n → ℝ}
    (hl1 : ∑ z : BitString n, |ψ z| = 1) (hbal : ∑ z : BitString n, ψ z = 0) (b : Bool) :
    ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = b), |ψ z| = 1 / 2 := by
  have hnot : univ.filter (fun z : BitString n => ¬ signBit (ψ z) = false) =
      univ.filter (fun z : BitString n => signBit (ψ z) = true) := by
    ext z
    simp
  have h1 := sum_filter_add_sum_filter_not (univ : Finset (BitString n))
    (fun z => signBit (ψ z) = false) (fun z => |ψ z|)
  have h2 := sum_filter_add_sum_filter_not (univ : Finset (BitString n))
    (fun z => signBit (ψ z) = false) ψ
  rw [hnot, hl1] at h1
  rw [hnot, hbal] at h2
  have hp : ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = false), ψ z =
      ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = false), |ψ z| :=
    sum_congr rfl fun z hz =>
      (abs_of_nonneg (signBit_eq_false_iff.mp (mem_filter.mp hz).2)).symm
  have hn : ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = true), ψ z =
      -∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = true), |ψ z| := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun z hz => by
      rw [abs_of_neg (signBit_eq_true_iff.mp (mem_filter.mp hz).2), neg_neg]
  cases b <;> linarith

/-- Negating every input bit and the output bit of a dual witness preserves `IsDualPoly`. -/
theorem isDualPoly_neg_comp_not {n d : ℕ} {γ : ℝ} {f : BooleanFunction n} {ψ : BitString n → ℝ}
    (h : IsDualPoly d γ f ψ) :
    IsDualPoly d γ (fun x => !(f fun i => !x i)) (fun x => -ψ (fun i => !x i)) := by
  let e : BitString n ≃ BitString n :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rw [show (fun x : BitString n => -ψ (fun i => !x i)) =
          fun x => (-1 : ℝ) * ψ (fun i => !x i) from funext fun _ => neg_eq_neg_one_mul _,
      fourierCoeff_const_mul, fourierCoeff_comp_not, h.orth S hS, mul_zero, mul_zero]
  · simp_rw [abs_neg]
    exact (Fintype.sum_equiv e (fun x => |ψ (e x)|) (fun x => |ψ x|) fun _ => rfl).trans
      h.l1_eq_one
  · have hsum : ∑ z : BitString n, (-ψ (fun i => !z i)) * signVal (!(f fun i => !z i)) =
        ∑ z : BitString n, ψ z * signVal (f z) := by
      refine Fintype.sum_equiv e _ _ fun z => ?_
      simp only [e, Equiv.coe_fn_mk, signVal_not]
      ring
    rw [hsum]
    exact h.corr_ge

/-- **Dual block-composition operator** `Ψ ★ ψ`
([Bun and Thaler, Section 3.2, eq. (12)][BunThaler2015]): composes an outer dual witness `Ψ` on
`BitString m` with `m` inner dual witnesses `ψ : Fin m → BitString n → ℝ` on `BitString (m * n)`
under the canonical `finProdFinEquiv` block layout. -/
@[expose] noncomputable def dualComp {m n : ℕ} (Ψ : BitString m → ℝ)
    (ψ : Fin m → BitString n → ℝ) (x : BitString (m * n)) : ℝ :=
  (2 : ℝ) ^ m * Ψ (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) *
    ∏ i : Fin m, |ψ i fun j => x (finProdFinEquiv (i, j))|

/-- Equivalence splitting `BitString (m * n)` into `m` blocks of `n` bits via `finProdFinEquiv`. -/
private def blockSplitEquiv (m n : ℕ) : BitString (m * n) ≃ (Fin m → BitString n) where
  toFun x i j := x (finProdFinEquiv (i, j))
  invFun X k := X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := funext fun k => by
    change x (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)) = x k
    rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
  right_inv X := funext fun i => funext fun j => by simp

/-- Block-separable fiber factorization over sign vectors `y i = signBit (ψ i (X i))`. -/
private theorem sum_blockSplit_signBit_fiber {m n : ℕ}
    (ψ : Fin m → BitString n → ℝ) (w : BitString m → ℝ)
    (f : Fin m → BitString n → ℝ) :
    ∑ X : Fin m → BitString n,
        w (fun i => signBit (ψ i (X i))) * ∏ i : Fin m, f i (X i) =
      ∑ y : BitString m, w y *
        ∏ i : Fin m, ∑ z : BitString n, if signBit (ψ i z) = y i then f i z else 0 := by
  classical
  have hpt (X : Fin m → BitString n) :
      w (fun i => signBit (ψ i (X i))) * ∏ i : Fin m, f i (X i) =
        ∑ y : BitString m, w y *
          ∏ i : Fin m, if signBit (ψ i (X i)) = y i then f i (X i) else 0 := by
    rw [Finset.sum_eq_single (fun i => signBit (ψ i (X i)))]
    · congr 1
      exact prod_congr rfl fun i _ => by simp
    · intro y _ hne
      obtain ⟨i, hi⟩ : ∃ i : Fin m, signBit (ψ i (X i)) ≠ y i := by
        by_contra hall
        push Not at hall
        exact hne (funext fun i => (hall i).symm)
      rw [prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]
    · intro hnot
      exact absurd (mem_univ _) hnot
  simp_rw [hpt]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, Fintype.prod_sum]

/-- Weighted fiber factorization of `|dualComp Ψ ψ|` over outer sign vectors `y` and blockwise
factors `f i`. -/
private theorem sum_abs_dualComp_mul_prod {m n : ℕ}
    (Ψ : BitString m → ℝ) (ψ : Fin m → BitString n → ℝ)
    (w : BitString m → ℝ) (f : Fin m → BitString n → ℝ) :
    ∑ x : BitString (m * n),
        |dualComp Ψ ψ x| * w (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) *
          ∏ i : Fin m, f i (fun j => x (finProdFinEquiv (i, j))) =
      ∑ y : BitString m, (|Ψ y| * w y) *
        ∏ i : Fin m, (2 * ∑ z : BitString n,
          if signBit (ψ i z) = y i then |ψ i z| * f i z else 0) := by
  classical
  have h1 :
      ∑ x : BitString (m * n),
          |dualComp Ψ ψ x| * w (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) *
            ∏ i : Fin m, f i (fun j => x (finProdFinEquiv (i, j))) =
        ∑ X : Fin m → BitString n,
          (|Ψ (fun i => signBit (ψ i (X i)))| * w (fun i => signBit (ψ i (X i)))) *
            ∏ i : Fin m, (2 * (|ψ i (X i)| * f i (X i))) := by
    refine Fintype.sum_equiv (blockSplitEquiv m n) _ _ fun x => ?_
    dsimp only [blockSplitEquiv, Equiv.coe_fn_mk]
    simp only [dualComp, abs_mul, abs_prod, abs_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    simp_rw [prod_mul_distrib]
    simp only [prod_const, card_univ, Fintype.card_fin]
    ring
  rw [h1, sum_blockSplit_signBit_fiber ψ (fun y => |Ψ y| * w y)
    (fun i z => 2 * (|ψ i z| * f i z))]
  refine sum_congr rfl fun y _ => congrArg _ (prod_congr rfl fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by split_ifs <;> ring

/-- **Exact `ℓ¹` normalization of `dualComp`**
([Bun and Thaler, Section 3.2, eq. (14)][BunThaler2015]): if `Ψ` has `ℓ¹` norm `1` and each `ψ i`
is balanced (`∑ ψ i = 0`) with `ℓ¹` norm `1`, then `∑ x, |dualComp Ψ ψ x| = 1`. -/
theorem sum_abs_dualComp {m n : ℕ} {Ψ : BitString m → ℝ} {ψ : Fin m → BitString n → ℝ}
    (hΨ : ∑ y : BitString m, |Ψ y| = 1)
    (hψ_l1 : ∀ i, ∑ z : BitString n, |ψ i z| = 1)
    (hψ_bal : ∀ i, ∑ z : BitString n, ψ i z = 0) :
    ∑ x : BitString (m * n), |dualComp Ψ ψ x| = 1 := by
  have h := sum_abs_dualComp_mul_prod Ψ ψ (fun _ => 1) (fun _ _ => 1)
  simp only [mul_one, prod_const_one] at h
  have hfac (y : BitString m) (i : Fin m) :
      2 * ∑ z : BitString n, (if signBit (ψ i z) = y i then |ψ i z| else 0) = 1 := by
    rw [← sum_filter, sum_abs_filter_signBit_eq_half (hψ_l1 i) (hψ_bal i) (y i)]
    norm_num
  simpa [hfac, hΨ] using h

private theorem chi_eq_prod_tribePart {m n : ℕ} (T : Finset (Fin (m * n)))
    (x : BitString (m * n)) :
    chi ℝ T x = ∏ i : Fin m, chi ℝ (tribePart T i) (fun j => x (finProdFinEquiv (i, j))) := by
  rw [chi_eq_prod_univ, ← Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl,
    Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [chi_eq_prod_univ]
  simp only [mem_tribePart]

/-- **Exact pure high degree of `dualComp`**
([Bun and Thaler, Section 3.2, eq. (15) and Appendix A.2][BunThaler2015]): if `Ψ` is orthogonal to
all characters of degree `≤ D` and every `ψ i` is orthogonal to all characters of degree `≤ d`,
then `dualComp Ψ ψ` is orthogonal to every character `T : Finset (Fin (m * n))` of size
`< (D + 1) * (d + 1)`. -/
theorem fourierCoeff_dualComp_eq_zero {m n D d : ℕ}
    {Ψ : BitString m → ℝ} {ψ : Fin m → BitString n → ℝ}
    (hΨ : ∀ S : Finset (Fin m), #S ≤ D → fourierCoeff Ψ S = 0)
    (hψ : ∀ i (T : Finset (Fin n)), #T ≤ d → fourierCoeff (ψ i) T = 0)
    (T : Finset (Fin (m * n))) (hT : #T < (D + 1) * (d + 1)) :
    fourierCoeff (dualComp Ψ ψ) T = 0 := by
  classical
  rw [fourierCoeff, Fintype.expect_eq_sum_div_card]
  suffices hsum : ∑ x : BitString (m * n), dualComp Ψ ψ x * chi ℝ T x = 0 by rw [hsum, zero_div]
  have hrew : ∑ x : BitString (m * n), dualComp Ψ ψ x * chi ℝ T x =
      (2 : ℝ) ^ m * ∑ X : Fin m → BitString n,
        Ψ (fun i => signBit (ψ i (X i))) *
          ∏ i : Fin m, (|ψ i (X i)| * chi ℝ (tribePart T i) (X i)) := by
    rw [mul_sum]
    refine Fintype.sum_equiv (blockSplitEquiv m n) _ _ fun x => ?_
    rw [chi_eq_prod_tribePart T x]
    simp only [dualComp, blockSplitEquiv, Equiv.coe_fn_mk, prod_mul_distrib]
    ring
  rw [hrew]
  simp_rw [← sum_fourierCoeff_mul_chi Ψ _, sum_mul]
  rw [sum_comm]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun S _ => ?_)
  by_cases hS : #S ≤ D
  · simp [hΨ S hS]
  · push Not at hS
    have hterm (X : Fin m → BitString n) :
        fourierCoeff Ψ S * chi ℝ S (fun i => signBit (ψ i (X i))) *
            ∏ i : Fin m, (|ψ i (X i)| * chi ℝ (tribePart T i) (X i)) =
          fourierCoeff Ψ S * ∏ i : Fin m,
            ((if i ∈ S then ψ i (X i) else |ψ i (X i)|) * chi ℝ (tribePart T i) (X i)) := by
      rw [mul_assoc, chi_eq_prod_signVal]
      congr 1
      rw [show ∏ i ∈ S, signVal (signBit (ψ i (X i))) =
            ∏ i : Fin m, if i ∈ S then signVal (signBit (ψ i (X i))) else 1 by
          rw [← prod_filter, filter_mem_eq_inter, univ_inter], ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, ← mul_assoc, signVal_signBit_mul_abs]
      · simp only [hi, ↓reduceIte, one_mul]
    simp_rw [hterm]
    rw [← mul_sum, ← Fintype.prod_sum (f := fun i z =>
      (if i ∈ S then ψ i z else |ψ i z|) * chi ℝ (tribePart T i) z)]
    obtain ⟨i₀, hi₀S, hi₀_le⟩ : ∃ i₀ ∈ S, #(tribePart T i₀) ≤ d := by
      by_contra hall
      push Not at hall
      have hge : (D + 1) * (d + 1) ≤ #T := by
        calc (D + 1) * (d + 1) ≤ #S * (d + 1) := Nat.mul_le_mul_right _ hS
          _ = ∑ _i ∈ S, (d + 1) := by simp
          _ ≤ ∑ i ∈ S, #(tribePart T i) := sum_le_sum fun i hi => hall i hi
          _ ≤ ∑ i : Fin m, #(tribePart T i) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = #T := (card_eq_sum_card_tribePart T).symm
      omega
    have hfac0 : ∑ z : BitString n,
        (if i₀ ∈ S then ψ i₀ z else |ψ i₀ z|) * chi ℝ (tribePart T i₀) z = 0 := by
      simp only [hi₀S, ↓reduceIte]
      have hfc := hψ i₀ (tribePart T i₀) hi₀_le
      rw [fourierCoeff, Fintype.expect_eq_sum_div_card] at hfc
      exact (div_eq_zero_iff.mp hfc).resolve_right (by positivity)
    rw [prod_eq_zero (mem_univ i₀) hfac0, mul_zero]

/-- Conditional false-positive error mass of `ψ` w.r.t. `g`: twice the `ℓ¹` mass of inputs where
`signBit (ψ z) = false` (`ψ z ≥ 0`) yet `g z = true`. -/
@[expose] noncomputable def falsePosMass {n : ℕ} (ψ : BitString n → ℝ)
    (g : BooleanFunction n) : ℝ :=
  2 * ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = false ∧ g z = true), |ψ z|

/-- Conditional false-negative error mass of `ψ` w.r.t. `g`: twice the `ℓ¹` mass of inputs where
`signBit (ψ z) = true` (`ψ z < 0`) yet `g z = false`. -/
@[expose] noncomputable def falseNegMass {n : ℕ} (ψ : BitString n → ℝ)
    (g : BooleanFunction n) : ℝ :=
  2 * ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ z) = true ∧ g z = false), |ψ z|

theorem falsePosMass_nonneg {n : ℕ} (ψ : BitString n → ℝ) (g : BooleanFunction n) :
    0 ≤ falsePosMass ψ g :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)

theorem falseNegMass_nonneg {n : ℕ} (ψ : BitString n → ℝ) (g : BooleanFunction n) :
    0 ≤ falseNegMass ψ g :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)

/-- Exact identity relating correlation `∑ ψ z * signVal (g z)` to the one-sided error masses
`falsePosMass` and `falseNegMass`: `∑ ψ z * signVal (g z) = 1 - (falsePosMass + falseNegMass)`. -/
theorem sum_mul_signVal_eq_one_sub_errorMasses {n : ℕ} {ψ : BitString n → ℝ}
    (hl1 : ∑ z : BitString n, |ψ z| = 1) (g : BooleanFunction n) :
    ∑ z : BitString n, ψ z * signVal (g z) = 1 - (falsePosMass ψ g + falseNegMass ψ g) := by
  have hpt (z : BitString n) :
      ψ z * signVal (g z) = |ψ z| - 2 * (if signBit (ψ z) ≠ g z then |ψ z| else 0) := by
    conv_lhs => rw [← signVal_signBit_mul_abs (ψ z)]
    cases h1 : signBit (ψ z) <;> cases h2 : g z <;> simp [signVal] <;> ring
  simp_rw [hpt, sum_sub_distrib, hl1, ← mul_sum, ← sum_filter]
  have hpart :
      univ.filter (fun z : BitString n => signBit (ψ z) ≠ g z) =
        univ.filter (fun z : BitString n => signBit (ψ z) = false ∧ g z = true) ∪
        univ.filter (fun z : BitString n => signBit (ψ z) = true ∧ g z = false) := by
    ext z
    simp only [mem_filter, mem_union, mem_univ, true_and]
    cases signBit (ψ z) <;> cases g z <;> decide
  have hdisj :
      Disjoint
        (univ.filter (fun z : BitString n => signBit (ψ z) = false ∧ g z = true))
        (univ.filter (fun z : BitString n => signBit (ψ z) = true ∧ g z = false)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    have h := (mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1
    exact Bool.false_ne_true h
  rw [hpart, sum_union hdisj, falsePosMass, falseNegMass]
  ring

/-- Helper: exact correlation of `dualComp Ψ ψ` with `F ∘ (signBit ∘ ψ)` equals `corr(Ψ, F)`. -/
private theorem sum_dualComp_mul_signVal_signBit {m n : ℕ}
    (Ψ : BitString m → ℝ) {ψ : Fin m → BitString n → ℝ}
    (hψ_l1 : ∀ i, ∑ z : BitString n, |ψ i z| = 1)
    (hψ_bal : ∀ i, ∑ z : BitString n, ψ i z = 0) (F : BooleanFunction m) :
    ∑ x : BitString (m * n),
        dualComp Ψ ψ x * signVal (F fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) =
      ∑ y : BitString m, Ψ y * signVal (F y) := by
  classical
  have h1 :
      ∑ x : BitString (m * n),
          dualComp Ψ ψ x *
            signVal (F fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) =
        ∑ X : Fin m → BitString n,
          (Ψ (fun i => signBit (ψ i (X i))) * signVal (F fun i => signBit (ψ i (X i)))) *
            ∏ i : Fin m, (2 * |ψ i (X i)|) :=
    Fintype.sum_equiv (blockSplitEquiv m n) _ _ fun x => by
      simp only [dualComp, blockSplitEquiv, Equiv.coe_fn_mk, prod_mul_distrib, prod_const,
        card_univ, Fintype.card_fin]
      ring
  rw [h1, sum_blockSplit_signBit_fiber ψ (fun y => Ψ y * signVal (F y)) (fun i z => 2 * |ψ i z|)]
  refine sum_congr rfl fun y _ => ?_
  have hfac (i : Fin m) :
      ∑ z : BitString n, (if signBit (ψ i z) = y i then 2 * |ψ i z| else 0) = 1 := by
    rw [← sum_filter, ← mul_sum, sum_abs_filter_signBit_eq_half (hψ_l1 i) (hψ_bal i) (y i)]
    norm_num
  simp [hfac]

/-- For ANY balanced function `ψ` on `BitString n`, its correlation with `OR_n = threshold n 1`
equals `2 * ψ (fun _ => false)` ([Bun and Thaler, Section 3.2, Lemma 4][BunThaler2015]). -/
theorem sum_mul_signVal_threshold_one_right {n : ℕ} {ψ : BitString n → ℝ}
    (hbal : ∑ z : BitString n, ψ z = 0) :
    ∑ z : BitString n, ψ z * signVal (threshold n 1 z) = 2 * ψ (fun _ => false) := by
  have hpt (z : BitString n) :
      ψ z * signVal (threshold n 1 z) = (if z = fun _ => false then 2 * ψ z else 0) - ψ z := by
    have hiff : threshold n 1 z = false ↔ z = fun _ => false := by
      simp [threshold_one_right, funext_iff]
    by_cases hz : z = fun _ => false
    · rw [hiff.mpr hz, hz, signVal_false, ite_eq_left_iff.mpr fun h => absurd rfl h]
      ring
    · have hor : threshold n 1 z = true := Bool.eq_true_of_not_eq_false (mt hiff.mp hz)
      rw [hor, signVal_true, ite_eq_right_iff.mpr fun h => absurd h hz]
      ring
  simp only [hpt, sum_sub_distrib, hbal, sub_zero, sum_ite_eq', mem_univ, ↓reduceIte]

/-- For ANY balanced function `Ψ` on `BitString m`, its correlation with `AND_m = threshold m m`
equals `-2 * Ψ (fun _ => true)` ([Bun and Thaler, Section 3.2, Lemma 4][BunThaler2015]). -/
private theorem sum_mul_signVal_threshold_self {m : ℕ} {Ψ : BitString m → ℝ}
    (hbal : ∑ y : BitString m, Ψ y = 0) :
    ∑ y : BitString m, Ψ y * signVal (threshold m m y) = -2 * Ψ (fun _ => true) := by
  have hpt (y : BitString m) :
      Ψ y * signVal (threshold m m y) = Ψ y - (if y = fun _ => true then 2 * Ψ y else 0) := by
    have hiff : threshold m m y = true ↔ y = fun _ => true := by
      simp [threshold_self, funext_iff]
    by_cases hy : y = fun _ => true
    · rw [hiff.mpr hy, hy, signVal_true, ite_eq_left_iff.mpr fun h => absurd rfl h]
      ring
    · have hand : threshold m m y = false := Bool.eq_false_of_not_eq_true (mt hiff.mp hy)
      rw [hand, signVal_false, ite_eq_right_iff.mpr fun h => absurd h hy]
      ring
  simp only [hpt, sum_sub_distrib, hbal, zero_sub, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

/-- **Automatic one-sidedness for `OR_n`**
([Sherstov, Theorem 2.3][Sherstov2013AndOr], [Bun and Thaler, Section 3.2, Lemma 4][BunThaler2015]):
every dual polynomial `IsDualPoly d γ (threshold n 1) ψ` with `0 ≤ γ` automatically has zero
false-negative mass (`falseNegMass = 0`) and false-positive mass at most `1 - γ`. -/
theorem falseNegMass_eq_zero_of_isDualPoly_threshold_one_right {n d : ℕ} {γ : ℝ}
    {ψ : BitString n → ℝ} (hψ : IsDualPoly d γ (threshold n 1) ψ) (hγ : 0 ≤ γ) :
    falseNegMass ψ (threshold n 1) = 0 ∧ falsePosMass ψ (threshold n 1) ≤ 1 - γ := by
  have hbal := sum_eq_zero_of_fourierCoeff_empty (hψ.orth ∅ (Nat.zero_le d))
  have hcorr := sum_mul_signVal_threshold_one_right hbal
  have hfn : falseNegMass ψ (threshold n 1) = 0 := by
    rw [falseNegMass, mul_eq_zero]
    refine Or.inr (sum_eq_zero fun z hz => ?_)
    obtain ⟨hneg, hfalse⟩ := (mem_filter.mp hz).2
    have hzeq : z = fun _ => false := by simpa [threshold_one_right, funext_iff] using hfalse
    have hlt : ψ z < 0 := signBit_eq_true_iff.mp hneg
    rw [hzeq] at hlt
    linarith [hψ.corr_ge]
  have hid := sum_mul_signVal_eq_one_sub_errorMasses hψ.l1_eq_one (threshold n 1)
  exact ⟨hfn, by linarith [hψ.corr_ge]⟩

/-- **Automatic one-sidedness for `AND_n`** ([Bun and Thaler, Section 3.2, Lemma 4][BunThaler2015]):
every dual polynomial `IsDualPoly d γ (threshold n n) ψ` with `0 ≤ γ` automatically has zero
false-positive mass (`falsePosMass = 0`) and false-negative mass at most `1 - γ`. -/
theorem falsePosMass_eq_zero_of_isDualPoly_threshold_self {n d : ℕ} {γ : ℝ}
    {ψ : BitString n → ℝ} (hψ : IsDualPoly d γ (threshold n n) ψ) (hγ : 0 ≤ γ) :
    falsePosMass ψ (threshold n n) = 0 ∧ falseNegMass ψ (threshold n n) ≤ 1 - γ := by
  have hbal := sum_eq_zero_of_fourierCoeff_empty (hψ.orth ∅ (Nat.zero_le d))
  have hcorr := sum_mul_signVal_threshold_self hbal
  have h1_np : ψ (fun _ => true) ≤ 0 := by linarith [hψ.corr_ge]
  have hfp : falsePosMass ψ (threshold n n) = 0 := by
    rw [falsePosMass, mul_eq_zero]
    refine Or.inr (sum_eq_zero fun z hz => ?_)
    obtain ⟨hnn, htrue⟩ := (mem_filter.mp hz).2
    have hzeq : z = fun _ => true := funext (by simpa [threshold_self] using htrue)
    have hge : 0 ≤ ψ z := signBit_eq_false_iff.mp hnn
    rw [hzeq] at hge ⊢
    rw [le_antisymm h1_np hge, abs_zero]
  have hid := sum_mul_signVal_eq_one_sub_errorMasses hψ.l1_eq_one (threshold n n)
  exact ⟨hfp, by linarith [hψ.corr_ge]⟩

/-- Shared one-sided conditional-error bound for `dualComp`: for any target bit `b : Bool`, the
`|dualComp Ψ ψ|` mass of inputs whose sign vector differs from `fun _ => b` yet whose inner
outputs all equal `b` is at most `(∑_{y ≠ const b} |Ψ y|) * η`, whenever each inner witness `ψ i`
has conditional flip mass `2 * ∑_{signBit (ψ i z) = !b ∧ g i z = b} |ψ i z| ≤ η`. -/
private theorem sum_abs_dualComp_filter_ne_const_and_all {m n : ℕ} (b : Bool) {η : ℝ}
    (Ψ : BitString m → ℝ) (g : Fin m → BooleanFunction n) (ψ : Fin m → BitString n → ℝ)
    (hψ_l1 : ∀ i, ∑ z : BitString n, |ψ i z| = 1)
    (hψ_bal : ∀ i, ∑ z : BitString n, ψ i z = 0)
    (hflip : ∀ i,
      2 * ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ i z) = !b ∧ g i z = b),
        |ψ i z| ≤ η) :
    ∑ x : BitString (m * n),
        |dualComp Ψ ψ x| *
          (if (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) ≠ (fun _ => b) ∧
              ∀ i, g i (fun j => x (finProdFinEquiv (i, j))) = b then (1 : ℝ) else 0) ≤
      (∑ y ∈ univ.filter (fun y : BitString m => y ≠ fun _ => b), |Ψ y|) * η := by
  classical
  have hpt (x : BitString (m * n)) :
      |dualComp Ψ ψ x| *
          (if (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) ≠ (fun _ => b) ∧
              ∀ i, g i (fun j => x (finProdFinEquiv (i, j))) = b then (1 : ℝ) else 0) =
        |dualComp Ψ ψ x| *
          (if (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) ≠ (fun _ => b) then
            (1 : ℝ) else 0) *
          ∏ i : Fin m,
            (if g i (fun j => x (finProdFinEquiv (i, j))) = b then (1 : ℝ) else 0) := by
    rw [Finset.prod_boole, mul_assoc]
    congr 1
    simp only [mem_univ, forall_true_left]
    split_ifs <;> first | tauto | norm_num
  simp_rw [hpt]
  rw [sum_abs_dualComp_mul_prod Ψ ψ (fun y => if y ≠ fun _ => b then 1 else 0)
    (fun i z => if g i z = b then 1 else 0), sum_mul, sum_filter]
  refine sum_le_sum fun y _ => ?_
  split_ifs with hy
  · rw [mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    let c (i : Fin m) : ℝ :=
      2 * ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ i z) = y i ∧ g i z = b), |ψ i z|
    have hc_eq (i : Fin m) :
        2 * ∑ z : BitString n,
            (if signBit (ψ i z) = y i then |ψ i z| * (if g i z = b then 1 else 0) else 0) =
          c i := by
      dsimp only [c]
      rw [sum_filter]
      exact congrArg (2 * ·) (sum_congr rfl fun z _ => by split_ifs <;> simp_all)
    simp_rw [hc_eq]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, y i₀ = !b := by
      by_contra hall
      push Not at hall
      exact hy (funext fun i => by cases hb : b <;> cases hyi : y i <;> simp_all)
    have hnn (i : Fin m) : 0 ≤ c i :=
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
    have hle1 (i : Fin m) : c i ≤ 1 := by
      have hsub := sum_le_sum_of_subset_of_nonneg
        (s := univ.filter (fun z : BitString n => signBit (ψ i z) = y i ∧ g i z = b))
        (t := univ.filter (fun z : BitString n => signBit (ψ i z) = y i))
        (f := fun z => |ψ i z|)
        (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩) fun _ _ _ => abs_nonneg _
      rw [sum_abs_filter_signBit_eq_half (hψ_l1 i) (hψ_bal i) (y i)] at hsub
      linarith
    rw [← Finset.mul_prod_erase univ c (mem_univ i₀)]
    have hrest : ∏ i ∈ univ.erase i₀, c i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => hnn i) (fun i _ => hle1 i)
    exact (mul_le_mul_of_nonneg_left hrest (hnn i₀)).trans (by linarith [hi₀ ▸ hflip i₀])
  · simp

/-- Shared one-sided dual-composition engine underlying both `isDualPoly_dualComp_and` (`b = true`)
and `isDualPoly_dualComp_or` (`b = false`). -/
private theorem isDualPoly_dualComp_oneSided {m n D d : ℕ} (b : Bool) {γ_F η : ℝ}
    {F : BooleanFunction m} {Ψ : BitString m → ℝ}
    {g : Fin m → BooleanFunction n} {ψ : Fin m → BitString n → ℝ} {γ_g : Fin m → ℝ}
    (hΨ : IsDualPoly D γ_F F Ψ)
    (hψ : ∀ i, IsDualPoly d (γ_g i) (g i) (ψ i))
    (hflip : ∀ i,
      2 * ∑ z ∈ univ.filter (fun z : BitString n => signBit (ψ i z) = !b ∧ g i z = b),
        |ψ i z| ≤ η)
    (hconst : γ_F / 2 ≤ |Ψ (fun _ => b)|)
    (hno_other : ∀ x : BitString (m * n),
      ¬ ((fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) ≠ (fun _ => b) ∧
          ∀ i, g i (fun j => x (finProdFinEquiv (i, j))) = b) →
      dualComp Ψ ψ x *
        (signVal (F fun i => g i fun j => x (finProdFinEquiv (i, j))) -
         signVal (F fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j))))) = 0) :
    IsDualPoly ((D + 1) * (d + 1) - 1) (γ_F - (2 - γ_F) * η)
      (fun x : BitString (m * n) => F fun i => g i fun j => x (finProdFinEquiv (i, j)))
      (dualComp Ψ ψ) := by
  classical
  have hΨ_bal := sum_eq_zero_of_fourierCoeff_empty (hΨ.orth ∅ (Nat.zero_le D))
  have hψ_bal (i : Fin m) := sum_eq_zero_of_fourierCoeff_empty ((hψ i).orth ∅ (Nat.zero_le d))
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
    subst hm0
    have h1 := hΨ.l1_eq_one
    simp only [Fintype.sum_unique] at h1 hΨ_bal
    norm_num [hΨ_bal] at h1
  have hη_nn : 0 ≤ η :=
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)).trans (hflip ⟨0, hm⟩)
  refine ⟨fun S hS => fourierCoeff_dualComp_eq_zero hΨ.orth (fun i => (hψ i).orth) S
      (by
        have hpos : 1 ≤ (D + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos D) (Nat.succ_pos d)
        omega),
    sum_abs_dualComp hΨ.l1_eq_one (fun i => (hψ i).l1_eq_one) hψ_bal, ?_⟩
  let Fg (x : BitString (m * n)) : Bool := F fun i => g i fun j => x (finProdFinEquiv (i, j))
  let Fy (x : BitString (m * n)) : Bool :=
    F fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))
  have hbase := sum_dualComp_mul_signVal_signBit Ψ (fun i => (hψ i).l1_eq_one) hψ_bal F
  have hdiff :
      ∑ x : BitString (m * n), dualComp Ψ ψ x * signVal (Fg x) -
          ∑ x : BitString (m * n), dualComp Ψ ψ x * signVal (Fy x) =
        ∑ x : BitString (m * n), dualComp Ψ ψ x * (signVal (Fg x) - signVal (Fy x)) := by
    simp only [← sum_sub_distrib, ← mul_sub]
  have hmass_rest :
      ∑ y ∈ univ.filter (fun y : BitString m => y ≠ fun _ => b), |Ψ y| ≤ 1 - γ_F / 2 := by
    have hpart := Finset.add_sum_erase (univ : Finset (BitString m)) (fun y => |Ψ y|)
      (mem_univ (fun _ => b))
    rw [Finset.filter_ne']
    linarith [hΨ.l1_eq_one]
  have hsum_err :=
    (sum_abs_dualComp_filter_ne_const_and_all b Ψ g ψ
      (fun i => (hψ i).l1_eq_one) hψ_bal hflip).trans
      (mul_le_mul_of_nonneg_right hmass_rest hη_nn)
  have herr_le :
      |∑ x : BitString (m * n), dualComp Ψ ψ x * (signVal (Fg x) - signVal (Fy x))| ≤
        (2 - γ_F) * η := by
    have hpt :
        ∑ x : BitString (m * n), |dualComp Ψ ψ x * (signVal (Fg x) - signVal (Fy x))| ≤
          2 * ∑ x : BitString (m * n), |dualComp Ψ ψ x| *
            (if (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) ≠ (fun _ => b) ∧
                ∀ i, g i (fun j => x (finProdFinEquiv (i, j))) = b then (1 : ℝ) else 0) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      split_ifs with hcond
      · rw [abs_mul, mul_one]
        have h2 : |signVal (Fg x) - signVal (Fy x)| ≤ 2 := by
          cases Fg x <;> cases Fy x <;> norm_num [signVal]
        linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (dualComp Ψ ψ x))]
      · rw [hno_other x hcond, abs_zero, mul_zero, mul_zero]
    linarith [abs_sum_le_sum_abs (fun x => dualComp Ψ ψ x * (signVal (Fg x) - signVal (Fy x))) univ,
      hpt, hsum_err]
  linarith [hΨ.corr_ge, hbase, hdiff, (abs_le.mp herr_le).1]

private lemma eq_not_of_sum_abs_filter_eq_zero {n : ℕ} {ψ : BitString n → ℝ}
    {g : BooleanFunction n} {s t : Bool}
    (h0 : ∑ w ∈ univ.filter (fun w : BitString n => signBit (ψ w) = s ∧ g w = t), |ψ w| = 0)
    {z : BitString n} (hs : signBit (ψ z) = s) (hne : ψ z ≠ 0) : g z = !t := by
  by_contra hg
  have hgt : g z = t := by cases h : g z <;> cases t <;> simp_all
  have hle : |ψ z| ≤
      ∑ w ∈ univ.filter (fun w : BitString n => signBit (ψ w) = s ∧ g w = t), |ψ w| :=
    single_le_sum (f := fun w : BitString n => |ψ w|) (fun _ _ => abs_nonneg _)
      (mem_filter.mpr ⟨mem_univ z, hs, hgt⟩)
  linarith [abs_pos.mpr hne]

/-- **Bun–Thaler one-sided block composition for `AND_m ∘ g`**
([Bun and Thaler, Section 3.2, pp. 5–7][BunThaler2015]):
composing any dual witness `Ψ` for `AND_m = threshold m m` with inner dual witnesses `ψ i` having
zero false-negative mass (`falseNegMass (ψ i) (g i) = 0`) and false-positive mass at most `η`
preserves correlation at least `γ_F - (2 - γ_F) * η` (independent of `m`) and pure high degree
`> (D + 1) * (d + 1) - 1`. -/
theorem isDualPoly_dualComp_and {m n D d : ℕ} {γ_F η : ℝ}
    {Ψ : BitString m → ℝ} {g : Fin m → BooleanFunction n} {ψ : Fin m → BitString n → ℝ}
    {γ_g : Fin m → ℝ}
    (hΨ : IsDualPoly D γ_F (threshold m m) Ψ)
    (hψ : ∀ i, IsDualPoly d (γ_g i) (g i) (ψ i))
    (hfn : ∀ i, falseNegMass (ψ i) (g i) = 0)
    (hfp : ∀ i, falsePosMass (ψ i) (g i) ≤ η) :
    IsDualPoly ((D + 1) * (d + 1) - 1) (γ_F - (2 - γ_F) * η)
      (fun x : BitString (m * n) =>
        threshold m m fun i => g i fun j => x (finProdFinEquiv (i, j)))
      (dualComp Ψ ψ) := by
  have hcorr := sum_mul_signVal_threshold_self
    (sum_eq_zero_of_fourierCoeff_empty (hΨ.orth ∅ (Nat.zero_le D)))
  have hconst : γ_F / 2 ≤ |Ψ (fun _ => true)| :=
    (by linarith [hΨ.corr_ge] : γ_F / 2 ≤ -Ψ (fun _ => true)).trans (neg_le_abs _)
  have hno_fn (i : Fin m) (z : BitString n) (hs : signBit (ψ i z) = true) : g i z = true :=
    eq_not_of_sum_abs_filter_eq_zero (s := true) (t := false) (by simpa [falseNegMass] using hfn i)
      hs (signBit_eq_true_iff.mp hs).ne
  refine isDualPoly_dualComp_oneSided true hΨ hψ (fun i => by simpa [falsePosMass] using hfp i)
    hconst fun x hcond => ?_
  have heq :
      threshold m m (fun i => g i fun j => x (finProdFinEquiv (i, j))) =
        threshold m m (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) := by
    simp only [threshold_self, decide_eq_decide]
    by_cases hy : (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) = fun _ => true
    · exact ⟨fun _ i => congrFun hy i, fun _ i => hno_fn i _ (congrFun hy i)⟩
    · exact ⟨fun hg => absurd ⟨hy, hg⟩ hcond, fun h => absurd (funext h) hy⟩
  simp [heq]

/-- **Bun–Thaler one-sided block composition for `OR_m ∘ g`** (De Morgan dual of
`isDualPoly_dualComp_and`): composing any dual witness `Ψ` for `OR_m = threshold m 1` with inner
dual witnesses `ψ i` having zero false-positive mass (`falsePosMass (ψ i) (g i) = 0`) and
false-negative mass at most `η` preserves correlation at least `γ_F - (2 - γ_F) * η`. -/
theorem isDualPoly_dualComp_or {m n D d : ℕ} {γ_F η : ℝ}
    {Ψ : BitString m → ℝ} {g : Fin m → BooleanFunction n} {ψ : Fin m → BitString n → ℝ}
    {γ_g : Fin m → ℝ}
    (hΨ : IsDualPoly D γ_F (threshold m 1) Ψ)
    (hψ : ∀ i, IsDualPoly d (γ_g i) (g i) (ψ i))
    (hfp : ∀ i, falsePosMass (ψ i) (g i) = 0)
    (hfn : ∀ i, falseNegMass (ψ i) (g i) ≤ η) :
    IsDualPoly ((D + 1) * (d + 1) - 1) (γ_F - (2 - γ_F) * η)
      (fun x : BitString (m * n) =>
        threshold m 1 fun i => g i fun j => x (finProdFinEquiv (i, j)))
      (dualComp Ψ ψ) := by
  have hcorr := sum_mul_signVal_threshold_one_right
    (sum_eq_zero_of_fourierCoeff_empty (hΨ.orth ∅ (Nat.zero_le D)))
  have hconst : γ_F / 2 ≤ |Ψ (fun _ => false)| :=
    (by linarith [hΨ.corr_ge] : γ_F / 2 ≤ Ψ (fun _ => false)).trans (le_abs_self _)
  have hno_fp (i : Fin m) (z : BitString n) (hpos : 0 < ψ i z) : g i z = false :=
    eq_not_of_sum_abs_filter_eq_zero (s := false) (t := true) (by simpa [falsePosMass] using hfp i)
      (signBit_eq_false_iff.mpr hpos.le) hpos.ne'
  refine isDualPoly_dualComp_oneSided false hΨ hψ (fun i => by simpa [falseNegMass] using hfn i)
    hconst fun x hcond => ?_
  by_cases hzero : ∃ i, ψ i (fun j => x (finProdFinEquiv (i, j))) = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hd0 : dualComp Ψ ψ x = 0 := by
      unfold dualComp
      rw [prod_eq_zero (mem_univ i₀) (by simp [hi₀]), mul_zero]
    simp [hd0]
  · push Not at hzero
    have heq :
        threshold m 1 (fun i => g i fun j => x (finProdFinEquiv (i, j))) =
          threshold m 1 (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) := by
      simp only [threshold_one_right, decide_eq_decide]
      by_cases hy : (fun i => signBit (ψ i fun j => x (finProdFinEquiv (i, j)))) = fun _ => false
      · constructor
        · rintro ⟨i, hi⟩
          have hge : 0 ≤ ψ i (fun j => x (finProdFinEquiv (i, j))) :=
            signBit_eq_false_iff.mp (congrFun hy i)
          have hgf := hno_fp i _ (lt_of_le_of_ne hge (Ne.symm (hzero i)))
          rw [hgf] at hi
          exact absurd hi Bool.false_ne_true
        · rintro ⟨i, hi⟩
          rw [congrFun hy i] at hi
          exact absurd hi Bool.false_ne_true
      · have hex_y : ∃ i, signBit (ψ i fun j => x (finProdFinEquiv (i, j))) = true := by
          by_contra hall
          push Not at hall
          exact hy (funext fun i => Bool.eq_false_of_not_eq_true (hall i))
        have hex_g : ∃ i, g i (fun j => x (finProdFinEquiv (i, j))) = true := by
          by_contra hall
          push Not at hall
          exact hcond ⟨hy, fun i => Bool.eq_false_of_not_eq_true (hall i)⟩
        exact ⟨fun _ => hex_y, fun _ => hex_g⟩
    simp [heq]

end Cslib.QueryComplexity
