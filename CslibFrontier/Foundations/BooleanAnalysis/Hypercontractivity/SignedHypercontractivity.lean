/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity.TwoPoint
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.BitString.Rademacher
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed-Correlation Hypercontractivity and Average-Case Fourth Moment

The uniform noise operator `T_ρ` satisfies `T_{-ρ} f(x) = T_ρ f(¬x)`
(`BitString.noiseOp_neg`), where `¬x` complements every bit of `x`. Since bit complementation is a
bijection on the cube, `‖T_{-ρ} f‖_q = ‖T_ρ f‖_q` (`BitString.lpNorm_noiseOp_neg`), lifting the
`(p, 2)`, `(2, q)`, `(p, q)`, two-function, and small-set expansion theorems of
`CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity` and
`CslibFrontier.Foundations.BooleanAnalysis.SmallSetExpansion` from `0 ≤ ρ` to every signed
correlation `-1 ≤ ρ ≤ 1`:

* `BitString.lpNorm_two_noiseOp_le_of_abs_le`: `‖T_ρ f‖_2 ≤ ‖f‖_p` for `1 ≤ p ≤ 2`,
  `|ρ| ≤ √(p - 1)`.
* `BitString.lpNorm_noiseOp_le_lpNorm_two_of_abs_le`: `‖T_ρ f‖_q ≤ ‖f‖_2` for `2 ≤ q`,
  `|ρ| ≤ 1 / √(q - 1)`.
* `BitString.lpNorm_noiseOp_le_lpNorm_of_abs_le`: `‖T_ρ f‖_q ≤ ‖f‖_p` for `1 ≤ p ≤ 2 ≤ q`,
  `|ρ| ≤ √((p - 1) / (q - 1))`.
* `BitString.expect_noiseOp_pow_four_le_of_sq_le`: `𝔼 (T_ρ f)⁴ ≤ (𝔼 f²)²` for `ρ² ≤ 1/3`.
* `BitString.abs_expect_mul_noiseOp_le_lpNorm_mul_lpNorm`:
  `|𝔼_x f x · T_ρ g x| ≤ ‖f‖_{1 + r} ‖g‖_{1 + s}` for `0 ≤ r, s ≤ 1`, `|ρ| ≤ √(r s)`.
* `BitString.abs_noiseStability_le_lpNorm_sq` and `BitString.abs_noiseStability_indicator_le`:
  `|Stab_ρ[f]| ≤ ‖f‖_{1 + |ρ|}²` and `|Stab_ρ[1_A]| ≤ α ^ (2 / (1 + |ρ|))` for `|ρ| ≤ 1`,
  together with the failing control `BitString.noiseStability_neg_exceeds_unsigned_exponent`
  showing that dropping the absolute value in the exponent breaks at `ρ = -1/3, α = 1/2`
  (`1/6 > 1/8`).

We also prove an elementary closed-form average over all Boolean functions
`f : (ι → Bool) → Bool` of the `(2, 4)` hypercontractive fourth moment
(`BitString.expect_expect_noiseOp_pow_four_signVal`):
`𝔼_f [𝔼_x (T_ρ ((-1)^f) x)⁴] = 3 ((1 + ρ²) / 2) ^ (2 n) - 2 ((1 + 6 ρ² + ρ⁴) / 8) ^ n`,
which at `ρ² = 1/3` specializes to `3 (4 / 9) ^ n - 2 (7 / 18) ^ n`
(`BitString.expect_expect_noiseOp_pow_four_signVal_one_third`).

O'Donnell [ODonnell2014, Chapter 9] states the hypercontractivity and small-set expansion
theorems for nonnegative `0 ≤ ρ`; bit-complementation `T_{-ρ} f(x) = T_ρ f(¬x)` extends each
bound in the `1 ≤ p ≤ 2 ≤ q` range to all signed `ρ ∈ [-1, 1]`, matching the even condition
`(q - 1) r² ≤ p - 1` of [Bonami, Chapitre III, Théorème 3, pp. 376–380][Bonami1970].

## References

* [A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*][Bonami1970]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Bit-complementation symmetry of `noiseOp` -/

omit [Fintype ι] [DecidableEq ι] in
/-- Complementing every bit multiplies `chi ℝ S` by `(-1) ^ #S`. -/
theorem chi_comp_not (S : Finset ι) (x : ι → Bool) :
    chi ℝ S (fun i => !x i) = (-1 : ℝ) ^ #S * chi ℝ S x := by
  rw [chi_eq_prod_signVal, chi_eq_prod_signVal, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [signVal_not]
  ring

/-- Negating the correlation parameter complements the input of `noiseOp`. -/
theorem noiseOp_neg (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    noiseOp (-ρ) f x = noiseOp ρ f (fun i => !x i) := by
  rw [noiseOp_eq_sum, noiseOp_eq_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [chi_comp_not, neg_eq_neg_one_mul, mul_pow]
  ring

/-- Negating the correlation parameter is equivalently applying `noiseOp ρ` to `f ∘ (¬·)`. -/
theorem noiseOp_neg_eq_noiseOp_comp_not (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    noiseOp (-ρ) f x = noiseOp ρ (fun y => f fun i => !y i) x := by
  rw [noiseOp_neg, noiseOp, noiseOp]
  refine congrArg (bernoulliAverage ((1 - ρ) / 2)) (funext fun P => congrArg f (funext fun i => ?_))
  change (!x i) + P i = !(x i + P i)
  cases x i <;> cases P i <;> rfl

/-- Bit complementation is an involution preserving `L^q` norms. -/
theorem lpNorm_comp_not (q : ℝ) (f : (ι → Bool) → ℝ) :
    lpNorm q (fun x : ι → Bool => f fun i => !x i) = lpNorm q f := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun (x : ι → Bool) (i : ι) => !x i
      invFun := fun (x : ι → Bool) (i : ι) => !x i
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  exact lpNorm_equiv e q f

/-- Negating `ρ` preserves the `L^q` norm of `T_ρ f`. -/
theorem lpNorm_noiseOp_neg (q ρ : ℝ) (f : (ι → Bool) → ℝ) :
    lpNorm q (noiseOp (-ρ) f) = lpNorm q (noiseOp ρ f) := by
  have h : noiseOp (-ρ) f = fun x => noiseOp ρ f fun i => !x i := funext (noiseOp_neg ρ f)
  rw [h, lpNorm_comp_not]

/-- The `L^q` norm of `T_ρ f` depends only on `|ρ|`. -/
theorem lpNorm_noiseOp_abs (q ρ : ℝ) (f : (ι → Bool) → ℝ) :
    lpNorm q (noiseOp ρ f) = lpNorm q (noiseOp |ρ| f) := by
  rcases le_total 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, lpNorm_noiseOp_neg]

/-! ### Signed hypercontractivity and small-set expansion -/

/-- **Signed `(p, 2)`-Hypercontractivity**: for `1 ≤ p ≤ 2` and `|ρ| ≤ √(p - 1)`,
`‖T_ρ f‖_2 ≤ ‖f‖_p`, extending the `0 ≤ ρ` bound of
[O'Donnell, Chapter 9, p. 248; Section 9.4, pp. 260–261][ODonnell2014] (and the `q = 2` case of
[Bonami, Chapitre III, Théorème 3, pp. 376–380][Bonami1970]) via bit complementation. -/
theorem lpNorm_two_noiseOp_le_of_abs_le {p ρ : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hρ : |ρ| ≤ √(p - 1)) (f : (ι → Bool) → ℝ) :
    lpNorm 2 (noiseOp ρ f) ≤ lpNorm p f := by
  rw [lpNorm_noiseOp_abs]
  exact lpNorm_two_noiseOp_le hp hp' (abs_nonneg ρ) hρ f

/-- **Signed `(2, q)`-Hypercontractivity**: for `2 ≤ q` and `|ρ| ≤ 1 / √(q - 1)`,
`‖T_ρ f‖_q ≤ ‖f‖_2`, extending the `0 ≤ ρ` bound of
[O'Donnell, Chapter 9, p. 247; Section 9.4, pp. 260–261][ODonnell2014] (and the `p = 2` case of
[Bonami, Chapitre III, Théorème 3, pp. 376–380][Bonami1970]) via bit complementation. -/
theorem lpNorm_noiseOp_le_lpNorm_two_of_abs_le {q ρ : ℝ} (hq : 2 ≤ q)
    (hρ : |ρ| ≤ (√(q - 1))⁻¹) (f : (ι → Bool) → ℝ) :
    lpNorm q (noiseOp ρ f) ≤ lpNorm 2 f := by
  rw [lpNorm_noiseOp_abs]
  exact lpNorm_noiseOp_le_lpNorm_two hq (abs_nonneg ρ) hρ f

/-- **Signed `(p, q)`-Hypercontractivity** for `1 ≤ p ≤ 2 ≤ q` and `|ρ| ≤ √((p - 1) / (q - 1))`:
`‖T_ρ f‖_q ≤ ‖f‖_p`, extending the `0 ≤ ρ` bound of
[O'Donnell, Chapter 9, p. 247; Exercise 9.17, p. 273][ODonnell2014] (and the `p ≤ 2 ≤ q` case of
[Bonami, Chapitre III, Théorème 3, pp. 376–380][Bonami1970]) via bit complementation. -/
theorem lpNorm_noiseOp_le_lpNorm_of_abs_le {p q ρ : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : 2 ≤ q)
    (hρ : |ρ| ≤ √((p - 1) / (q - 1))) (f : (ι → Bool) → ℝ) :
    lpNorm q (noiseOp ρ f) ≤ lpNorm p f := by
  rw [lpNorm_noiseOp_abs]
  exact lpNorm_noiseOp_le_lpNorm hp hp' hq (abs_nonneg ρ) hρ f

/-- **Signed `(2, 4)`-Hypercontractivity**: for `ρ² ≤ 1/3`, `𝔼 (T_ρ f)⁴ ≤ (𝔼 f²)²`, extending
[O'Donnell, (2, 4)-Hypercontractivity Theorem, Section 9.2, p. 253][ODonnell2014] to signed `ρ`. -/
theorem expect_noiseOp_pow_four_le_of_sq_le {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1 / 3)
    (f : (ι → Bool) → ℝ) :
    𝔼 x, noiseOp ρ f x ^ 4 ≤ (𝔼 x, f x ^ 2) ^ 2 := by
  have habs : |ρ| ≤ (√(4 - 1 : ℝ))⁻¹ := by
    have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
    have hsq : |ρ| ^ 2 ≤ ((√3)⁻¹) ^ 2 := by
      rw [sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hle := abs_le_of_sq_le_sq hsq (inv_nonneg.2 h3.le)
    rw [show (4 : ℝ) - 1 = 3 by norm_num]
    rwa [abs_of_nonneg (abs_nonneg ρ)] at hle
  have h4 := pow_le_pow_left₀ (lpNorm_nonneg _ _)
    (lpNorm_noiseOp_le_lpNorm_two_of_abs_le (by norm_num : (2 : ℝ) ≤ 4) habs f) 4
  rw [show lpNorm 2 f ^ 4 = (lpNorm 2 f ^ 2) ^ 2 by ring, lpNorm_two_sq,
    ← Real.rpow_natCast, Nat.cast_ofNat, lpNorm_rpow (by norm_num)] at h4
  simpa only [Real.rpow_ofNat, Even.pow_abs (by decide : Even 4)] using h4

/-- One-sided signed two-function hypercontractivity. -/
private theorem expect_mul_noiseOp_le_of_abs_le {r s ρ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hρ : |ρ| ≤ √(r * s)) (f g : (ι → Bool) → ℝ) :
    𝔼 x, f x * noiseOp ρ g x ≤ lpNorm (1 + r) f * lpNorm (1 + s) g := by
  rcases le_total 0 ρ with h | h
  · exact expect_mul_noiseOp_le_lpNorm_mul_lpNorm hr hr' hs hs' h (abs_of_nonneg h ▸ hρ) f g
  · have hrew : (fun x => f x * noiseOp ρ g x) =
        fun x => f x * noiseOp (-ρ) (fun y => g fun i => !y i) x :=
      funext fun x => by
        have hn := noiseOp_neg_eq_noiseOp_comp_not (-ρ) g x
        rw [neg_neg] at hn
        rw [hn]
    rw [hrew]
    refine (expect_mul_noiseOp_le_lpNorm_mul_lpNorm hr hr' hs hs' (neg_nonneg.2 h)
      (abs_of_nonpos h ▸ hρ) f (fun y => g fun i => !y i)).trans_eq ?_
    rw [lpNorm_comp_not]

/-- **Signed Weak Two-Function Hypercontractivity**: for `0 ≤ r, s ≤ 1` and `|ρ| ≤ √(r s)`,
`|𝔼_x f x · T_ρ g x| ≤ ‖f‖_{1 + r} ‖g‖_{1 + s}`, extending
[O'Donnell, (Weak) Two-Function Hypercontractivity Theorem, Section 9.4, p. 260][ODonnell2014] to
signed `ρ`. -/
theorem abs_expect_mul_noiseOp_le_lpNorm_mul_lpNorm {r s ρ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hρ : |ρ| ≤ √(r * s)) (f g : (ι → Bool) → ℝ) :
    |𝔼 x, f x * noiseOp ρ g x| ≤ lpNorm (1 + r) f * lpNorm (1 + s) g := by
  refine abs_le.2 ⟨?_, expect_mul_noiseOp_le_of_abs_le hr hr' hs hs' hρ f g⟩
  have hneg := expect_mul_noiseOp_le_of_abs_le hr hr' hs hs' hρ (fun x => -f x) g
  have hlp : lpNorm (1 + r) (fun x => -f x) = lpNorm (1 + r) f := by
    simp only [lpNorm, abs_neg]
  have hexp : 𝔼 x, (-f x) * noiseOp ρ g x = -(𝔼 x, f x * noiseOp ρ g x) := by
    simp only [neg_mul, expect_neg_distrib]
  rw [hlp, hexp] at hneg
  linarith

/-- **Signed noise-stability hypercontractivity**: for `|ρ| ≤ 1`,
`|Stab_ρ[f]| ≤ ‖f‖_{1 + |ρ|}²`, extending
[O'Donnell, (p, 2)-Hypercontractivity Theorem, Chapter 9, p. 248; Section 9.4, p. 260][ODonnell2014]
to signed `ρ`. -/
theorem abs_noiseStability_le_lpNorm_sq {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : (ι → Bool) → ℝ) :
    |noiseStability ρ f| ≤ lpNorm (1 + |ρ|) f ^ 2 := by
  simpa only [sq, noiseStability] using
    abs_expect_mul_noiseOp_le_lpNorm_mul_lpNorm (abs_nonneg ρ) hρ (abs_nonneg ρ) hρ
      (Real.sqrt_mul_self (abs_nonneg ρ)).ge f f

/-- **Signed Small-Set Expansion Theorem**: for `|ρ| ≤ 1` and any set `A` of volume `α`,
`|Stab_ρ[1_A]| ≤ α ^ (2 / (1 + |ρ|))`, extending
[O'Donnell, Small-Set Expansion Theorem, Section 9.5, p. 264][ODonnell2014] to signed `ρ`. -/
theorem abs_noiseStability_indicator_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (A : Set (ι → Bool)) :
    |noiseStability ρ (A.indicator 1)| ≤
      (𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x) ^ (2 / (1 + |ρ|)) := by
  have hα : 0 ≤ 𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x :=
    expect_nonneg fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hpos : (0 : ℝ) < 1 + |ρ| := by linarith [abs_nonneg ρ]
  refine (abs_noiseStability_le_lpNorm_sq hρ _).trans_eq ?_
  rw [lpNorm_indicator_one hpos.ne', ← Real.rpow_two, ← Real.rpow_mul hα, inv_mul_eq_div]

/-- **Sharp failing control for unsigned exponent in signed SSE**: at `ρ = -1/3`, the single-bit
indicator `1_{{false}}` (`α = 1/2`) has `Stab_{-1/3}[1_A] = 1/6 > 1/8 = α ^ (2 / (1 + ρ))`,
proving that `|ρ|` in the exponent of `abs_noiseStability_indicator_le` cannot be dropped. -/
theorem noiseStability_neg_exceeds_unsigned_exponent :
    let A : Set (Unit → Bool) := {fun _ => false}
    noiseStability (-1 / 3 : ℝ) (A.indicator 1) = 1 / 6 ∧
    (𝔼 x, A.indicator (1 : (Unit → Bool) → ℝ) x) ^ (2 / (1 + (-1 / 3 : ℝ))) = 1 / 8 ∧
    (1 / 8 : ℝ) < 1 / 6 := by
  intro A
  have hfalse : A.indicator (1 : (Unit → Bool) → ℝ) (fun _ => false) = 1 := by
    simp [A]
  have htrue : A.indicator (1 : (Unit → Bool) → ℝ) (fun _ => true) = 0 := by
    have hne : (fun _ : Unit => true) ≠ fun _ => false := fun h => by simpa using congrFun h ()
    simp [A, hne]
  have hα : (𝔼 x, A.indicator (1 : (Unit → Bool) → ℝ) x) = 1 / 2 := by
    rw [Fintype.expect_unique_bool, hfalse, htrue]
    norm_num
  have hstab : noiseStability (-1 / 3 : ℝ) (A.indicator 1) = 1 / 6 := by
    rw [noiseStability, Fintype.expect_unique_bool, noiseOp_unit, noiseOp_unit]
    simp only [Bool.not_false, Bool.not_true, hfalse, htrue]
    norm_num
  refine ⟨hstab, ?_, by norm_num⟩
  rw [hα, show (2 : ℝ) / (1 + (-1 / 3 : ℝ)) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

/-! ### Exact all-`n` average fourth moment over random Boolean functions -/

/-- Sum of `k`-th powers of `bernoulliWeight p` over the cube `ι → Bool`. -/
private theorem sum_bernoulliWeight_pow (p : ℝ) (k : ℕ) :
    (∑ P : ι → Bool, bernoulliWeight p P ^ k) = ((1 - p) ^ k + p ^ k) ^ Fintype.card ι := by
  have hpow (P : ι → Bool) :
      bernoulliWeight p P ^ k = ∏ i : ι, (if P i then p ^ k else (1 - p) ^ k) := by
    rw [bernoulliWeight, ← prod_pow]
    exact prod_congr rfl fun i _ => by split_ifs <;> rfl
  simp_rw [hpow]
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then p ^ k else (1 - p) ^ k)]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, prod_const, card_univ]
  ring

/-- **Exact all-`n` average fourth moment over random Boolean functions**: averaging over all
`f : (ι → Bool) → Bool` (`n = |ι|`),
`𝔼_f [𝔼_x (T_ρ ((-1)^f) x)⁴] = 3 ((1 + ρ²) / 2) ^ (2n) - 2 ((1 + 6ρ² + ρ⁴) / 8) ^ n`. -/
theorem expect_expect_noiseOp_pow_four_signVal (ρ : ℝ) :
    (𝔼 f : (ι → Bool) → Bool, 𝔼 x : ι → Bool, noiseOp ρ (fun y => signVal (f y)) x ^ 4) =
      3 * ((1 + ρ ^ 2) / 2) ^ (2 * Fintype.card ι) -
        2 * ((1 + 6 * ρ ^ 2 + ρ ^ 4) / 8) ^ Fintype.card ι := by
  rw [expect_comm]
  have hinner (x : ι → Bool) :
      (𝔼 f : (ι → Bool) → Bool, noiseOp ρ (fun y => signVal (f y)) x ^ 4) =
        3 * ((1 + ρ ^ 2) / 2) ^ (2 * Fintype.card ι) -
          2 * ((1 + 6 * ρ ^ 2 + ρ ^ 4) / 8) ^ Fintype.card ι := by
    let e : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun P => x + P
        invFun := fun y => x + y
        left_inv := fun P => funext fun i => by
          change x i + (x i + P i) = P i
          cases x i <;> cases P i <;> rfl
        right_inv := fun y => funext fun i => by
          change x i + (x i + y i) = y i
          cases x i <;> cases y i <;> rfl }
    have hnoise (f : (ι → Bool) → Bool) :
        noiseOp ρ (fun y => signVal (f y)) x =
          ∑ y : ι → Bool, bernoulliWeight ((1 - ρ) / 2) (x + y) * signVal (f y) := by
      rw [noiseOp, bernoulliAverage]
      exact Fintype.sum_equiv e _ _ fun P => by
        change bernoulliWeight ((1 - ρ) / 2) P * signVal (f (x + P)) =
          bernoulliWeight ((1 - ρ) / 2) (x + (x + P)) * signVal (f (x + P))
        have hxx : x + (x + P) = P := e.left_inv P
        rw [hxx]
    simp_rw [hnoise]
    rw [expect_sum_mul_signVal_pow_four]
    have hsum_k (k : ℕ) :
        (∑ y : ι → Bool, bernoulliWeight ((1 - ρ) / 2) (x + y) ^ k) =
          ((1 - (1 - ρ) / 2) ^ k + ((1 - ρ) / 2) ^ k) ^ Fintype.card ι := by
      rw [← sum_bernoulliWeight_pow (ι := ι) ((1 - ρ) / 2) k]
      exact Fintype.sum_equiv e.symm _ _ fun y => rfl
    rw [hsum_k 2, hsum_k 4, ← pow_mul, mul_comm (Fintype.card ι) 2]
    congr 2
    · congr 1
      ring
    · congr 1
      ring
  simp_rw [hinner, Fintype.expect_const]

/-- **All-`n` random-Boolean-function `(2, 4)` average at `ρ² = 1/3`**:
`𝔼_f [𝔼_x (T_ρ ((-1)^f) x)⁴] = 3 (4 / 9) ^ n - 2 (7 / 18) ^ n`. -/
theorem expect_expect_noiseOp_pow_four_signVal_one_third {ρ : ℝ} (hρ : ρ ^ 2 = 1 / 3) :
    (𝔼 f : (ι → Bool) → Bool, 𝔼 x : ι → Bool, noiseOp ρ (fun y => signVal (f y)) x ^ 4) =
      3 * (4 / 9 : ℝ) ^ Fintype.card ι - 2 * (7 / 18 : ℝ) ^ Fintype.card ι := by
  rw [expect_expect_noiseOp_pow_four_signVal, show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ, pow_mul]
  norm_num

end Cslib.BitString
