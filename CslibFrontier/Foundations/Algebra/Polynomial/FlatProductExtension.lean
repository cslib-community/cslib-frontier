/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Flat polynomial extensions of the Boolean product

Over any commutative ring `K`, the product `∏ k : Fin m, c k` of `m` Boolean values is realized on
`{0, 1} ^ m` by the monomial `∏ k, X k`, whose Taylor expansion around a Boolean point `c` has
linear and higher-order noise terms. Following Section 3.4 (Lemma 7 and Equations (15)–(19),
pp. 15–16) of Ball, Podolskii, and Prior [BallPodolskiiPrior2026], this module constructs a
symmetric multivariate polynomial `flatProductPoly K d m` of total degree at most `m + 2 * d` that
agrees with the product on `{0, 1} ^ m` and is flat to order `d` around every Boolean point: all
shifted monomial coefficients of total degree `1, …, d` vanish.

The construction starts from the univariate step polynomial
`stepPoly K d = ∑ j = d + 1 .. 2 * d + 1, C(2 * d + 1, j) * X ^ j * (1 - X) ^ (2 * d + 1 - j)`,
expands it in powers of the monic quadratic `X ^ 2 - X` via iterated Euclidean division
(`quadAdicConst`, `quadAdicLin`), forms the truncated product over exponent tuples summing to at
most `d` (`flatProductPoly`), and homogenizes it to degree `m + 2 * d` (`homogFlatProductPoly`).

## Main definitions

* `Cslib.Polynomial.FlatProductExtension.stepPoly`: the univariate degree-`(2 * d + 1)` flat step
  polynomial `φ(X) = ∑ j = d + 1 .. 2 * d + 1, C(2 * d + 1, j) * X ^ j * (1 - X) ^ (2 * d + 1 - j)`.
* `Cslib.Polynomial.FlatProductExtension.quadPoly`, `iterDivQuad`, `quadAdicConst`, `quadAdicLin`:
  the monic quadratic `X ^ 2 - X` and the coefficients of the unique `(X ^ 2 - X)`-adic expansion.
* `Cslib.Polynomial.FlatProductExtension.boundedExponents`: exponent tuples `Fin m → Fin (d + 1)`
  whose coordinate sum is at most `d`.
* `Cslib.Polynomial.FlatProductExtension.highDegreeExponents`: exponent vectors `ν : Fin m →₀ ℕ`
  with `d < |ν| ≤ D`.
* `Cslib.Polynomial.FlatProductExtension.flatProductPoly`: the symmetric flat product extension
  `P_m` of Equation (15).
* `Cslib.Polynomial.FlatProductExtension.flatProductPolyShift`: the shifted polynomial
  `P_m(c + Z)` in `MvPolynomial (Fin m) K`.
* `Cslib.Polynomial.FlatProductExtension.homogFlatProductPoly`: the degree-`(m + 2 * d)`
  homogenization `P_m^h(z; y_1, …, y_m)` of Equation (18).

## Main results

* `Cslib.Polynomial.FlatProductExtension.X_pow_dvd_stepPoly`,
  `Cslib.Polynomial.FlatProductExtension.one_sub_X_pow_dvd_one_sub_stepPoly`,
  `Cslib.Polynomial.FlatProductExtension.X_pow_dvd_stepPoly_comp_shift_sub`: divisibility and
  flatness of `stepPoly` around `0` and `1` (Equation (17)).
* `Cslib.Polynomial.FlatProductExtension.stepPoly_eq_sum_quadAdic`: exact `(X ^ 2 - X)`-adic
  expansion of `stepPoly`.
* `Cslib.Polynomial.FlatProductExtension.totalDegree_flatProductPoly_le`,
  `Cslib.Polynomial.FlatProductExtension.rename_flatProductPoly`,
  `Cslib.Polynomial.FlatProductExtension.flatProductPoly_shift_coeff`: **Lemma 7** (Equation (16)),
  establishing degree bound `m + 2 * d`, permutation symmetry, and order-`d` flatness at every
  Boolean point.
* `Cslib.Polynomial.FlatProductExtension.homogFlatProductPoly_isHomogeneous`,
  `Cslib.Polynomial.FlatProductExtension.homogFlatProductPoly_shift_eq`: homogeneity of degree
  `m + 2 * d` and the exact shifted homogenization identity (**Equation (19)**).

## References

* [M. Ball, V. Podolskii, M. Prior, *Quasipolynomial-size Private Simultaneous Messages, Improved
  PIR and LDC*][BallPodolskiiPrior2026], Section 3.4, Lemma 7 and Equations (15)–(19) (pp. 15–16).
-/

@[expose] public section

open scoped Polynomial

namespace Cslib.Polynomial.FlatProductExtension

open Finset Cslib.BitString

/-! ### Univariate flat step polynomial and `(X ^ 2 - X)`-adic expansion -/

section Univariate

variable (K : Type*) [CommRing K]

/-- The univariate step polynomial of order `d`,
`φ(X) = ∑ j = d + 1 .. 2 * d + 1, C(2 * d + 1, j) * X ^ j * (1 - X) ^ (2 * d + 1 - j)`. -/
noncomputable def stepPoly (d : ℕ) : K[X] :=
  ∑ j ∈ Finset.Icc (d + 1) (2 * d + 1),
    Polynomial.C (((2 * d + 1).choose j : ℕ) : K) * Polynomial.X ^ j *
      (1 - Polynomial.X) ^ (2 * d + 1 - j)

/-- The monic quadratic `X ^ 2 - X` used for `(X ^ 2 - X)`-adic polynomial expansion. -/
noncomputable def quadPoly : K[X] :=
  Polynomial.X ^ 2 - Polynomial.X

/-- Iterated quotient by the monic quadratic `X ^ 2 - X`. -/
noncomputable def iterDivQuad : ℕ → K[X] → K[X]
  | 0, p => p
  | e + 1, p => iterDivQuad e p /ₘ quadPoly K

/-- Constant coefficient `φ_e` of the `e`-th remainder in the `(X ^ 2 - X)`-adic expansion
of `p`. -/
noncomputable def quadAdicConst (p : K[X]) (e : ℕ) : K :=
  (iterDivQuad K e p %ₘ quadPoly K).coeff 0

/-- Linear coefficient `φ'_e` of the `e`-th remainder in the `(X ^ 2 - X)`-adic expansion
of `p`. -/
noncomputable def quadAdicLin (p : K[X]) (e : ℕ) : K :=
  (iterDivQuad K e p %ₘ quadPoly K).coeff 1

variable {K}

/-- `iterDivQuad K 0 p = p`. -/
@[simp, scoped grind =] theorem iterDivQuad_zero (p : K[X]) :
    iterDivQuad K 0 p = p := rfl

/-- `iterDivQuad K (e + 1) p = iterDivQuad K e p /ₘ quadPoly K`. -/
@[simp, scoped grind =] theorem iterDivQuad_succ (e : ℕ) (p : K[X]) :
    iterDivQuad K (e + 1) p = iterDivQuad K e p /ₘ quadPoly K := rfl

/-- `quadPoly K` is monic over any commutative ring. -/
theorem monic_quadPoly : (quadPoly K).Monic := by
  unfold quadPoly
  have hdeg : (Polynomial.X : K[X]).degree < (Polynomial.X ^ 2 : K[X]).degree ∨ Subsingleton K := by
    rcases subsingleton_or_nontrivial K with h | h
    · exact Or.inr h
    · left
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by decide)
  rcases hdeg with hdeg | hsub
  · exact (Polynomial.monic_X_pow 2).sub_of_left hdeg
  · exact Polynomial.monic_of_subsingleton _

/-- Over a nontrivial ring, `quadPoly K` has `natDegree = 2`. -/
theorem natDegree_quadPoly [Nontrivial K] : (quadPoly K).natDegree = 2 := by
  unfold quadPoly
  compute_degree!

/-- Over a nontrivial ring, `quadPoly K` has `degree = 2`. -/
theorem degree_quadPoly [Nontrivial K] : (quadPoly K).degree = 2 := by
  rw [Polynomial.degree_eq_natDegree (monic_quadPoly (K := K)).ne_zero, natDegree_quadPoly]
  rfl

/-- `stepPoly K 0 = X`. -/
@[simp, scoped grind =] theorem stepPoly_zero : stepPoly K 0 = Polynomial.X := by
  simp [stepPoly]

/-- `X ^ (d + 1)` divides `stepPoly K d`. -/
theorem X_pow_dvd_stepPoly (d : ℕ) : Polynomial.X ^ (d + 1) ∣ stepPoly K d := by
  unfold stepPoly
  refine Finset.dvd_sum fun j hj => ?_
  have hle : d + 1 ≤ j := (Finset.mem_Icc.mp hj).1
  refine ⟨Polynomial.C (((2 * d + 1).choose j : ℕ) : K) * Polynomial.X ^ (j - (d + 1)) *
    (1 - Polynomial.X) ^ (2 * d + 1 - j), ?_⟩
  calc Polynomial.C (((2 * d + 1).choose j : ℕ) : K) * Polynomial.X ^ j *
        (1 - Polynomial.X) ^ (2 * d + 1 - j)
      = Polynomial.C (((2 * d + 1).choose j : ℕ) : K) *
          (Polynomial.X ^ (d + 1) * Polynomial.X ^ (j - (d + 1))) *
          (1 - Polynomial.X) ^ (2 * d + 1 - j) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
    _ = Polynomial.X ^ (d + 1) *
          (Polynomial.C (((2 * d + 1).choose j : ℕ) : K) * Polynomial.X ^ (j - (d + 1)) *
            (1 - Polynomial.X) ^ (2 * d + 1 - j)) := by ring

/-- The complementary binomial identity:
`1 - stepPoly K d = ∑ j ∈ range (d + 1), C(2 * d + 1, j) * X ^ j * (1 - X) ^ (2 * d + 1 - j)`. -/
theorem one_sub_stepPoly (d : ℕ) :
    1 - stepPoly K d =
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (((2 * d + 1).choose j : ℕ) : K) * Polynomial.X ^ j *
          (1 - Polynomial.X) ^ (2 * d + 1 - j) := by
  have hbinom :
      (1 : K[X]) = ∑ j ∈ Finset.range (2 * d + 2),
        Polynomial.C (((2 * d + 1).choose j : ℕ) : K) * Polynomial.X ^ j *
          (1 - Polynomial.X) ^ (2 * d + 1 - j) := by
    have h := add_pow (Polynomial.X : K[X]) (1 - Polynomial.X) (2 * d + 1)
    rw [add_sub_cancel, one_pow] at h
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Polynomial.C_eq_natCast]
    ring
  have hsplit :
      Finset.range (2 * d + 2) = Finset.range (d + 1) ∪ Finset.Icc (d + 1) (2 * d + 1) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range (d + 1)) (Finset.Icc (d + 1) (2 * d + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Icc] at hj2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hbinom
  exact sub_eq_of_eq_add (hbinom.trans (by rfl))

/-- `(1 - X) ^ (d + 1)` divides `1 - stepPoly K d`. -/
theorem one_sub_X_pow_dvd_one_sub_stepPoly (d : ℕ) :
    (1 - Polynomial.X) ^ (d + 1) ∣ (1 - stepPoly K d) := by
  rw [one_sub_stepPoly]
  refine Finset.dvd_sum fun j hj => ?_
  have hlt : j < d + 1 := Finset.mem_range.mp hj
  have hle : d + 1 ≤ 2 * d + 1 - j := by omega
  refine ⟨Polynomial.C (((2 * d + 1).choose j : ℕ) : K) * Polynomial.X ^ j *
    (1 - Polynomial.X) ^ (2 * d + 1 - j - (d + 1)), ?_⟩
  calc Polynomial.C (((2 * d + 1).choose j : ℕ) : K) * Polynomial.X ^ j *
        (1 - Polynomial.X) ^ (2 * d + 1 - j)
      = Polynomial.C (((2 * d + 1).choose j : ℕ) : K) * Polynomial.X ^ j *
          ((1 - Polynomial.X) ^ (d + 1) * (1 - Polynomial.X) ^ (2 * d + 1 - j - (d + 1))) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
    _ = (1 - Polynomial.X) ^ (d + 1) *
          (Polynomial.C (((2 * d + 1).choose j : ℕ) : K) * Polynomial.X ^ j *
            (1 - Polynomial.X) ^ (2 * d + 1 - j - (d + 1))) := by ring

/-- Equation (17) in divisibility form: for every Boolean `c`,
`X ^ (d + 1)` divides `(stepPoly K d).comp (C (bitVal K c) + X) - C (bitVal K c)`. -/
theorem X_pow_dvd_stepPoly_comp_shift_sub (d : ℕ) (c : Bool) :
    Polynomial.X ^ (d + 1) ∣
      (stepPoly K d).comp (Polynomial.C (bitVal K c) + Polynomial.X) -
        Polynomial.C (bitVal K c) := by
  cases c with
  | false =>
    simpa [bitVal] using X_pow_dvd_stepPoly (K := K) d
  | true =>
    obtain ⟨q, hq⟩ := one_sub_X_pow_dvd_one_sub_stepPoly (K := K) d
    have hcomp := congrArg (fun p : K[X] => p.comp (1 + Polynomial.X)) hq
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp, sub_add_cancel_left] at hcomp
    refine ⟨-((-1 : K[X]) ^ (d + 1) * q.comp (1 + Polynomial.X)), ?_⟩
    have hneg : (-Polynomial.X : K[X]) ^ (d + 1) =
        (-1 : K[X]) ^ (d + 1) * Polynomial.X ^ (d + 1) := by
      rw [← mul_pow, neg_one_mul]
    rw [hneg] at hcomp
    have hsub : (stepPoly K d).comp (Polynomial.C (bitVal K true) + Polynomial.X) -
        Polynomial.C (bitVal K true) = -(1 - (stepPoly K d).comp (1 + Polynomial.X)) := by
      simp only [bitVal_true, map_one]
      ring
    rw [hsub, hcomp]
    ring

/-- Equation (17) in coefficient form: `(stepPoly K d).comp (C (bitVal K c) + X)` has constant
term `bitVal K c` and zero coefficients in degrees `1, …, d`. -/
theorem coeff_stepPoly_comp_shift (d : ℕ) (c : Bool) :
    ((stepPoly K d).comp (Polynomial.C (bitVal K c) + Polynomial.X)).coeff 0 = bitVal K c ∧
      ∀ k : ℕ, 0 < k → k ≤ d →
        ((stepPoly K d).comp (Polynomial.C (bitVal K c) + Polynomial.X)).coeff k = 0 := by
  obtain ⟨q, hq⟩ := X_pow_dvd_stepPoly_comp_shift_sub (K := K) d c
  have h0 : ((stepPoly K d).comp (Polynomial.C (bitVal K c) + Polynomial.X) -
      Polynomial.C (bitVal K c)).coeff 0 = 0 := by
    rw [hq, Polynomial.coeff_X_pow_mul']
    simp
  refine ⟨?_, fun k hk0 hkd => ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero] at h0
    exact sub_eq_zero.mp h0
  · have hk : ((stepPoly K d).comp (Polynomial.C (bitVal K c) + Polynomial.X) -
        Polynomial.C (bitVal K c)).coeff k = 0 := by
      rw [hq, Polynomial.coeff_X_pow_mul']
      simp [show ¬ (d + 1 ≤ k) by omega]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (fun h => (hk0.ne' h).elim),
      sub_zero] at hk
    exact hk

/-- The degree of `stepPoly K d` is at most `2 * d + 1`. -/
theorem natDegree_stepPoly_le (d : ℕ) : (stepPoly K d).natDegree ≤ 2 * d + 1 := by
  unfold stepPoly
  nat_degree
  grind

/-- Every remainder modulo `quadPoly K` has degree at most `1`, so it equals
`C (coeff 0) + C (coeff 1) * X`. -/
private theorem modByMonic_quadPoly_eq_linear (p : K[X]) :
    p %ₘ quadPoly K =
      Polynomial.C ((p %ₘ quadPoly K).coeff 0) +
        Polynomial.C ((p %ₘ quadPoly K).coeff 1) * Polynomial.X := by
  rcases subsingleton_or_nontrivial K with hsub | hnt
  · exact Subsingleton.elim _ _
  · ext n
    have hlt : (p %ₘ quadPoly K).degree < 2 := by
      simpa [degree_quadPoly] using
        Polynomial.degree_modByMonic_lt p (monic_quadPoly (K := K))
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have hle : (2 : WithBot ℕ) ≤ ((n + 2 : ℕ) : WithBot ℕ) :=
        WithBot.coe_le_coe.mpr (by omega : 2 ≤ n + 2)
      have h0 : (p %ₘ quadPoly K).coeff (n + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt hle)
      simp [h0]

/-- Exact finite-step `(X ^ 2 - X)`-adic expansion with remainder quotient `iterDivQuad K n p`. -/
theorem eq_sum_quadAdic_add_rem (p : K[X]) (n : ℕ) :
    p = (∑ e ∈ Finset.range n,
          (Polynomial.C (quadAdicConst K p e) +
            Polynomial.C (quadAdicLin K p e) * Polynomial.X) * quadPoly K ^ e) +
        iterDivQuad K n p * quadPoly K ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hdiv := Polynomial.modByMonic_add_div (iterDivQuad K n p) (quadPoly K)
    have hrem := modByMonic_quadPoly_eq_linear (iterDivQuad K n p)
    have hstep :
        iterDivQuad K n p * quadPoly K ^ n =
          (Polynomial.C (quadAdicConst K p n) +
            Polynomial.C (quadAdicLin K p n) * Polynomial.X) * quadPoly K ^ n +
          iterDivQuad K (n + 1) p * quadPoly K ^ (n + 1) := by
      unfold quadAdicConst quadAdicLin
      rw [← hrem, iterDivQuad_succ, pow_succ']
      linear_combination -hdiv * quadPoly K ^ n
    rw [← hstep]
    exact ih

/-- Degree drop under iterated division by `X ^ 2 - X`. -/
private theorem iterDivQuad_eq_zero_or_natDegree_le [Nontrivial K] (p : K[X]) (n : ℕ) :
    iterDivQuad K n p = 0 ∨ (iterDivQuad K n p).natDegree + 2 * n ≤ p.natDegree := by
  induction n with
  | zero => exact Or.inr (by simp)
  | succ n ih =>
    rcases ih with h0 | hdeg
    · left
      rw [iterDivQuad_succ, h0, Polynomial.zero_divByMonic]
    · set q := iterDivQuad K n p
      by_cases hq2 : q.natDegree < 2
      · left
        rw [iterDivQuad_succ]
        refine (Polynomial.divByMonic_eq_zero_iff (monic_quadPoly (K := K))).mpr ?_
        rw [degree_quadPoly]
        by_cases hq0 : q = 0
        · change q.degree < 2
          rw [hq0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe 2
        · change q.degree < 2
          rw [Polynomial.degree_eq_natDegree hq0]
          exact WithBot.coe_lt_coe.mpr hq2
      · right
        rw [iterDivQuad_succ, Polynomial.natDegree_divByMonic q (monic_quadPoly (K := K)),
          natDegree_quadPoly]
        omega

/-- If `p.natDegree < 2 * n`, then `iterDivQuad K n p = 0`. -/
theorem iterDivQuad_eq_zero_of_natDegree_lt {p : K[X]} {n : ℕ} (h : p.natDegree < 2 * n) :
    iterDivQuad K n p = 0 := by
  rcases subsingleton_or_nontrivial K with hsub | hnt
  · exact Subsingleton.elim _ _
  · rcases iterDivQuad_eq_zero_or_natDegree_le p n with h0 | hdeg
    · exact h0
    · omega

/-- Exact `(X ^ 2 - X)`-adic expansion of any polynomial of degree `< 2 * (d + 1)`. -/
theorem eq_sum_quadAdic_of_natDegree_lt {p : K[X]} {d : ℕ} (h : p.natDegree < 2 * (d + 1)) :
    p = ∑ e ∈ Finset.range (d + 1),
      (Polynomial.C (quadAdicConst K p e) + Polynomial.C (quadAdicLin K p e) * Polynomial.X) *
        quadPoly K ^ e := by
  have hexp := eq_sum_quadAdic_add_rem p (d + 1)
  rw [iterDivQuad_eq_zero_of_natDegree_lt h, zero_mul, add_zero] at hexp
  exact hexp

/-- Exact `(X ^ 2 - X)`-adic expansion of `stepPoly K d` (Section 3.4, p. 15). -/
theorem stepPoly_eq_sum_quadAdic (d : ℕ) :
    stepPoly K d = ∑ e : Fin (d + 1),
      (Polynomial.C (quadAdicConst K (stepPoly K d) e) +
        Polynomial.C (quadAdicLin K (stepPoly K d) e) * Polynomial.X) *
        quadPoly K ^ (e : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun e => (Polynomial.C (quadAdicConst K (stepPoly K d) e) +
      Polynomial.C (quadAdicLin K (stepPoly K d) e) * Polynomial.X) * quadPoly K ^ e) (d + 1)]
  exact eq_sum_quadAdic_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_stepPoly_le d) (by omega))

end Univariate

/-! ### Multivariate flat product extension (Lemma 7, Equations (15)–(16)) -/

section Multivariate

/-- Exponent tuples `e : Fin m → Fin (d + 1)` whose coordinate sum is at most `d`. -/
def boundedExponents (m d : ℕ) : Finset (Fin m → Fin (d + 1)) :=
  Finset.univ.filter fun e => ∑ k : Fin m, (e k : ℕ) ≤ d

/-- Exponent vectors `ν : Fin m →₀ ℕ` with `d < |ν| ≤ D`. -/
noncomputable def highDegreeExponents (m d D : ℕ) : Finset (Fin m →₀ ℕ) :=
  ((Finset.univ : Finset (Fin m → Fin (D + 1))).image
    fun f => Finsupp.equivFunOnFinite.symm fun k => (f k : ℕ)).filter
    fun ν => d < ν.sum (fun _ e => e) ∧ ν.sum (fun _ e => e) ≤ D

/-- Membership characterization of `boundedExponents`. -/
@[simp, scoped grind =] theorem mem_boundedExponents {m d : ℕ} {e : Fin m → Fin (d + 1)} :
    e ∈ boundedExponents m d ↔ ∑ k : Fin m, (e k : ℕ) ≤ d := by
  simp [boundedExponents]

/-- Membership characterization of `highDegreeExponents`. -/
@[simp, scoped grind =] theorem mem_highDegreeExponents {m d D : ℕ} {ν : Fin m →₀ ℕ} :
    ν ∈ highDegreeExponents m d D ↔
      d < ν.sum (fun _ e => e) ∧ ν.sum (fun _ e => e) ≤ D := by
  simp only [highDegreeExponents, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro ⟨_, hle⟩
  refine ⟨fun k => ⟨ν k, Nat.lt_succ_of_le ?_⟩, ?_⟩
  · by_cases hk : k ∈ ν.support
    · exact (Finset.single_le_sum (f := fun i => ν i) (fun _ _ => Nat.zero_le _) hk).trans hle
    · simp [Finsupp.notMem_support_iff.mp hk]
  · ext k
    rfl

variable (K : Type*) [CommRing K]

/-- The symmetric flat product extension `P_m(X_1, …, X_m)` of Equation (15) (Lemma 7, p. 15). -/
noncomputable def flatProductPoly (d m : ℕ) : MvPolynomial (Fin m) K :=
  ∑ e ∈ boundedExponents m d,
    ∏ k : Fin m,
      (MvPolynomial.C (quadAdicConst K (stepPoly K d) (e k)) +
        MvPolynomial.C (quadAdicLin K (stepPoly K d) (e k)) * MvPolynomial.X k) *
      (MvPolynomial.X k ^ 2 - MvPolynomial.X k) ^ (e k : ℕ)

/-- The shifted polynomial `P_m(c + Z)` in `MvPolynomial (Fin m) K` at a Boolean point `c`. -/
noncomputable def flatProductPolyShift (d m : ℕ) (c : Fin m → Bool) : MvPolynomial (Fin m) K :=
  MvPolynomial.aeval (fun k : Fin m => MvPolynomial.C (bitVal K (c k)) + MvPolynomial.X k)
    (flatProductPoly K d m)

variable {K}

/-- A multivariate polynomial has minimum monomial degree at least `r` when every coefficient at
an exponent vector of total degree `< r` vanishes. -/
private def MinDegreeGe {σ : Type*} (r : ℕ) (p : MvPolynomial σ K) : Prop :=
  ∀ ν : σ →₀ ℕ, ν.sum (fun _ e => e) < r → p.coeff ν = 0

private theorem minDegreeGe_of_zero {σ : Type*} (p : MvPolynomial σ K) :
    MinDegreeGe 0 p := fun _ h => (Nat.not_lt_zero _ h).elim

private theorem minDegreeGe_mono {σ : Type*} {r s : ℕ} {p : MvPolynomial σ K}
    (hrs : r ≤ s) (hp : MinDegreeGe s p) : MinDegreeGe r p :=
  fun ν hν => hp ν (lt_of_lt_of_le hν hrs)

private theorem coeff_sub_apply {σ : Type*} (p q : MvPolynomial σ K) (ν : σ →₀ ℕ) :
    (p - q).coeff ν = p.coeff ν - q.coeff ν := by
  simp [AddMonoidAlgebra.coeff_sub]

private theorem totalDegree_X_le {σ : Type*} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ K).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

private theorem minDegreeGe_sub {σ : Type*} {r : ℕ} {p q : MvPolynomial σ K}
    (hp : MinDegreeGe r p) (hq : MinDegreeGe r q) : MinDegreeGe r (p - q) :=
  fun ν hν => by rw [coeff_sub_apply, hp ν hν, hq ν hν, sub_zero]

private theorem minDegreeGe_sum {σ α : Type*} {s : Finset α} {r : ℕ} {f : α → MvPolynomial σ K}
    (hf : ∀ a ∈ s, MinDegreeGe r (f a)) : MinDegreeGe r (∑ a ∈ s, f a) :=
  fun ν hν => by
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun a ha => hf a ha ν hν

private theorem minDegreeGe_mul {σ : Type*} {r s : ℕ} {p q : MvPolynomial σ K}
    (hp : MinDegreeGe r p) (hq : MinDegreeGe s q) : MinDegreeGe (r + s) (p * q) := by
  classical
  intro ν hν
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) = ν.sum (fun _ e => e) := by
    rw [← Finset.mem_antidiagonal.mp hx]
    exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
  by_cases h1 : x.1.sum (fun _ e => e) < r
  · rw [hp x.1 h1, zero_mul]
  · have h2 : x.2.sum (fun _ e => e) < s := by omega
    rw [hq x.2 h2, mul_zero]

private theorem minDegreeGe_X {σ : Type*} (i : σ) :
    MinDegreeGe (K := K) 1 (MvPolynomial.X i) := by
  intro ν hν
  have hν0 : ν = 0 := by
    ext j
    by_contra hj
    have hmem : j ∈ ν.support := Finsupp.mem_support_iff.mpr hj
    have hle : ν j ≤ ν.sum (fun _ e => e) :=
      Finset.single_le_sum (f := fun a => ν a) (fun _ _ => Nat.zero_le _) hmem
    have hpos : 0 < ν j := Nat.pos_of_ne_zero hj
    omega
  subst hν0
  have hne : Finsupp.single i 1 ≠ (0 : σ →₀ ℕ) := by
    intro h
    have := DFunLike.congr_fun h i
    simp at this
  classical
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_right fun h => (hne h.symm).elim]

private theorem minDegreeGe_pow {σ : Type*} {r : ℕ} {p : MvPolynomial σ K}
    (hp : MinDegreeGe r p) (n : ℕ) : MinDegreeGe (n * r) (p ^ n) := by
  induction n with
  | zero => simpa using minDegreeGe_of_zero (1 : MvPolynomial σ K)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact minDegreeGe_mul ih hp

private theorem minDegreeGe_prod {σ α : Type*} (s : Finset α) {r : α → ℕ}
    {f : α → MvPolynomial σ K} (hf : ∀ a ∈ s, MinDegreeGe (r a) (f a)) :
    MinDegreeGe (∑ a ∈ s, r a) (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using minDegreeGe_of_zero (1 : MvPolynomial σ K)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact minDegreeGe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Helper bound: `totalDegree (C a + C b * g) ≤ 1` when `g.totalDegree ≤ 1`. -/
private theorem totalDegree_linear_le {σ : Type*} (a b : K) {g : MvPolynomial σ K}
    (hg : g.totalDegree ≤ 1) :
    (MvPolynomial.C a + MvPolynomial.C b * g).totalDegree ≤ 1 := by
  total_degree

/-- Helper bound: `totalDegree ((g ^ 2 - g) ^ e) ≤ 2 * e` when `g.totalDegree ≤ 1`. -/
private theorem totalDegree_quad_pow_le {σ : Type*} {g : MvPolynomial σ K}
    (hg : g.totalDegree ≤ 1) (e : ℕ) :
    ((g ^ 2 - g) ^ e).totalDegree ≤ 2 * e := by
  total_degree
  rw [max_eq_left (hg.trans (by decide)), mul_comm]

/-- Helper bound: each factor `(C a + C b * g) * (g ^ 2 - g) ^ e` has degree at most `1 + 2 * e`. -/
private theorem totalDegree_factor_le {σ : Type*} (a b : K) {g : MvPolynomial σ K}
    (hg : g.totalDegree ≤ 1) (e : ℕ) :
    ((MvPolynomial.C a + MvPolynomial.C b * g) * (g ^ 2 - g) ^ e).totalDegree ≤ 1 + 2 * e :=
  (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add (totalDegree_linear_le a b hg) (totalDegree_quad_pow_le hg e))

/-- **Lemma 7 (degree bound)**: `(flatProductPoly K d m).totalDegree ≤ m + 2 * d`. -/
theorem totalDegree_flatProductPoly_le (d m : ℕ) :
    (flatProductPoly K d m).totalDegree ≤ m + 2 * d := by
  unfold flatProductPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro e he
  have hsum : ∑ k : Fin m, (e k : ℕ) ≤ d := mem_boundedExponents.mp he
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ =>
    totalDegree_factor_le (quadAdicConst K (stepPoly K d) (e k))
      (quadAdicLin K (stepPoly K d) (e k)) (totalDegree_X_le k) (e k : ℕ)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← Finset.mul_sum]
  omega

/-- **Lemma 7 (symmetry)**: `flatProductPoly K d m` is invariant under every permutation of its
variables. -/
theorem rename_flatProductPoly (d m : ℕ) (σ : Equiv.Perm (Fin m)) :
    MvPolynomial.rename σ (flatProductPoly K d m) = flatProductPoly K d m := by
  unfold flatProductPoly
  rw [map_sum]
  refine Finset.sum_bij (fun e _ => fun k => e (σ.symm k)) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_boundedExponents] at he ⊢
    rwa [Equiv.sum_comp σ.symm (fun k => (e k : ℕ))]
  · intro e₁ _ e₂ _ h
    funext k
    have := congrFun h (σ k)
    simpa using this
  · intro e he
    refine ⟨fun k => e (σ k), ?_, ?_⟩
    · rw [mem_boundedExponents] at he ⊢
      rwa [Equiv.sum_comp σ (fun k => (e k : ℕ))]
    · funext k
      simp
  · intro e _
    rw [map_prod]
    refine (Equiv.prod_comp σ.symm _).symm.trans ?_
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [map_pow, map_sub, map_add, map_mul]

/-- The shifted quadratic `(c + Z_k)^2 - (c + Z_k)` for a Boolean `c` has minimum degree `1`. -/
private theorem minDegreeGe_one_shift_quad {m : ℕ} (c : Bool) (k : Fin m) :
    MinDegreeGe (K := K) 1
      ((MvPolynomial.C (bitVal K c) + MvPolynomial.X k) ^ 2 -
        (MvPolynomial.C (bitVal K c) + MvPolynomial.X k)) := by
  have hbit : bitVal K c ^ 2 = bitVal K c := bitVal_pow c (by decide)
  have heq :
      (MvPolynomial.C (bitVal K c) + MvPolynomial.X k : MvPolynomial (Fin m) K) ^ 2 -
        (MvPolynomial.C (bitVal K c) + MvPolynomial.X k) =
      MvPolynomial.X k * (MvPolynomial.C (2 * bitVal K c - 1) + MvPolynomial.X k) := by
    have hC : (MvPolynomial.C (bitVal K c) : MvPolynomial (Fin m) K) ^ 2 =
        MvPolynomial.C (bitVal K c) := by
      rw [← map_pow, hbit]
    have h2 : (MvPolynomial.C (2 * bitVal K c - 1) : MvPolynomial (Fin m) K) =
        2 * MvPolynomial.C (bitVal K c) - 1 := by
      simp [map_sub, map_mul, map_ofNat]
    rw [h2]
    linear_combination hC
  rw [heq]
  simpa using minDegreeGe_mul (minDegreeGe_X (K := K) k) (minDegreeGe_of_zero _)

/-- The shifted step polynomial `φ(c_k + Z_k)` minus `c_k` has minimum degree `d + 1`. -/
private theorem minDegreeGe_stepPoly_shift_sub {d m : ℕ} (c : Bool) (k : Fin m) :
    MinDegreeGe (K := K) (d + 1)
      (Polynomial.aeval (MvPolynomial.C (bitVal K c) + MvPolynomial.X k) (stepPoly K d) -
        MvPolynomial.C (bitVal K c)) := by
  obtain ⟨q, hq⟩ := X_pow_dvd_stepPoly_comp_shift_sub (K := K) d c
  have hcomp :
      Polynomial.aeval (MvPolynomial.C (bitVal K c) + MvPolynomial.X k) (stepPoly K d) -
        MvPolynomial.C (bitVal K c) =
      MvPolynomial.X k ^ (d + 1) * Polynomial.aeval (MvPolynomial.X k) q := by
    have ha := congrArg (Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin m) K)) hq
    simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq] at ha
    rw [Polynomial.aeval_comp] at ha
    simpa [map_add, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq] using ha
  rw [hcomp]
  simpa using minDegreeGe_mul (minDegreeGe_pow (minDegreeGe_X (K := K) k) (d + 1))
    (minDegreeGe_of_zero _)

/-- The full shifted product `∏ k, φ(c_k + Z_k)` minus `∏ k, c_k` has minimum degree `d + 1`. -/
private theorem minDegreeGe_prod_stepPoly_shift_sub (d m : ℕ) (c : Fin m → Bool) :
    MinDegreeGe (K := K) (d + 1)
      ((∏ k : Fin m,
          Polynomial.aeval (MvPolynomial.C (bitVal K (c k)) + MvPolynomial.X k) (stepPoly K d)) -
        MvPolynomial.C (∏ k : Fin m, bitVal K (c k))) := by
  let a : Fin m → MvPolynomial (Fin m) K := fun k => MvPolynomial.C (bitVal K (c k))
  let δ : Fin m → MvPolynomial (Fin m) K := fun k =>
    Polynomial.aeval (a k + MvPolynomial.X k) (stepPoly K d) - a k
  have hprod : (∏ k : Fin m, Polynomial.aeval (a k + MvPolynomial.X k) (stepPoly K d)) =
      ∏ k : Fin m, (a k + δ k) := Finset.prod_congr rfl fun k _ => by dsimp only [δ]; ring
  have hsub : (∏ k : Fin m, (a k + δ k)) - MvPolynomial.C (∏ k : Fin m, bitVal K (c k)) =
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset.erase Finset.univ,
        (∏ k ∈ t, a k) * ∏ k ∈ Finset.univ \ t, δ k := by
    rw [Finset.prod_add, ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr Subset.rfl)]
    simp only [Finset.sdiff_self, Finset.prod_empty, mul_one, a, map_prod]
    ring
  change MinDegreeGe (d + 1) ((∏ k : Fin m, Polynomial.aeval (a k + MvPolynomial.X k)
    (stepPoly K d)) - MvPolynomial.C (∏ k : Fin m, bitVal K (c k)))
  rw [hprod, hsub]
  refine minDegreeGe_sum fun t ht => ?_
  have hnonempty : (Finset.univ \ t).Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
    (Finset.mem_erase.mp ht).1 (Finset.eq_univ_of_forall fun k => hsub (Finset.mem_univ k))
  have hprod_deg : MinDegreeGe (∑ _k ∈ Finset.univ \ t, (d + 1)) (∏ k ∈ Finset.univ \ t, δ k) :=
    minDegreeGe_prod _ fun k _ => minDegreeGe_stepPoly_shift_sub (c k) k
  have hge : d + 1 ≤ ∑ _k ∈ Finset.univ \ t, (d + 1) := by
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr hnonempty)
  simpa using minDegreeGe_mul (minDegreeGe_of_zero _) (minDegreeGe_mono hge hprod_deg)

/-- Shifted flat product minus the Boolean product has minimum degree `d + 1`. -/
theorem flatProductPolyShift_sub_const_coeff_eq_zero (d m : ℕ) (c : Fin m → Bool)
    {ν : Fin m →₀ ℕ} (hν : ν.sum (fun _ e => e) ≤ d) :
    (flatProductPolyShift K d m c - MvPolynomial.C (∏ k : Fin m, bitVal K (c k))).coeff ν = 0 := by
  let z : Fin m → MvPolynomial (Fin m) K :=
    fun k => MvPolynomial.C (bitVal K (c k)) + MvPolynomial.X k
  let term : Fin m → Fin (d + 1) → MvPolynomial (Fin m) K := fun k e =>
    (MvPolynomial.C (quadAdicConst K (stepPoly K d) e) +
      MvPolynomial.C (quadAdicLin K (stepPoly K d) e) * z k) * (z k ^ 2 - z k) ^ (e : ℕ)
  have hfull : (∏ k : Fin m, Polynomial.aeval (z k) (stepPoly K d)) =
      ∑ e : Fin m → Fin (d + 1), ∏ k : Fin m, term k (e k) := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [stepPoly_eq_sum_quadAdic (K := K) d, map_sum]
    refine Finset.sum_congr rfl fun e _ => by
      simp [term, quadPoly, map_add, map_mul, map_sub, map_pow, MvPolynomial.algebraMap_eq]
  have hshift : flatProductPolyShift K d m c =
      ∑ e ∈ boundedExponents m d, ∏ k : Fin m, term k (e k) := by
    unfold flatProductPolyShift flatProductPoly
    simp [term, z, map_sum, map_prod, map_add, map_mul, map_sub, map_pow]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m → Fin (d + 1)))
    (fun e => ∑ k : Fin m, (e k : ℕ) ≤ d) (fun e => ∏ k : Fin m, term k (e k))
  have htail : flatProductPolyShift K d m c - MvPolynomial.C (∏ k : Fin m, bitVal K (c k)) =
      ((∏ k : Fin m, Polynomial.aeval (z k) (stepPoly K d)) -
        MvPolynomial.C (∏ k : Fin m, bitVal K (c k))) -
      ∑ e ∈ Finset.univ.filter (fun e : Fin m → Fin (d + 1) => ¬ ∑ k : Fin m, (e k : ℕ) ≤ d),
        ∏ k : Fin m, term k (e k) := by
    rw [hfull, hshift]
    change (∑ e ∈ boundedExponents m d, ∏ k : Fin m, term k (e k)) + _ = _ at hpart
    linear_combination hpart
  have hdel : MinDegreeGe (K := K) (d + 1)
      (∑ e ∈ Finset.univ.filter (fun e : Fin m → Fin (d + 1) => ¬ ∑ k : Fin m, (e k : ℕ) ≤ d),
        ∏ k : Fin m, term k (e k)) := by
    refine minDegreeGe_sum fun e he => ?_
    have hgt : d + 1 ≤ ∑ k : Fin m, (e k : ℕ) := by
      have := (Finset.mem_filter.mp he).2
      omega
    refine minDegreeGe_mono hgt (minDegreeGe_prod Finset.univ fun k _ => ?_)
    have hpow := minDegreeGe_pow (minDegreeGe_one_shift_quad (K := K) (c k) k) (e k : ℕ)
    simpa [term, z, Nat.mul_one] using minDegreeGe_mul (minDegreeGe_of_zero _) hpow
  rw [htail]
  exact minDegreeGe_sub (minDegreeGe_prod_stepPoly_shift_sub d m c) hdel ν (Nat.lt_succ_of_le hν)

/-- Total degree bound for the shifted polynomial `P_m(c + Z)`. -/
theorem totalDegree_flatProductPolyShift_le (d m : ℕ) (c : Fin m → Bool) :
    (flatProductPolyShift K d m c).totalDegree ≤ m + 2 * d := by
  unfold flatProductPolyShift flatProductPoly
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro e he
  have hsum : ∑ k : Fin m, (e k : ℕ) ≤ d := mem_boundedExponents.mp he
  rw [map_prod]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ k : Fin m,
        (MvPolynomial.aeval (fun i => MvPolynomial.C (bitVal K (c i)) + MvPolynomial.X i)
          ((MvPolynomial.C (quadAdicConst K (stepPoly K d) (e k)) +
            MvPolynomial.C (quadAdicLin K (stepPoly K d) (e k)) * MvPolynomial.X k) *
            (MvPolynomial.X k ^ 2 - MvPolynomial.X k) ^ (e k : ℕ))).totalDegree
      ≤ ∑ k : Fin m, (1 + 2 * (e k : ℕ)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hg : (MvPolynomial.C (bitVal K (c k)) + MvPolynomial.X k :
            MvPolynomial (Fin m) K).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (totalDegree_X_le k))
        simpa [map_mul, map_add, map_sub, map_pow, MvPolynomial.algebraMap_eq] using
          totalDegree_factor_le (quadAdicConst K (stepPoly K d) (e k))
            (quadAdicLin K (stepPoly K d) (e k)) hg (e k : ℕ)
    _ = m + 2 * ∑ k : Fin m, (e k : ℕ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, ← Finset.mul_sum]
    _ ≤ m + 2 * d := by omega

/-- **Lemma 7 (flatness at every Boolean point, Equation (16))**: for every `c : Fin m → Bool`,
`Q := flatProductPolyShift K d m c` has constant term `∏ k, bitVal K (c k)`, vanishes on all
monomials of degree `1, …, d`, and has total degree at most `m + 2 * d`. -/
theorem flatProductPoly_shift_coeff (d m : ℕ) (c : Fin m → Bool) :
    (flatProductPolyShift K d m c).coeff 0 = ∏ k : Fin m, bitVal K (c k) ∧
      (∀ ν : Fin m →₀ ℕ, 0 < ν.sum (fun _ e => e) → ν.sum (fun _ e => e) ≤ d →
        (flatProductPolyShift K d m c).coeff ν = 0) ∧
      (flatProductPolyShift K d m c).totalDegree ≤ m + 2 * d := by
  refine ⟨?_, fun ν hpos hle => ?_, totalDegree_flatProductPolyShift_le d m c⟩
  · have h0 := flatProductPolyShift_sub_const_coeff_eq_zero (K := K) d m c (ν := 0) (by simp)
    rw [coeff_sub_apply, MvPolynomial.coeff_zero_C] at h0
    exact sub_eq_zero.mp h0
  · have h := flatProductPolyShift_sub_const_coeff_eq_zero (K := K) d m c hle
    have hne : ν ≠ 0 := by
      intro h0
      subst h0
      simp at hpos
    rw [coeff_sub_apply, MvPolynomial.coeff_C, ite_eq_right fun h0 => (hne h0).elim,
      sub_zero] at h
    exact h

end Multivariate

/-! ### Homogenization (Equations (18)–(19)) -/

section Homogenization

variable (K : Type*) [CommRing K]

/-- The degree-`(m + 2 * d)` homogenized flat product extension `P_m^h(z; y_1, …, y_m)` of
Equation (18) (p. 16), with `none` representing `z` and `some k` representing `y_k`. -/
noncomputable def homogFlatProductPoly (d m : ℕ) : MvPolynomial (Option (Fin m)) K :=
  ∑ e ∈ boundedExponents m d,
    MvPolynomial.X none ^ (2 * (d - ∑ k : Fin m, (e k : ℕ))) *
      ∏ k : Fin m,
        (MvPolynomial.C (quadAdicConst K (stepPoly K d) (e k)) * MvPolynomial.X none +
          MvPolynomial.C (quadAdicLin K (stepPoly K d) (e k)) * MvPolynomial.X (some k)) *
        (MvPolynomial.X (some k) ^ 2 - MvPolynomial.X none * MvPolynomial.X (some k)) ^ (e k : ℕ)

variable {K}

/-- **Equation (18) homogeneity**: `homogFlatProductPoly K d m` is homogeneous of degree
`m + 2 * d`. -/
theorem homogFlatProductPoly_isHomogeneous (d m : ℕ) :
    (homogFlatProductPoly K d m).IsHomogeneous (m + 2 * d) := by
  unfold homogFlatProductPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  have hsum : ∑ k : Fin m, (e k : ℕ) ≤ d := mem_boundedExponents.mp he
  have hdeg : 2 * (d - ∑ k : Fin m, (e k : ℕ)) + ∑ k : Fin m, (1 + 2 * (e k : ℕ)) = m + 2 * d := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, ← Finset.mul_sum]
    omega
  rw [← hdeg]
  refine MvPolynomial.IsHomogeneous.mul ?_ ?_
  · simpa using (MvPolynomial.isHomogeneous_X K (none : Option (Fin m))).pow
      (2 * (d - ∑ k : Fin m, (e k : ℕ)))
  · refine MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun k => 1 + 2 * (e k : ℕ)) fun k _ => ?_
    refine MvPolynomial.IsHomogeneous.mul ?_ ?_
    · refine MvPolynomial.IsHomogeneous.add ?_ ?_
      · simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K none)
      · simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K (some k))
    · have hq : (MvPolynomial.X (some k) ^ 2 -
          MvPolynomial.X none * MvPolynomial.X (some k) :
          MvPolynomial (Option (Fin m)) K).IsHomogeneous 2 := by
        refine MvPolynomial.IsHomogeneous.sub ?_ ?_
        · simpa using (MvPolynomial.isHomogeneous_X K (some k)).pow 2
        · simpa using (MvPolynomial.isHomogeneous_X K none).mul
            (MvPolynomial.isHomogeneous_X K (some k))
      simpa [Nat.mul_comm] using hq.pow (e k : ℕ)

/-- Two degree-`D` homogeneous polynomials in `MvPolynomial (Option (Fin m)) K` that agree after
setting `X none ↦ 1` are equal. -/
private theorem eq_of_isHomogeneous_of_aeval_one {m D : ℕ} {P Q : MvPolynomial (Option (Fin m)) K}
    (hP : P.IsHomogeneous D) (hQ : Q.IsHomogeneous D)
    (heq : MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin m) K) MvPolynomial.X) P =
      MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin m) K) MvPolynomial.X) Q) :
    P = Q := by
  let proj : (Option (Fin m) →₀ ℕ) → (Fin m →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm fun k => e (some k)
  have hwt : ∀ {R : MvPolynomial (Option (Fin m)) K} {e},
      R.IsHomogeneous D → R.coeff e ≠ 0 → e.sum (fun _ r => r) = D := fun hR hne => by
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hR hne
  have hcoeff : ∀ (R : MvPolynomial (Option (Fin m)) K), R.IsHomogeneous D →
      ∀ d : Option (Fin m) →₀ ℕ, d.sum (fun _ r => r) = D →
        (MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin m) K) MvPolynomial.X) R).coeff
          (proj d) = R.coeff d := by
    intro R hR d hd
    conv_lhs => rw [R.as_sum, map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ e ∈ R.support,
        (MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin m) K) MvPolynomial.X)
          (MvPolynomial.monomial e (R.coeff e))).coeff (proj d) =
          if d = e then R.coeff e else 0 := fun e he => by
      have hmon : MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin m) K) MvPolynomial.X)
          (MvPolynomial.monomial e (R.coeff e)) = MvPolynomial.monomial (proj e) (R.coeff e) := by
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option,
          Option.elim'_none, one_pow, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rfl
      rw [hmon, MvPolynomial.coeff_monomial]
      refine if_congr ⟨fun hp => Finsupp.ext fun x => ?_, fun h => h ▸ rfl⟩ rfl rfl
      have heD := hwt hR (MvPolynomial.mem_support_iff.mp he)
      have hsome : ∀ k : Fin m, d (some k) = e (some k) := fun k => by
        simpa [proj] using congrArg (fun f : Fin m →₀ ℕ => f k) hp
      cases x with
      | some k => exact hsome k
      | none =>
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at heD hd
        have : ∑ k : Fin m, d (some k) = ∑ k : Fin m, e (some k) :=
          Finset.sum_congr rfl fun k _ => hsome k
        omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    exact ite_eq_left_iff.mpr fun h => (MvPolynomial.notMem_support_iff.mp h).symm
  ext d
  by_cases hd : d.sum (fun _ r => r) = D
  · rw [← hcoeff P hP d hd, ← hcoeff Q hQ d hd, heq]
  · rw [of_not_not (mt (hwt hP) hd), of_not_not (mt (hwt hQ) hd)]

/-- **Equation (19)**: substituting `z ↦ X none` and
`y_k ↦ X none * C (bitVal K (c k)) + X (some k)` into `homogFlatProductPoly K d m` yields
`z ^ (m + 2 * d) * ∏ k, c k` plus noise terms of `b`-degree strictly greater than `d` and at most
`m + 2 * d`, with coefficients given explicitly by `(flatProductPolyShift K d m c).coeff ν`. -/
theorem homogFlatProductPoly_shift_eq (d m : ℕ) (c : Fin m → Bool) :
    MvPolynomial.aeval
      (Option.elim' (MvPolynomial.X none)
        (fun k : Fin m => MvPolynomial.X none * MvPolynomial.C (bitVal K (c k)) +
          MvPolynomial.X (some k)))
      (homogFlatProductPoly K d m) =
    MvPolynomial.X none ^ (m + 2 * d) * MvPolynomial.C (∏ k : Fin m, bitVal K (c k)) +
      ∑ ν ∈ highDegreeExponents m d (m + 2 * d),
        MvPolynomial.C ((flatProductPolyShift K d m c).coeff ν) *
          (∏ k : Fin m, MvPolynomial.X (some k) ^ ν k) *
          MvPolynomial.X none ^ (m + 2 * d - ν.sum (fun _ e => e)) := by
  let f : Option (Fin m) → MvPolynomial (Option (Fin m)) K :=
    Option.elim' (MvPolynomial.X none)
      (fun k => MvPolynomial.X none * MvPolynomial.C (bitVal K (c k)) + MvPolynomial.X (some k))
  let dehom : MvPolynomial (Option (Fin m)) K →ₐ[K] MvPolynomial (Fin m) K :=
    MvPolynomial.aeval (Option.elim' 1 MvPolynomial.X)
  set Q := flatProductPolyShift K d m c
  refine eq_of_isHomogeneous_of_aeval_one (D := m + 2 * d) ?_ ?_ (Eq.trans (b := Q) ?_ (Eq.symm ?_))
  · simpa only [one_mul] using (homogFlatProductPoly_isHomogeneous (K := K) d m).aeval f fun
      | none => MvPolynomial.isHomogeneous_X K none
      | some k => ((MvPolynomial.isHomogeneous_X K none).mul (MvPolynomial.isHomogeneous_C _ _)).add
          (MvPolynomial.isHomogeneous_X K (some k))
  · refine .add ?_ (.sum _ _ _ fun ν hν => ?_)
    · simpa only [add_zero, one_mul] using
        ((MvPolynomial.isHomogeneous_X K none).pow (m + 2 * d)).mul
          (MvPolynomial.isHomogeneous_C _ (∏ k : Fin m, bitVal K (c k)))
    · have hprod : (∏ k : Fin m, (MvPolynomial.X (some k) :
          MvPolynomial (Option (Fin m)) K) ^ ν k).IsHomogeneous (ν.sum (fun _ e => e)) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact .prod _ _ _ fun k _ => by simpa using (MvPolynomial.isHomogeneous_X K (some k)).pow _
      simpa only [zero_add, one_mul, Nat.add_sub_of_le (mem_highDegreeExponents.mp hν).2] using
        ((MvPolynomial.isHomogeneous_C _ (Q.coeff ν)).mul hprod).mul
          ((MvPolynomial.isHomogeneous_X K none).pow (m + 2 * d - ν.sum (fun _ e => e)))
  · change (dehom.comp (MvPolynomial.aeval f)) (homogFlatProductPoly K d m) = Q
    rw [show dehom.comp (MvPolynomial.aeval f) = MvPolynomial.aeval (fun x => dehom (f x)) from
      MvPolynomial.algHom_ext fun _ => by simp]
    simp [Q, flatProductPolyShift, flatProductPoly, homogFlatProductPoly, dehom, f,
      MvPolynomial.algebraMap_eq]
  · obtain ⟨h0, hflat, hdeg⟩ := flatProductPoly_shift_coeff (K := K) d m c
    have hsub : Q.support ⊆ insert 0 (highDegreeExponents m d (m + 2 * d)) := fun ν hν => by
      rw [Finset.mem_insert, mem_highDegreeExponents]
      by_cases hν0 : ν = 0
      · exact Or.inl hν0
      · refine Or.inr ⟨lt_of_not_ge fun hle => MvPolynomial.mem_support_iff.mp hν (hflat ν ?_ hle),
          (MvPolynomial.le_totalDegree hν).trans hdeg⟩
        refine Nat.pos_of_ne_zero fun h => hν0 (Finsupp.ext fun k => ?_)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.sum_eq_zero_iff] at h
        exact h k (Finset.mem_univ k)
    have hnotmem : (0 : Fin m →₀ ℕ) ∉ highDegreeExponents m d (m + 2 * d) := by
      grind [Finsupp.sum_zero_index]
    have hsum : Q = ∑ ν ∈ insert 0 (highDegreeExponents m d (m + 2 * d)),
        MvPolynomial.monomial ν (Q.coeff ν) := by
      conv_lhs => rw [Q.as_sum]
      exact Finset.sum_subset hsub fun ν _ hν => by
        rw [MvPolynomial.notMem_support_iff.mp hν, map_zero]
    conv_rhs => rw [hsum, Finset.sum_insert hnotmem, h0]
    simp only [map_add, map_mul, map_pow, map_sum, map_prod, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Option.elim'_none, Option.elim'_some,
      one_pow, one_mul, mul_one, MvPolynomial.monomial_zero']
    congr 1
    exact Finset.sum_congr rfl fun ν _ => by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

end Homogenization

section Witnesses

-- Concrete non-vacuous witnesses over `ℤ` and `ZMod 17` exercising `stepPoly`, `flatProductPoly`,
-- `homogFlatProductPoly`, Lemma 7 (Eqs. (15)–(16)), Eqs. (18)–(19), and all `scoped grind` tags.
private example :
    stepPoly ℤ 1 = 3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 ∧
      (Polynomial.X ^ 2 : ℤ[X]) ∣ stepPoly ℤ 1 ∧
      ((1 - Polynomial.X : ℤ[X]) ^ 2) ∣ (1 - stepPoly ℤ 1) := by
  refine ⟨?_, X_pow_dvd_stepPoly 1, one_sub_X_pow_dvd_one_sub_stepPoly 1⟩
  simp [stepPoly, Finset.sum_Icc_succ_top]
  ring

private example :
    (flatProductPoly ℤ 1 2).totalDegree ≤ 4 ∧
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (flatProductPoly ℤ 1 2) =
        flatProductPoly ℤ 1 2 ∧
      (flatProductPolyShift ℤ 1 2 ![true, true]).coeff 0 = 1 ∧
      (flatProductPolyShift ℤ 1 2 ![true, false]).coeff 0 = 0 ∧
      (flatProductPolyShift ℤ 1 2 ![true, true]).coeff (Finsupp.single 0 1) = 0 ∧
      (homogFlatProductPoly ℤ 1 2).IsHomogeneous 4 := by
  obtain ⟨h0_tt, hflat_tt, _⟩ := flatProductPoly_shift_coeff (K := ℤ) 1 2 ![true, true]
  obtain ⟨h0_tf, _, _⟩ := flatProductPoly_shift_coeff (K := ℤ) 1 2 ![true, false]
  refine ⟨totalDegree_flatProductPoly_le 1 2, rename_flatProductPoly 1 2 _, ?_, ?_, ?_,
    homogFlatProductPoly_isHomogeneous 1 2⟩
  · simpa [Fin.prod_univ_two, bitVal] using h0_tt
  · simpa [Fin.prod_univ_two, bitVal] using h0_tf
  · exact hflat_tt (Finsupp.single 0 1) (by simp) (by simp)

private example :
    let c : Fin 2 → Bool := ![true, true]
    (flatProductPoly (ZMod 17) 2 2).totalDegree ≤ 6 ∧
      (flatProductPolyShift (ZMod 17) 2 2 c).coeff 0 = 1 ∧
      (flatProductPolyShift (ZMod 17) 2 2 c).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 ∧
      (homogFlatProductPoly (ZMod 17) 2 2).IsHomogeneous 6 ∧
      MvPolynomial.aeval
        (Option.elim' (MvPolynomial.X none)
          (fun k : Fin 2 =>
            MvPolynomial.X none * MvPolynomial.C (bitVal (ZMod 17) (c k)) +
              MvPolynomial.X (some k)))
        (homogFlatProductPoly (ZMod 17) 2 2) =
      MvPolynomial.X none ^ 6 * MvPolynomial.C 1 +
        ∑ ν ∈ highDegreeExponents 2 2 6,
          MvPolynomial.C ((flatProductPolyShift (ZMod 17) 2 2 c).coeff ν) *
            (∏ k : Fin 2, MvPolynomial.X (some k) ^ ν k) *
            MvPolynomial.X none ^ (6 - ν.sum (fun _ e => e)) := by
  dsimp only
  obtain ⟨h0, hflat, _⟩ := flatProductPoly_shift_coeff (K := ZMod 17) 2 2 ![true, true]
  have h19 := homogFlatProductPoly_shift_eq (K := ZMod 17) 2 2 ![true, true]
  have hprod : (∏ k : Fin 2, bitVal (ZMod 17) (![true, true] k)) = 1 := by
    simp [Fin.prod_univ_two, bitVal]
  refine ⟨totalDegree_flatProductPoly_le 2 2, by simpa [hprod] using h0, ?_,
    homogFlatProductPoly_isHomogeneous 2 2, by simpa [hprod] using h19⟩
  exact hflat (Finsupp.single 0 1 + Finsupp.single 1 1)
    (by simp [Finsupp.sum_add_index']) (by simp [Finsupp.sum_add_index'])

private example (p : ℤ[X]) (e : Fin 2 → Fin 2) (ν : Fin 2 →₀ ℕ) :
    iterDivQuad ℤ 0 p = p ∧
      iterDivQuad ℤ 1 p = p /ₘ quadPoly ℤ ∧
      stepPoly ℤ 0 = Polynomial.X ∧
      (e ∈ boundedExponents 2 1 ↔ ∑ k : Fin 2, (e k : ℕ) ≤ 1) ∧
      (ν ∈ highDegreeExponents 2 1 4 ↔
        1 < ν.sum (fun _ r => r) ∧ ν.sum (fun _ r => r) ≤ 4) := by
  grind

end Witnesses

end Cslib.Polynomial.FlatProductExtension
