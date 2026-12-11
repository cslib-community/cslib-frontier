/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.SelfDual
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.Gleason
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mallows–Sloane Extremal Minimum-Weight Bounds for Self-Dual Codes

This module proves the Mallows–Sloane upper bounds on the minimum nonzero Hamming weight of
binary Type II, binary Type I, and ternary Type III self-dual linear codes via truncated polynomial
Bürmann–Lagrange inversion over `ℚ[X]` (with no `Real` or `Complex` imports):

* Binary Type II (`8 ≤ n`): `d ≤ 4 ⌊n / 24⌋ + 4` (`mallows_sloane_typeII_minWeight_le`).
* Binary Type I (`2 ≤ n`): `d ≤ 2 ⌊n / 8⌋ + 2` (`mallows_sloane_typeI_minWeight_le`).
* Ternary Type III (`4 ≤ n`): `d ≤ 3 ⌊n / 12⌋ + 3` (`mallows_sloane_typeIII_minWeight_le`).

## Main results

* `Cslib.Code.MacWilliamsGleason.mallows_sloane_typeII_minWeight_le`: Mallows–Sloane upper bound
  `4 * (n / 24) + 4` on the minimum nonzero weight of a Type II code (`8 ≤ n`).
* `Cslib.Code.MacWilliamsGleason.mallows_sloane_typeI_minWeight_le`: Mallows–Sloane upper bound
  `2 * (n / 8) + 2` on the minimum nonzero weight of a binary self-dual code (`2 ≤ n`).
* `Cslib.Code.MacWilliamsGleason.mallows_sloane_typeIII_minWeight_le`: Mallows–Sloane upper bound
  `3 * (n / 12) + 3` on the minimum nonzero weight of a ternary self-dual code (`4 ≤ n`).

## Implementation notes

Rather than working with formal power series or complex contour integrals, we work purely in `ℚ[X]`
modulo `X^k` (`CongMod k A B := X^k ∣ A - B`) with truncated Neumann inverses `pInv N p`.
Given the Gleason polynomial representation of `W_C(X, Y)`, extracting the degree-`n` slice under
`homEv : ℤ[X, Y] → ℚ[S][T]` yields a univariate identity
`W_t(X) = ∑_{b ≤ μ} c_b ψ_t^{m - r b} φ_t^b`.
If the first `μ = m / r` non-constant coefficients of `W_t` vanish, `extremal_coeff_pos` applies
truncated Bürmann–Lagrange differentiation to prove `W_t.coeff (μ + 1) > 0`, exhibiting a nonzero
codeword of weight `s * (μ + 1)`.

## References

* C. L. Mallows and N. J. A. Sloane, *An upper bound for self-dual codes*, Inform. and Control 22
  (1973).
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977].
-/

assert_not_exists Real

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset

universe u

/-! ### Truncated polynomial Bürmann–Lagrange extremal coefficient lemma -/

section CongModAPI

variable {k : ℕ} {A B D A₁ B₁ A₂ B₂ : Polynomial ℚ}

private def CongMod (k : ℕ) (A B : Polynomial ℚ) : Prop :=
  (Polynomial.X ^ k : Polynomial ℚ) ∣ A - B

private theorem congMod_iff_coeff (k : ℕ) (A B : Polynomial ℚ) :
    CongMod k A B ↔ ∀ j < k, A.coeff j = B.coeff j := by
  rw [CongMod, Polynomial.X_pow_dvd_iff]
  refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · have hsub : (A - B).coeff j = 0 := h j hj
    rw [Polynomial.coeff_sub] at hsub
    exact sub_eq_zero.mp hsub
  · rw [Polynomial.coeff_sub, sub_eq_zero]
    exact h j hj

private theorem congMod_refl (k : ℕ) (A : Polynomial ℚ) : CongMod k A A := by
  rw [CongMod, sub_self]
  exact dvd_zero _

private theorem congMod_symm (h : CongMod k A B) : CongMod k B A := by
  rw [CongMod, ← neg_sub]
  exact h.neg_right

private theorem congMod_trans (h1 : CongMod k A B) (h2 : CongMod k B D) : CongMod k A D := by
  have hsub : A - D = (A - B) + (B - D) := by ring
  rw [CongMod, hsub]
  exact dvd_add h1 h2

private theorem congMod_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : CongMod k₂ A B) : CongMod k₁ A B :=
  dvd_trans (pow_dvd_pow Polynomial.X hk) h

private theorem congMod_add (h1 : CongMod k A₁ B₁) (h2 : CongMod k A₂ B₂) :
    CongMod k (A₁ + A₂) (B₁ + B₂) := by
  have hsub : (A₁ + A₂) - (B₁ + B₂) = (A₁ - B₁) + (A₂ - B₂) := by ring
  rw [CongMod, hsub]
  exact dvd_add h1 h2

private theorem congMod_sub (h1 : CongMod k A₁ B₁) (h2 : CongMod k A₂ B₂) :
    CongMod k (A₁ - A₂) (B₁ - B₂) := by
  have hsub : (A₁ - A₂) - (B₁ - B₂) = (A₁ - B₁) - (A₂ - B₂) := by ring
  rw [CongMod, hsub]
  exact dvd_sub h1 h2

private theorem congMod_mul (h1 : CongMod k A₁ B₁) (h2 : CongMod k A₂ B₂) :
    CongMod k (A₁ * A₂) (B₁ * B₂) := by
  have hsub : A₁ * A₂ - B₁ * B₂ = (A₁ - B₁) * A₂ + B₁ * (A₂ - B₂) := by ring
  rw [CongMod, hsub]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

private theorem congMod_pow (h : CongMod k A B) (e : ℕ) : CongMod k (A ^ e) (B ^ e) := by
  induction e with
  | zero => simpa using congMod_refl k 1
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact congMod_mul ih h

private theorem congMod_sum {ι : Type*} (s : Finset ι) {f g : ι → Polynomial ℚ}
    (h : ∀ i ∈ s, CongMod k (f i) (g i)) :
    CongMod k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [CongMod, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum h

private theorem congMod_X_mul (h : CongMod k A B) :
    CongMod (k + 1) (Polynomial.X * A) (Polynomial.X * B) := by
  rcases h with ⟨H, hH⟩
  refine ⟨H, ?_⟩
  calc Polynomial.X * A - Polynomial.X * B
      = Polynomial.X * (A - B) := by ring
    _ = Polynomial.X * (Polynomial.X ^ k * H) := by rw [hH]
    _ = Polynomial.X ^ (k + 1) * H := by ring

private theorem congMod_derivative (h : CongMod (k + 1) A B) :
    CongMod k (Polynomial.derivative A) (Polynomial.derivative B) := by
  rw [congMod_iff_coeff] at h ⊢
  intro j hj
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, h (j + 1) (by omega)]

end CongModAPI

private noncomputable def pInv (N : ℕ) (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ j ∈ range N, (-Polynomial.X * p.divX) ^ j

private theorem congMod_mul_pInv (N : ℕ) {p : Polynomial ℚ} (hp : p.coeff 0 = 1) :
    CongMod N (p * pInv N p) 1 := by
  have hp_eq : p = -((-Polynomial.X * p.divX) - 1) := by
    have h := Polynomial.X_mul_divX_add p
    rw [hp, Polynomial.C_1] at h
    calc p = Polynomial.X * p.divX + 1 := h.symm
      _ = -((-Polynomial.X * p.divX) - 1) := by ring
  refine ⟨-((-p.divX) ^ N), ?_⟩
  calc p * pInv N p - 1
      = -(((-Polynomial.X * p.divX) - 1) *
          (∑ j ∈ range N, (-Polynomial.X * p.divX) ^ j)) - 1 := by
        rw [← neg_mul, ← hp_eq, pInv]
    _ = -((-Polynomial.X * p.divX) ^ N - 1) - 1 := by rw [mul_geom_sum]
    _ = Polynomial.X ^ N * (-((-p.divX) ^ N)) := by ring

private theorem pInv_coeff_zero {N : ℕ} (hN : 1 ≤ N) {p : Polynomial ℚ} (hp : p.coeff 0 = 1) :
    (pInv N p).coeff 0 = 1 := by
  have h0 := (congMod_iff_coeff N _ _).mp (congMod_mul_pInv N hp) 0 (by omega)
  rw [Polynomial.mul_coeff_zero, hp, one_mul] at h0
  simpa using h0

private theorem lagrange_vanish_step {μ d : ℕ} (hd : 1 ≤ d) {g h : Polynomial ℚ}
    (hgh : CongMod (μ + 1) (g * h) 1) :
    CongMod (μ + 1)
      ((g + Polynomial.X * Polynomial.derivative g) * h ^ (d + 1))
      (h ^ d - Polynomial.C ((d : ℚ)⁻¹) * (Polynomial.X * Polynomial.derivative (h ^ d))) := by
  -- Differentiate `g * h ≡ 1 (mod X^{μ + 1})` and multiply by `X * h^d`.
  have hderiv : CongMod μ (Polynomial.derivative (g * h)) 0 := by
    simpa using congMod_derivative hgh
  rw [Polynomial.derivative_mul] at hderiv
  have hXderiv :
      CongMod (μ + 1)
        (Polynomial.X * (Polynomial.derivative g * h + g * Polynomial.derivative h)) 0 := by
    simpa using congMod_X_mul hderiv
  have hrel :
      CongMod (μ + 1)
        ((Polynomial.X * Polynomial.derivative g * h) * h ^ d)
        (-(g * h) * (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h)) := by
    have hmul := congMod_mul hXderiv (congMod_refl (μ + 1) (h ^ d))
    have hhd : h * h ^ (d - 1) = h ^ d := by
      simpa [Nat.sub_add_cancel hd] using (pow_succ' h (d - 1)).symm
    refine ⟨hmul.choose, ?_⟩
    calc (Polynomial.X * Polynomial.derivative g * h) * h ^ d -
          (-(g * h) * (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h))
        = (Polynomial.X * Polynomial.derivative g * h) * h ^ d +
            g * Polynomial.X * Polynomial.derivative h * (h * h ^ (d - 1)) := by ring
      _ = Polynomial.X * (Polynomial.derivative g * h + g * Polynomial.derivative h) *
            h ^ d - 0 * h ^ d := by
          rw [hhd]
          ring
      _ = Polynomial.X ^ (μ + 1) * hmul.choose := hmul.choose_spec
  -- Replace `g * h` with `1` modulo `X^{μ + 1}` and rewrite `X * h^{d - 1} * h'` via `(h^d)'`.
  have h1 :
      CongMod (μ + 1)
        ((g + Polynomial.X * Polynomial.derivative g) * h ^ (d + 1))
        ((g * h) * h ^ d - (g * h) * (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h)) := by
    have hsplit :
        (g + Polynomial.X * Polynomial.derivative g) * h ^ (d + 1) =
          (g * h) * h ^ d + (Polynomial.X * Polynomial.derivative g * h) * h ^ d := by
      rw [pow_succ]
      ring
    rw [hsplit, sub_eq_add_neg, neg_mul_eq_neg_mul]
    exact congMod_add (congMod_refl _ _) hrel
  have h2 :
      CongMod (μ + 1)
        ((g * h) * h ^ d - (g * h) * (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h))
        (1 * h ^ d - 1 * (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h)) :=
    congMod_sub
      (congMod_mul hgh (congMod_refl _ _))
      (congMod_mul hgh (congMod_refl _ _))
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_d :
      Polynomial.C ((d : ℚ)⁻¹) * (Polynomial.X * Polynomial.derivative (h ^ d)) =
        Polynomial.X * h ^ (d - 1) * Polynomial.derivative h := by
    rw [Polynomial.derivative_pow]
    calc Polynomial.C ((d : ℚ)⁻¹) *
          (Polynomial.X * (Polynomial.C (d : ℚ) * h ^ (d - 1) * Polynomial.derivative h))
        = (Polynomial.C ((d : ℚ)⁻¹) * Polynomial.C (d : ℚ)) *
            (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h) := by ring
      _ = Polynomial.X * h ^ (d - 1) * Polynomial.derivative h := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hd_ne, Polynomial.C_1, one_mul]
  simpa [one_mul, hpow_d] using congMod_trans h1 h2

private theorem coeff_lagrange_vanish {d : ℕ} (hd : 1 ≤ d) (h : Polynomial ℚ) :
    (h ^ d - Polynomial.C ((d : ℚ)⁻¹) * (Polynomial.X * Polynomial.derivative (h ^ d))).coeff d =
      0 := by
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hX :
      (Polynomial.X * Polynomial.derivative (h ^ d)).coeff d =
        (h ^ d).coeff d * (d : ℚ) := by
    conv_lhs => rw [← hd_eq]
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hd_eq]
    have hcast : ((d - 1 : ℕ) : ℚ) + 1 = (d : ℚ) := by exact_mod_cast hd_eq
    rw [hcast]
  have hcancel : (d : ℚ)⁻¹ * ((h ^ d).coeff d * (d : ℚ)) = (h ^ d).coeff d := by
    calc (d : ℚ)⁻¹ * ((h ^ d).coeff d * (d : ℚ))
        = ((d : ℚ)⁻¹ * (d : ℚ)) * (h ^ d).coeff d := by ring
      _ = (h ^ d).coeff d := by rw [inv_mul_cancel₀ hd_ne, one_mul]
  rw [hX, hcancel, sub_self]

private theorem coeff_mul_nonneg {P Q : Polynomial ℚ}
    (hP : ∀ i, 0 ≤ P.coeff i) (hQ : ∀ i, 0 ≤ Q.coeff i) (i : ℕ) :
    0 ≤ (P * Q).coeff i := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.fst) (hQ x.snd)

private theorem coeff_pow_nonneg {P : Polynomial ℚ} (hP : ∀ i, 0 ≤ P.coeff i) (k i : ℕ) :
    0 ≤ (P ^ k).coeff i := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg ih hP i

private theorem coeff_mul_ge_coeff_zero_mul {P Q : Polynomial ℚ}
    (hP : ∀ i, 0 ≤ P.coeff i) (hQ : ∀ i, 0 ≤ Q.coeff i) (i : ℕ) :
    P.coeff 0 * Q.coeff i ≤ (P * Q).coeff i := by
  rw [Polynomial.coeff_mul]
  have hmem : ((0 : ℕ), i) ∈ antidiagonal i := by simp
  exact Finset.single_le_sum (fun x _ => mul_nonneg (hP x.fst) (hQ x.snd)) hmem

/-- Bürmann–Lagrange vanishing of the degree-`μ` coefficient of
`derivative (∑_{b ≤ μ} c_b u^b) * h^(μ + 1)` when `u = X * g` and `g * h ≡ 1 (mod X^(μ + 1))`. -/
private theorem lagrange_lhs_coeff_zero {μ : ℕ} {g h : Polynomial ℚ}
    (hgh : CongMod (μ + 1) (g * h) 1) (c : ℕ → ℚ) :
    (Polynomial.derivative (∑ b ∈ range (μ + 1), Polynomial.C (c b) * (Polynomial.X * g) ^ b) *
      h ^ (μ + 1)).coeff μ = 0 := by
  rw [Polynomial.derivative_sum, Finset.sum_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · have hb_le : b ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    set d := μ + 1 - b
    have hd : 1 ≤ d := by omega
    have hbd : d + (b - 1) = μ := by omega
    have hbd1 : (b - 1) + (d + 1) = μ + 1 := by omega
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
    have hu_deriv :
        Polynomial.derivative (Polynomial.X * g) = g + Polynomial.X * Polynomial.derivative g := by
      simp only [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
    have hterm :
        Polynomial.C (c b) * (Polynomial.C (b : ℚ) * (Polynomial.X * g) ^ (b - 1) *
            Polynomial.derivative (Polynomial.X * g)) * h ^ (μ + 1) =
          Polynomial.C (c b * (b : ℚ)) *
            (Polynomial.X ^ (b - 1) * (g * h) ^ (b - 1) *
              ((g + Polynomial.X * Polynomial.derivative g) * h ^ (d + 1))) := by
      rw [hu_deriv, ← hbd1, pow_add h (b - 1) (d + 1), Polynomial.C_mul]
      ring
    rw [hterm, Polynomial.coeff_C_mul]
    have hc1 : CongMod (μ + 1) (Polynomial.X ^ (b - 1) * (g * h) ^ (b - 1))
        (Polynomial.X ^ (b - 1)) := by
      simpa using congMod_mul (congMod_refl (μ + 1) (Polynomial.X ^ (b - 1)))
        (congMod_pow hgh (b - 1))
    have hcong_b := congMod_mul hc1 (lagrange_vanish_step hd hgh)
    rw [(congMod_iff_coeff (μ + 1) _ _).mp hcong_b μ (by omega), ← hbd,
      Polynomial.coeff_X_pow_mul, coeff_lagrange_vanish hd h, mul_zero]

/-- Derivative identity modulo `X^(μ + 1)` for `invΨ^m * (S^α * ψ^r)^(μ + 1)`. -/
private theorem congMod_derivative_pInv_pow {m r α μ e : ℕ} {ψ invΨ S : Polynomial ℚ}
    (hm : 1 ≤ m) (hψ_inv : CongMod (μ + 2) (ψ * invΨ) 1) (hexp_r : (m + 1) + e = r * (μ + 1)) :
    CongMod (μ + 1)
      (Polynomial.derivative (invΨ ^ m) * (S ^ α * ψ ^ r) ^ (μ + 1))
      (-Polynomial.C (m : ℚ) * (Polynomial.derivative ψ * (ψ ^ e * S ^ (α * (μ + 1))))) := by
  have hψ_inv_μ : CongMod (μ + 1) (ψ * invΨ) 1 := congMod_mono (by omega) hψ_inv
  -- Differentiate `ψ * invΨ ≡ 1 (mod X^{μ + 2})` to get `invΨ' ≡ -ψ' * invΨ^2 (mod X^{μ + 1})`.
  have hinv_deriv :
      CongMod (μ + 1) (Polynomial.derivative invΨ) (-Polynomial.derivative ψ * invΨ ^ 2) := by
    have hd := congMod_derivative hψ_inv
    rw [Polynomial.derivative_one, Polynomial.derivative_mul] at hd
    have hmul := congMod_mul (congMod_refl (μ + 1) invΨ) hd
    have hstep1 : CongMod (μ + 1) (invΨ * ψ * Polynomial.derivative invΨ)
        (-Polynomial.derivative ψ * invΨ ^ 2) :=
      ⟨hmul.choose, by
        calc invΨ * ψ * Polynomial.derivative invΨ - (-Polynomial.derivative ψ * invΨ ^ 2)
            = invΨ * (Polynomial.derivative ψ * invΨ + ψ * Polynomial.derivative invΨ) -
                invΨ * 0 := by ring
          _ = Polynomial.X ^ (μ + 1) * hmul.choose := hmul.choose_spec⟩
    have hstep0 : CongMod (μ + 1) (Polynomial.derivative invΨ)
        (invΨ * ψ * Polynomial.derivative invΨ) := by
      have hc : CongMod (μ + 1) 1 (invΨ * ψ) := by
        rw [mul_comm]
        exact congMod_symm hψ_inv_μ
      simpa using congMod_mul hc (congMod_refl (μ + 1) (Polynomial.derivative invΨ))
    exact congMod_trans hstep0 hstep1
  -- Substitute into `(invΨ^m)' = m * invΨ^{m - 1} * invΨ'` and cancel `(ψ * invΨ)^{m + 1} ≡ 1`.
  rw [Polynomial.derivative_pow]
  have hc_deriv := congMod_mul
    (congMod_mul (congMod_refl (μ + 1) (Polynomial.C (m : ℚ) * invΨ ^ (m - 1))) hinv_deriv)
    (congMod_refl (μ + 1) ((S ^ α * ψ ^ r) ^ (μ + 1)))
  have hrewrite :
      Polynomial.C (m : ℚ) * invΨ ^ (m - 1) * (-Polynomial.derivative ψ * invΨ ^ 2) *
          (S ^ α * ψ ^ r) ^ (μ + 1) =
        -Polynomial.C (m : ℚ) * Polynomial.derivative ψ * (ψ * invΨ) ^ (m + 1) *
          (ψ ^ e * S ^ (α * (μ + 1))) := by
    have hh_pow : (S ^ α * ψ ^ r) ^ (μ + 1) = S ^ (α * (μ + 1)) * ψ ^ ((m + 1) + e) := by
      rw [hexp_r, mul_pow, ← pow_mul, ← pow_mul]
    have hm_exp : m - 1 + 2 = m + 1 := by omega
    rw [hh_pow, pow_add ψ (m + 1) e]
    calc Polynomial.C (m : ℚ) * invΨ ^ (m - 1) * (-Polynomial.derivative ψ * invΨ ^ 2) *
            (S ^ (α * (μ + 1)) * (ψ ^ (m + 1) * ψ ^ e))
        = -Polynomial.C (m : ℚ) * Polynomial.derivative ψ *
            (invΨ ^ (m - 1) * invΨ ^ 2) * ψ ^ (m + 1) * (ψ ^ e * S ^ (α * (μ + 1))) := by ring
      _ = -Polynomial.C (m : ℚ) * Polynomial.derivative ψ * (ψ * invΨ) ^ (m + 1) *
            (ψ ^ e * S ^ (α * (μ + 1))) := by
          rw [← pow_add invΨ (m - 1) 2, hm_exp, mul_pow]
          ring
  rw [hrewrite] at hc_deriv
  refine congMod_trans hc_deriv ?_
  simpa [mul_assoc] using congMod_mul
    (congMod_mul (congMod_refl (μ + 1) (-Polynomial.C (m : ℚ) * Polynomial.derivative ψ))
      (congMod_pow hψ_inv_μ (m + 1)))
    (congMod_refl (μ + 1) (ψ ^ e * S ^ (α * (μ + 1))))

/-- Positivity of the degree-`μ` coefficient of `ψ' * ψ^e * (∑_{i ≤ μ} X^i)^K` for `K ≥ 1`. -/
private theorem extremal_pos_term_pos {μ e K : ℕ} (hK : 1 ≤ K) {ψ : Polynomial ℚ}
    (hψ0 : ψ.coeff 0 = 1) (hψ_nonneg : ∀ j, 0 ≤ ψ.coeff j) (hψ1 : 0 < ψ.coeff 1) :
    0 < (Polynomial.derivative ψ * (ψ ^ e *
      (∑ i ∈ range (μ + 1), (Polynomial.X : Polynomial ℚ) ^ i) ^ K)).coeff μ := by
  set S : Polynomial ℚ := ∑ i ∈ range (μ + 1), (Polynomial.X : Polynomial ℚ) ^ i
  have hS_nonneg (i : ℕ) : 0 ≤ S.coeff i := by
    simp only [S, Polynomial.finsetSum_coeff]
    exact Finset.sum_nonneg fun _ _ => by
      rw [Polynomial.coeff_X_pow]
      split_ifs <;> norm_num
  have hS_coeff (t : ℕ) (ht : t ≤ μ) : S.coeff t = 1 := by
    simp only [S, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hbt
      rw [Polynomial.coeff_X_pow, ite_eq_right hbt.symm]
    · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
  have hSK_ge_one : ∀ k : ℕ, 1 ≤ k → 1 ≤ (S ^ k).coeff μ := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [hS_coeff μ le_rfl]
      · rw [pow_succ']
        have hge := coeff_mul_ge_coeff_zero_mul hS_nonneg (coeff_pow_nonneg hS_nonneg k) μ
        rw [hS_coeff 0 (Nat.zero_le μ), one_mul] at hge
        exact le_trans (ih (by omega)) hge
  have hψe_nonneg : ∀ i, 0 ≤ (ψ ^ e).coeff i := coeff_pow_nonneg hψ_nonneg e
  have hψe_zero : (ψ ^ e).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, hψ0, one_pow]
  have hprod1_ge : 1 ≤ (ψ ^ e * S ^ K).coeff μ := by
    have hge := coeff_mul_ge_coeff_zero_mul hψe_nonneg (coeff_pow_nonneg hS_nonneg K) μ
    rw [hψe_zero, one_mul] at hge
    exact le_trans (hSK_ge_one K hK) hge
  have hderiv_nonneg (i : ℕ) : 0 ≤ (Polynomial.derivative ψ).coeff i := by
    rw [Polynomial.coeff_derivative]
    exact mul_nonneg (hψ_nonneg (i + 1)) (by positivity)
  have hge := coeff_mul_ge_coeff_zero_mul hderiv_nonneg
    (coeff_mul_nonneg hψe_nonneg (coeff_pow_nonneg hS_nonneg K)) μ
  simp only [Polynomial.coeff_derivative, zero_add, Nat.cast_zero, mul_one] at hge
  exact lt_of_lt_of_le (mul_pos hψ1 (lt_of_lt_of_le zero_lt_one hprod1_ge)) hge

/-- Auxiliary Lagrange-inversion variable `u = X * (1 - X)^α * (pInv (m / r + 2) ψ)^r`. -/
private noncomputable def extremalU (m r α : ℕ) (ψ : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.X * ((1 - Polynomial.X) ^ α * pInv (m / r + 2) ψ ^ r)

/-- Auxiliary Gleason polynomial sum `∑_{b ≤ m / r} c_b ψ^{m - r b} (X (1 - X)^α)^b`. -/
private noncomputable def extremalW (m r α : ℕ) (ψ : Polynomial ℚ) (c : ℕ → ℚ) : Polynomial ℚ :=
  ∑ b ∈ range (m / r + 1),
    Polynomial.C (c b) * ψ ^ (m - r * b) * (Polynomial.X * (1 - Polynomial.X) ^ α) ^ b

/-- Truncation congruence modulo `X^(m / r + 2)` relating the Lagrange-inversion expansion `W` to
`invΨ^m + W_{μ + 1} X^{μ + 1}`. -/
private theorem extremal_congMod_W {m r α : ℕ} (ψ : Polynomial ℚ) (hψ0 : ψ.coeff 0 = 1)
    (c : ℕ → ℚ) (hc0 : c 0 = 1)
    (hvanish : ∀ j ∈ Icc 1 (m / r), (extremalW m r α ψ c).coeff j = 0) :
    CongMod (m / r + 2)
      (∑ b ∈ range (m / r + 1), Polynomial.C (c b) * extremalU m r α ψ ^ b)
      (pInv (m / r + 2) ψ ^ m +
        Polynomial.C ((extremalW m r α ψ c).coeff (m / r + 1)) *
          Polynomial.X ^ (m / r + 1)) := by
  set μ := m / r
  set N := μ + 2
  set invΨ : Polynomial ℚ := pInv N ψ
  set φ : Polynomial ℚ := Polynomial.X * (1 - Polynomial.X) ^ α
  set u : Polynomial ℚ := extremalU m r α ψ
  set W : Polynomial ℚ := extremalW m r α ψ c
  have hψ_inv : CongMod N (ψ * invΨ) 1 := congMod_mul_pInv N hψ0
  have hinv0 : invΨ.coeff 0 = 1 := pInv_coeff_zero (Nat.succ_le_succ (Nat.zero_le (μ + 1))) hψ0
  -- Left side: multiply `W` by `invΨ^m` and replace `(ψ * invΨ)^{m - r b} ≡ 1`.
  have hW_lhs : CongMod N (W * invΨ ^ m) (∑ b ∈ range (μ + 1), Polynomial.C (c b) * u ^ b) := by
    dsimp only [W, extremalW]
    rw [Finset.sum_mul]
    refine congMod_sum (range (μ + 1)) fun b hb => ?_
    have hrb : r * b ≤ m := le_trans
      (Nat.mul_le_mul_left r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))) (Nat.mul_div_le m r)
    have hinv_split : invΨ ^ m = invΨ ^ (m - r * b) * (invΨ ^ r) ^ b := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hrb]
    have hu_eq : u = φ * invΨ ^ r := by
      dsimp only [u, extremalU, invΨ, N, μ, φ]
      ring
    have hterm : Polynomial.C (c b) * ψ ^ (m - r * b) * φ ^ b * invΨ ^ m =
        Polynomial.C (c b) * (ψ * invΨ) ^ (m - r * b) * u ^ b := by
      rw [hinv_split, hu_eq]
      ring
    rw [hterm]
    simpa [mul_one] using congMod_mul
      (congMod_mul (congMod_refl N (Polynomial.C (c b))) (congMod_pow hψ_inv (m - r * b)))
      (congMod_refl N (u ^ b))
  -- Right side: `W ≡ 1 + W_{μ + 1} X^{μ + 1} (mod X^N)` because coefficients `1, …, μ` vanish.
  have hW0 : W.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [W, extremalW]
    rw [Polynomial.eval_finsetSum, Finset.sum_range_succ']
    have hφ0 : φ.eval 0 = 0 := by simp [φ]
    have hψ_ev0 : ψ.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hψ0]
    have htail :
        ∑ k ∈ range μ,
            (Polynomial.C (c (k + 1)) * ψ ^ (m - r * (k + 1)) * φ ^ (k + 1)).eval 0 = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hφ0]
    rw [htail, zero_add]
    simp [hc0, hψ_ev0]
  have hW_trunc : CongMod N W (1 + Polynomial.C (W.coeff (μ + 1)) * Polynomial.X ^ (μ + 1)) := by
    rw [congMod_iff_coeff]
    intro j hj
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [hW0]
    · rcases eq_or_ne j (μ + 1) with rfl | hjμ
      · simp
      · simp only [hj0, hjμ, ↓reduceIte, zero_add, mul_zero]
        exact hvanish j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hX_inv : CongMod N (Polynomial.X ^ (μ + 1) * invΨ ^ m) (Polynomial.X ^ (μ + 1)) := by
    rw [congMod_iff_coeff]
    intro j hj
    rw [Polynomial.coeff_X_pow_mul' (invΨ ^ m) (μ + 1) j, Polynomial.coeff_X_pow]
    rcases lt_or_ge j (μ + 1) with hj_lt | hj_ge
    · split_ifs <;> first | rfl | omega
    · have hj_eq : j = μ + 1 := by omega
      subst hj_eq
      simp only [le_refl, ↓reduceIte, Nat.sub_self]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero, hinv0, one_pow]
  have hW_rhs : CongMod N (W * invΨ ^ m)
      (invΨ ^ m + Polynomial.C (W.coeff (μ + 1)) * Polynomial.X ^ (μ + 1)) := by
    have hmul := congMod_mul hW_trunc (congMod_refl N (invΨ ^ m))
    rw [add_mul, one_mul, mul_assoc] at hmul
    exact congMod_trans hmul
      (congMod_add (congMod_refl N _) (congMod_mul (congMod_refl N _) hX_inv))
  exact congMod_trans (congMod_symm hW_lhs) hW_rhs

private theorem extremal_coeff_pos {m r α : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hα : 1 ≤ α)
    (ψ : Polynomial ℚ) (hψ0 : ψ.coeff 0 = 1) (hψ_nonneg : ∀ j, 0 ≤ ψ.coeff j)
    (hψ1 : 0 < ψ.coeff 1) (c : ℕ → ℚ) (hc0 : c 0 = 1)
    (hvanish : ∀ j ∈ Icc 1 (m / r), (extremalW m r α ψ c).coeff j = 0) :
    0 < (extremalW m r α ψ c).coeff (m / r + 1) := by
  set μ := m / r
  set N := μ + 2
  set W : Polynomial ℚ := extremalW m r α ψ c
  set invΨ : Polynomial ℚ := pInv N ψ
  set g : Polynomial ℚ := (1 - Polynomial.X) ^ α * invΨ ^ r
  set S : Polynomial ℚ := ∑ i ∈ range (μ + 1), (Polynomial.X : Polynomial ℚ) ^ i
  set h : Polynomial ℚ := S ^ α * ψ ^ r
  -- Differentiate the truncation congruence and multiply by `h^{μ + 1}`.
  have hψ_inv : CongMod N (ψ * invΨ) 1 := congMod_mul_pInv N hψ0
  have hderiv_eq := congMod_mul
    (by
      have hd := congMod_derivative (extremal_congMod_W (α := α) ψ hψ0 c hc0 hvanish)
      rwa [Polynomial.derivative_add] at hd)
    (congMod_refl (μ + 1) (h ^ (μ + 1)))
  have hS_inv : CongMod (μ + 1) ((1 - Polynomial.X) * S) 1 := ⟨-1, by
    calc (1 - Polynomial.X) * S - 1 = -((Polynomial.X - 1) * S) - 1 := by ring
      _ = -(Polynomial.X ^ (μ + 1) - 1) - 1 := by
          dsimp only [S]
          rw [mul_geom_sum]
      _ = Polynomial.X ^ (μ + 1) * (-1) := by ring⟩
  have hgh : CongMod (μ + 1) (g * h) 1 := by
    have hprod : g * h = ((1 - Polynomial.X) * S) ^ α * (ψ * invΨ) ^ r := by
      simp only [g, h, mul_pow]
      ring
    rw [hprod]
    simpa using congMod_mul (congMod_pow hS_inv α) (congMod_pow (congMod_mono (by omega) hψ_inv) r)
  have hh0 : (h ^ (μ + 1)).coeff 0 = 1 := by
    have hS0 : S.eval 0 = 1 := by
      dsimp only [S]
      rw [Polynomial.eval_finsetSum, Finset.sum_range_succ',
        Finset.sum_eq_zero fun k _ => by simp [Polynomial.eval_pow, zero_pow (Nat.succ_ne_zero k)],
        zero_add]
      simp
    have hψ_ev0 : ψ.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hψ0]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [h, hS0, hψ_ev0]
  -- Evaluate the two right-hand terms at `[X^μ]`, while the left-hand side vanishes by Lagrange.
  have hrhs_second :
      (Polynomial.derivative (Polynomial.C (W.coeff (μ + 1)) * Polynomial.X ^ (μ + 1)) *
        h ^ (μ + 1)).coeff μ = W.coeff (μ + 1) * ((μ : ℚ) + 1) := by
    have hreorder :
        Polynomial.C (W.coeff (μ + 1) * ((μ + 1 : ℕ) : ℚ)) * Polynomial.X ^ μ * h ^ (μ + 1) =
          Polynomial.X ^ μ *
            (Polynomial.C (W.coeff (μ + 1) * ((μ + 1 : ℕ) : ℚ)) * h ^ (μ + 1)) := by
      ring
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Nat.add_sub_cancel, mul_one, ← mul_assoc, ← Polynomial.C_mul, hreorder,
      Polynomial.coeff_X_pow_mul']
    simp [hh0]
  set e := r - 1 - m % r
  have hm_mod_lt : m % r < r := Nat.mod_lt m hr
  have hm_div_mod : r * μ + m % r = m := Nat.div_add_mod m r
  have hexp_r : (m + 1) + e = r * (μ + 1) := by
    have hr_mul : r * (μ + 1) = r * μ + r := by ring
    dsimp [e]
    omega
  have hrhs_first : (Polynomial.derivative (invΨ ^ m) * h ^ (μ + 1)).coeff μ =
      -(m : ℚ) * (Polynomial.derivative ψ * (ψ ^ e * S ^ (α * (μ + 1)))).coeff μ := by
    rw [(congMod_iff_coeff (μ + 1) _ _).mp
      (congMod_derivative_pInv_pow hm hψ_inv hexp_r) μ (by omega),
      neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul, neg_mul]
  -- Balance `W_{μ + 1} * (μ + 1) = m * [X^μ](ψ' ψ^e S^{α(μ + 1)}) > 0`.
  have hbalance : W.coeff (μ + 1) * ((μ : ℚ) + 1) =
      (m : ℚ) * (Polynomial.derivative ψ * (ψ ^ e * S ^ (α * (μ + 1)))).coeff μ := by
    have hcoeff := (congMod_iff_coeff (μ + 1) _ _).mp hderiv_eq μ (by omega)
    change (Polynomial.derivative
        (∑ b ∈ range (μ + 1), Polynomial.C (c b) * (Polynomial.X * g) ^ b) *
          h ^ (μ + 1)).coeff μ = _ at hcoeff
    rw [lagrange_lhs_coeff_zero hgh c, add_mul, Polynomial.coeff_add, hrhs_first,
      hrhs_second] at hcoeff
    linarith
  have hK : 1 ≤ α * (μ + 1) := Nat.mul_pos hα (Nat.succ_pos μ)
  have hpos := mul_pos (Nat.cast_pos.mpr (by omega : 0 < m))
    (extremal_pos_term_pos (μ := μ) (e := e) hK hψ0 hψ_nonneg hψ1)
  exact (mul_pos_iff_of_pos_right (by positivity : (0 : ℚ) < (μ : ℚ) + 1)).mp (hbalance ▸ hpos)

/-! ### Mallows–Sloane extremal minimum-weight bounds -/

section MinWeightExtraction

variable {F : Type u} [CommRing F] [Fintype F] [DecidableEq F] {n : ℕ}

private theorem weightCount_eq_zero_of_lt {w : ℕ} (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (hw0 : w ≠ 0)
    (hmin : ∀ c ∈ C, c ≠ 0 → w < vecHammingWeight c) :
    weightCount C w = 0 := by
  rw [weightCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro c - ⟨hc, hcw⟩
  have hc0 : c ≠ 0 := by
    intro h0
    subst h0
    exact hw0 (by rw [← hcw, (vecHammingWeight_eq_zero_iff 0).mpr rfl])
  exact (ne_of_gt (hmin c hc hc0)) hcw

private theorem exists_codeword_of_weightCount_pos {w : ℕ} (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (hw0 : 0 < w) (hpos : 0 < weightCount C w) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c = w := by
  rw [weightCount, Finset.card_pos] at hpos
  rcases hpos with ⟨c, hc⟩
  rw [Finset.mem_filter] at hc
  rcases hc with ⟨-, hcC, hcw⟩
  have hc0 : c ≠ 0 := by
    intro h0
    subst h0
    rw [(vecHammingWeight_eq_zero_iff 0).mpr rfl] at hcw
    omega
  exact ⟨c, hcC, hc0, hcw⟩

end MinWeightExtraction

private noncomputable def substPow (s : ℕ) : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ s)

private theorem substPow_X (s : ℕ) : substPow s Polynomial.X = Polynomial.X ^ s := by
  simp [substPow]

private theorem coeff_substPow_mul {s : ℕ} (hs : 1 ≤ s) (p : Polynomial ℚ) (j : ℕ) :
    (substPow s p).coeff (s * j) = p.coeff j := by
  conv_lhs => rw [Polynomial.as_sum_range p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hterm (i : ℕ) :
      (substPow s (Polynomial.monomial i (p.coeff i))).coeff (s * j) =
        if s * j = s * i then p.coeff i else 0 := by
    simp [substPow, ← pow_mul, Polynomial.coeff_X_pow]
  simp_rw [hterm]
  rcases le_or_gt j p.natDegree with hj | hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : s * j ≠ s * i := fun h => hij.symm ((Nat.mul_right_inj (by omega)).mp h)
      rw [ite_eq_right hne]
    · intro hj_mem
      exact absurd (Finset.mem_range.mpr (by omega)) hj_mem
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < p.natDegree + 1 := Finset.mem_range.mp hi
    have hne : s * j ≠ s * i := fun h => by
      have hij : j = i := (Nat.mul_right_inj (by omega)).mp h
      omega
    rw [ite_eq_right hne]

private noncomputable def homEv : MvPolynomial (Fin 2) ℤ →+* Polynomial (Polynomial ℚ) :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial (Polynomial ℚ)))
    ![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X]

private theorem coeff_C_mul_X_pow_outer (A : Polynomial ℚ) (k m : ℕ) :
    (Polynomial.C A * (Polynomial.X : Polynomial (Polynomial ℚ)) ^ k).coeff m =
      if m = k then A else 0 := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> simp

private theorem coeff_homEv_homWeightEnum {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    (homEv (homWeightEnum C)).coeff n =
      ∑ w ∈ range (n + 1), Polynomial.C (weightCount C w : ℚ) * Polynomial.X ^ w := by
  rw [homWeightEnum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw_le : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  have hnw : n - w + w = n := Nat.sub_add_cancel hw_le
  have hterm :
      homEv (MvPolynomial.C (weightCount C w : ℤ) *
          MvPolynomial.X 0 ^ (n - w) * MvPolynomial.X 1 ^ w) =
        Polynomial.C (Polynomial.C (weightCount C w : ℚ) * Polynomial.X ^ w) *
          (Polynomial.X : Polynomial (Polynomial ℚ)) ^ n := by
    have hstep :
        homEv (MvPolynomial.C (weightCount C w : ℤ) *
            MvPolynomial.X 0 ^ (n - w) * MvPolynomial.X 1 ^ w) =
          Polynomial.C (Polynomial.C (weightCount C w : ℚ)) * Polynomial.X ^ (n - w) *
            (Polynomial.C Polynomial.X ^ w * Polynomial.X ^ w) := by
      simp [homEv, mul_pow]
    calc homEv (MvPolynomial.C (weightCount C w : ℤ) *
            MvPolynomial.X 0 ^ (n - w) * MvPolynomial.X 1 ^ w)
        = (Polynomial.C (Polynomial.C (weightCount C w : ℚ)) *
            Polynomial.C (Polynomial.X ^ w)) *
            (Polynomial.X ^ (n - w) * Polynomial.X ^ w) := by
          rw [hstep, ← map_pow Polynomial.C]
          ring
      _ = Polynomial.C (Polynomial.C (weightCount C w : ℚ) * Polynomial.X ^ w) *
            Polynomial.X ^ n := by
          rw [← map_mul Polynomial.C, ← pow_add, hnw]
  rw [hterm, coeff_C_mul_X_pow_outer]
  simp

private theorem homEv_aeval_monomial_coeff {d r s : ℕ} (ψ_mv φ_mv : MvPolynomial (Fin 2) ℤ)
    (ψ_t φ_t : Polynomial ℚ) (v : Fin 2 →₀ ℕ) (a : ℤ) (N : ℕ)
    (hψ_ev : homEv ψ_mv = Polynomial.C (substPow s ψ_t) * Polynomial.X ^ d)
    (hφ_ev : homEv φ_mv = Polynomial.C (substPow s φ_t) * Polynomial.X ^ (d * r)) :
    (homEv ((MvPolynomial.aeval ![ψ_mv, φ_mv]) (MvPolynomial.monomial v a))).coeff N =
      if N = d * v 0 + d * r * v 1 then
        Polynomial.C (a : ℚ) * (substPow s ψ_t) ^ v 0 * (substPow s φ_t) ^ v 1
      else 0 := by
  have hv_prod : (v.prod fun n e => MvPolynomial.X n ^ e : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.X 0 ^ v 0 * MvPolynomial.X 1 ^ v 1 := by
    rw [Finsupp.prod_of_support_subset v (Finset.subset_univ v.support) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_two]
  have hgather :
      homEv ((MvPolynomial.aeval ![ψ_mv, φ_mv]) (MvPolynomial.monomial v a)) =
        Polynomial.C (Polynomial.C (a : ℚ) * substPow s ψ_t ^ v 0 * substPow s φ_t ^ v 1) *
          Polynomial.X ^ (d * v 0 + d * r * v 1) := by
    rw [MvPolynomial.monomial_eq, hv_prod]
    simp [hψ_ev, hφ_ev, mul_pow, pow_add, pow_mul]
    ring
  rw [hgather, coeff_C_mul_X_pow_outer]

private theorem coeff_homEv_aeval_gleason {d m r s : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (ψ_mv φ_mv P : MvPolynomial (Fin 2) ℤ) (ψ_t φ_t : Polynomial ℚ)
    (hψ_ev : homEv ψ_mv = Polynomial.C (substPow s ψ_t) * Polynomial.X ^ d)
    (hφ_ev : homEv φ_mv = Polynomial.C (substPow s φ_t) * Polynomial.X ^ (d * r)) :
    (homEv (MvPolynomial.aeval ![ψ_mv, φ_mv] P)).coeff (d * m) =
      substPow s
        (∑ b ∈ range (m / r + 1),
          Polynomial.C (P.coeff (Finsupp.equivFunOnFinite.symm ![m - r * b, b]) : ℚ) *
            ψ_t ^ (m - r * b) * φ_t ^ b) := by
  classical
  -- Expand `P` into monomials and filter to weighted degree `d * v 0 + d * r * v 1 = d * m`.
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum, map_sum, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun v _ =>
      homEv_aeval_monomial_coeff ψ_mv φ_mv ψ_t φ_t v (P.coeff v) (d * m) hψ_ev hφ_ev,
    ← Finset.sum_filter]
  set idx : ℕ → Fin 2 →₀ ℕ := fun b => Finsupp.equivFunOnFinite.symm ![m - r * b, b]
  have hidx0 (b) : idx b 0 = m - r * b := rfl
  have hidx1 (b) : idx b 1 = b := rfl
  have hrhs_expand :
      substPow s
          (∑ b ∈ range (m / r + 1),
            Polynomial.C (P.coeff (idx b) : ℚ) * ψ_t ^ (m - r * b) * φ_t ^ b) =
        ∑ b ∈ (range (m / r + 1)).filter (fun b => idx b ∈ P.support),
          Polynomial.C (P.coeff (idx b) : ℚ) *
            (substPow s ψ_t) ^ (m - r * b) * (substPow s φ_t) ^ b := by
    rw [map_sum]
    simp only [substPow, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hmem
    · rfl
    · simp [MvPolynomial.notMem_support_iff.mp hmem]
  rw [hrhs_expand]
  -- Reindex the filtered support bijectively via `b ↦ ![m - r * b, b]`.
  refine (Finset.sum_bij (fun b _ => idx b) ?_ ?_ ?_ fun _ _ => by rw [hidx0, hidx1]).symm
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hb_range, hb_supp⟩
    have hrb : r * b ≤ m := le_trans
      (Nat.mul_le_mul_left r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb_range)))
      (Nat.mul_div_le m r)
    refine Finset.mem_filter.mpr ⟨hb_supp, ?_⟩
    rw [hidx0, hidx1, mul_assoc d r b, ← Nat.mul_add, Nat.sub_add_cancel hrb]
  · intro b₁ _ b₂ _ heq
    simpa [hidx1] using congrArg (fun v : Fin 2 →₀ ℕ => v 1) heq
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_supp, hv_deg⟩
    have hm_eq : v 0 + r * v 1 = m := Nat.mul_left_cancel (by omega : 0 < d) (by
      calc d * (v 0 + r * v 1) = d * v 0 + d * r * v 1 := by ring
        _ = d * m := hv_deg.symm)
    have hv1_le : v 1 ≤ m / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [mul_comm]
      omega)
    have hidx_v : idx (v 1) = v := by
      ext i
      revert i
      refine Fin.forall_fin_two.mpr ⟨?_, rfl⟩
      rw [hidx0]
      omega
    refine ⟨v 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, hidx_v⟩
    rwa [hidx_v]

private theorem minWeight_le_of_gleason {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {n d m r s α : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s) (hα : 1 ≤ α)
    (hn : n = d * m) (hbound : s * (m / r + 1) ≤ n)
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    (ψ_mv φ_mv P : MvPolynomial (Fin 2) ℤ)
    (hP : homWeightEnum C = MvPolynomial.aeval ![ψ_mv, φ_mv] P)
    (ψ_t : Polynomial ℚ) (hψ0 : ψ_t.coeff 0 = 1) (hψ_nonneg : ∀ j, 0 ≤ ψ_t.coeff j)
    (hψ1 : 0 < ψ_t.coeff 1)
    (hψ_ev : homEv ψ_mv = Polynomial.C (substPow s ψ_t) * Polynomial.X ^ d)
    (hφ_ev :
      homEv φ_mv =
        Polynomial.C (substPow s (Polynomial.X * (1 - Polynomial.X) ^ α)) *
          Polynomial.X ^ (d * r)) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ s * (m / r + 1) := by
  set φ_t : Polynomial ℚ := Polynomial.X * (1 - Polynomial.X) ^ α
  set coeffFn : ℕ → ℚ := fun b =>
    (P.coeff (Finsupp.equivFunOnFinite.symm ![m - r * b, b]) : ℚ)
  set W_t : Polynomial ℚ := extremalW m r α ψ_t coeffFn
  -- Match the degree-`n` coefficient of `homEv (homWeightEnum C)` with `substPow s W_t`.
  have hpoly_eq :
      ∑ w ∈ range (n + 1), Polynomial.C (weightCount C w : ℚ) * Polynomial.X ^ w =
        substPow s W_t := by
    have h1 := congrArg (fun Q => (homEv Q).coeff n) hP
    rw [coeff_homEv_homWeightEnum C] at h1
    dsimp only [W_t, extremalW]
    rw [h1, hn, coeff_homEv_aeval_gleason hd hr ψ_mv φ_mv P ψ_t φ_t hψ_ev hφ_ev]
  have hWt_coeff : ∀ j, s * j ≤ n → W_t.coeff j = (weightCount C (s * j) : ℚ) := by
    intro j hsj
    rw [← coeff_substPow_mul hs W_t j, ← hpoly_eq, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single (s * j)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    · intro w _ hws
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with heq
      · exact absurd heq.symm hws
      · simp
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  -- Constant term `W_t(0) = A_0(C) = 1` determines `coeffFn 0 = 1`.
  have hc0 : coeffFn 0 = 1 := by
    have hW0_wt : W_t.coeff 0 = 1 := by
      rw [hWt_coeff 0 (by simp), Nat.mul_zero, weightCount_zero C]
      norm_num
    rw [Polynomial.coeff_zero_eq_eval_zero] at hW0_wt
    dsimp only [W_t, extremalW] at hW0_wt
    rw [Polynomial.eval_finsetSum, Finset.sum_range_succ'] at hW0_wt
    have hφ0 : φ_t.eval 0 = 0 := by simp [φ_t]
    have hψ_ev0 : ψ_t.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hψ0]
    have htail :
        ∑ k ∈ range (m / r),
            (Polynomial.C (coeffFn (k + 1)) * ψ_t ^ (m - r * (k + 1)) * φ_t ^ (k + 1)).eval 0 =
          0 := Finset.sum_eq_zero fun _ _ => by simp [hφ0]
    rw [htail, zero_add] at hW0_wt
    simpa [hψ_ev0] using hW0_wt
  -- If no nonzero codeword has weight `≤ s * (m / r + 1)`, `extremal_coeff_pos` forces one.
  by_cases hex : ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ s * (m / r + 1)
  · exact hex
  · have hmin : ∀ c ∈ C, c ≠ 0 → s * (m / r + 1) < vecHammingWeight c := by
      intro c hcC hc0_ne
      by_contra hle
      exact hex ⟨c, hcC, hc0_ne, Nat.not_lt.mp hle⟩
    have hvanish : ∀ j ∈ Icc 1 (m / r), W_t.coeff j = 0 := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj_le⟩
      have hsj_lt : s * j < s * (m / r + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hsj_le_n : s * j ≤ n := le_trans (Nat.le_of_lt hsj_lt) hbound
      have hsj_ne : s * j ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      have hmin_j : ∀ c ∈ C, c ≠ 0 → s * j < vecHammingWeight c :=
        fun c hcC hc0_ne => lt_trans hsj_lt (hmin c hcC hc0_ne)
      rw [hWt_coeff j hsj_le_n, weightCount_eq_zero_of_lt C hsj_ne hmin_j]
      norm_num
    have hpos_rat : 0 < W_t.coeff (m / r + 1) :=
      extremal_coeff_pos hm hr hα ψ_t hψ0 hψ_nonneg hψ1 coeffFn hc0 hvanish
    rw [hWt_coeff (m / r + 1) hbound] at hpos_rat
    have hpos_nat : 0 < weightCount C (s * (m / r + 1)) := Nat.cast_pos.mp hpos_rat
    have hs_pos : 0 < s * (m / r + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
    rcases exists_codeword_of_weightCount_pos C hs_pos hpos_nat with ⟨c, hcC, hc0_ne, hcw⟩
    exact ⟨c, hcC, hc0_ne, le_of_eq hcw⟩

private theorem mallows_sloane_from_quad {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {d m r s α : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s) (hα : 1 ≤ α)
    (hbound : s * (m / r + 1) ≤ d * m) (C : Submodule F (Fin (d * m) → F))
    [DecidablePred (· ∈ C)] (ψ_mv φ_mv P : MvPolynomial (Fin 2) ℤ)
    (hP : homWeightEnum C = MvPolynomial.aeval ![ψ_mv, φ_mv] P)
    {a b : ℚ} (ha : 0 < a) (hb : 0 ≤ b)
    (hψ_ev : homEv ψ_mv =
      Polynomial.C (substPow s
          (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2)) *
        Polynomial.X ^ d)
    (hφ_ev : homEv φ_mv =
      Polynomial.C (substPow s (Polynomial.X * (1 - Polynomial.X) ^ α)) *
        Polynomial.X ^ (d * r)) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ s * (d * m / (d * r)) + s := by
  have hdiv : d * m / (d * r) = m / r := Nat.mul_div_mul_left m r hd
  have hmul : s * (m / r) + s = s * (m / r + 1) := by ring
  rw [hdiv, hmul]
  set ψ_t : Polynomial ℚ := 1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
  have hψ0 : ψ_t.coeff 0 = 1 := by simp [ψ_t, Polynomial.coeff_X_pow]
  have hψ_nonneg (j : ℕ) : 0 ≤ ψ_t.coeff j := by
    rcases j with _ | _ | _ | j
    · simp [ψ_t]
    · simp [ψ_t, Polynomial.coeff_one, ha.le]
    · simp [ψ_t, Polynomial.coeff_one, hb]
    · simp [ψ_t, Polynomial.coeff_one]
  have hψ1 : 0 < ψ_t.coeff 1 := by
    simpa [ψ_t, Polynomial.coeff_one, Polynomial.coeff_X_pow] using ha
  exact minWeight_le_of_gleason hd hm hr hs hα rfl hbound C ψ_mv φ_mv P hP ψ_t hψ0 hψ_nonneg
    hψ1 hψ_ev hφ_ev

/-- Mallows–Sloane extremal minimum-weight bound for Type II codes (Mallows–Sloane 1973): if
`8 ≤ n`, every Type II code has a nonzero codeword of weight at most `4 * (n / 24) + 4`. -/
theorem mallows_sloane_typeII_minWeight_le {n : ℕ} (hn : 8 ≤ n)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : IsTypeIICode C) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ 4 * (n / 24) + 4 := by
  classical
  obtain ⟨⟨m, rfl⟩, ⟨P, hP, -⟩, -⟩ := gleason_typeII C hC
  refine mallows_sloane_from_quad (d := 8) (r := 3) (s := 4) (α := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) C gleasonPsi8 gleasonPhi24
    P hP (a := 14) (b := 1) (by norm_num) (by norm_num) ?_ ?_
  · simp [homEv, gleasonPsi8, substPow_X, map_ofNat]
    ring
  · simp [homEv, gleasonPhi24, substPow_X]
    ring

/-- Mallows–Sloane extremal minimum-weight bound for Type I binary self-dual codes
(Mallows–Sloane 1973): if `2 ≤ n`, every binary self-dual code has a nonzero codeword of weight
at most `2 * (n / 8) + 2`. -/
theorem mallows_sloane_typeI_minWeight_le {n : ℕ} (hn : 2 ≤ n)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : IsSelfDualCode C) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ 2 * (n / 8) + 2 := by
  classical
  obtain ⟨⟨m, rfl⟩, -, ⟨P, hP, -⟩, -⟩ := gleason_typeI C hC
  refine mallows_sloane_from_quad (d := 2) (r := 4) (s := 2) (α := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) C gleasonPsi2 gleasonPhi8
    P hP (a := 1) (b := 0) (by norm_num) (by norm_num) ?_ ?_
  · simp [homEv, gleasonPsi2, substPow_X]
    ring
  · simp [homEv, gleasonPhi8, substPow_X]
    ring

/-- Mallows–Sloane extremal minimum-weight bound for Type III ternary self-dual codes
(Mallows–Sloane 1973): if `4 ≤ n`, every ternary self-dual code has a nonzero codeword of weight
at most `3 * (n / 12) + 3`. -/
theorem mallows_sloane_typeIII_minWeight_le {n : ℕ} (hn : 4 ≤ n)
    (C : Submodule (ZMod 3) (Fin n → ZMod 3)) (hC : IsSelfDualCode C) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ 3 * (n / 12) + 3 := by
  classical
  obtain ⟨⟨m, rfl⟩, -, ⟨P, hP, -⟩, -⟩ := gleason_typeIII C hC
  refine mallows_sloane_from_quad (d := 4) (r := 3) (s := 3) (α := 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) C gleasonPsi4 gleasonPhi12
    P hP (a := 8) (b := 0) (by norm_num) (by norm_num) ?_ ?_
  · simp [homEv, gleasonPsi4, substPow_X, map_ofNat]
    ring
  · simp [homEv, gleasonPhi12, substPow_X]
    ring

end Cslib.Code.MacWilliamsGleason
