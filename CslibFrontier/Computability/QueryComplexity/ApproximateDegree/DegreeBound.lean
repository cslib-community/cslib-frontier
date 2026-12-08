/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Degree Bound from Approximate Degree via Spectral Sensitivity

Proves that the exact polynomial degree of any total Boolean function on the hypercube is bounded
quadratically by its `ε`-approximate degree for every error parameter `0 ≤ ε < 1/2`, following
[AaronsonBenDavidKothariRaoTal2021] (`arXiv:2010.12629v1`, Theorems 4 and 18 and §4.3).

The proof proceeds in three steps:
1. Establish M. Riesz's trigonometric interpolation identity for trigonometric polynomials of
   degree at most `D` (M. Riesz, "Formule d'interpolation pour la dérivée d'un polynôme
   trigonométrique", *C. R. Acad. Sci. Paris* 158 (1914), pp. 1152–1154), giving an explicit
   `ℓ¹`-norm-`D` quadrature representation of the derivative.
2. Diagonalize the hypercube adjacency operator `K` in the Walsh–Hadamard eigenbasis and apply
   Riesz's identity to the Hamming-weight phase rotations `e^{-i t N}` to bound the operator norm
   `‖K P - P K‖ ≤ 2 D ‖p‖_∞` for any degree-`D` polynomial `p`, giving
   `λ(f) ≤ ((1 + 2 ε) / (1 - 2 ε)) · adeg_ε(f)`.
3. Combine with Huang's spectral sensitivity theorem `deg(f) ≤ λ(f)²` to conclude
   `deg(f) ≤ ((1 + 2 ε) / (1 - 2 ε))² · adeg_ε(f)²`, and in particular
   `deg(f) ≤ 4 · adeg_{1/6}(f)²`.

## Scaling convention vs. [AaronsonBenDavidKothariRaoTal2021]

`Cslib.QueryComplexity.approxDegree` approximates `{0, 1}`-valued Boolean functions with
symmetric error `ε` (`|p₀(x) - bitVal f x| ≤ ε`), whereas [AaronsonBenDavidKothariRaoTal2021]
(§4.3, Theorem 18) uses signed approximants bounded in `[-1, 1]` with one-sided error at each
output. Setting `q(x) = (2 p₀(x) - 1) / (1 + 2ε)` produces a signed approximant bounded in
`[-1, 1]` with parameter `η = 2ε / (1 + 2ε)`, whose signed deviation from `2f - 1` is at most
`2η` (i.e., `q(x) ∈ [1 - 2η, 1]` when `f(x) = true` and `q(x) ∈ [-1, -1 + 2η]` when
`f(x) = false`). The resulting factor `(1 - 2η)⁻¹ = (1 + 2ε) / (1 - 2ε)` accounts for the
displayed constant (and for `ε = 1/6`, `η = 1/4`, so the squared factor is `4`).

## Main results

* `Cslib.QueryComplexity.spectralSensitivity_le_approxDegree`:
  `λ(f) ≤ ((1 + 2 ε) / (1 - 2 ε)) · adeg_ε(f)` for `0 ≤ ε < 1/2`
  ([AaronsonBenDavidKothariRaoTal2021], Theorem 18 / §4.3).
* `Cslib.QueryComplexity.degree_le_approxDegree_sq`:
  `deg(f) ≤ ((1 + 2 ε) / (1 - 2 ε))² · adeg_ε(f)²` for `0 ≤ ε < 1/2`
  ([AaronsonBenDavidKothariRaoTal2021], Theorem 4).
* `Cslib.QueryComplexity.degree_le_four_mul_approxDegree_sq`:
  `deg(f) ≤ 4 · adeg_{1/6}(f)²`.
-/

public section

namespace Cslib.QueryComplexity

open scoped NNReal Matrix.Norms.L2Operator
open Cslib Cslib.BitString Finset Matrix

/-! ### M. Riesz's trigonometric interpolation identity -/

section RieszIdentity

/-- Sample angles `t_m = (2m + 1) π / (2D)` for `m ∈ {0, …, 2D - 1}`. -/
private noncomputable def rieszAngle (D : ℕ) (m : Fin (2 * D)) : ℝ :=
  ((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (D : ℝ))

/-- Primitive `(2D)`-th root of `-1` at sample angle `t_m`: `z_m = e^{i t_m}`. -/
private noncomputable def rieszRoot (D : ℕ) (m : Fin (2 * D)) : ℂ :=
  Complex.exp (Complex.I * (rieszAngle D m : ℂ))

/-- M. Riesz interpolation weights `w_m = (-1)^m / (4 D sin²(t_m / 2))`. -/
private noncomputable def rieszWeight (D : ℕ) (m : Fin (2 * D)) : ℝ :=
  (-1 : ℝ) ^ m.val / (4 * (D : ℝ) * Real.sin (rieszAngle D m / 2) ^ 2)

private theorem sin_rieszAngle_half_pos {D : ℕ} (hD : 1 ≤ D) (m : Fin (2 * D)) :
    0 < Real.sin (rieszAngle D m / 2) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hm : ((2 * m.val + 1 : ℕ) : ℝ) < 4 * (D : ℝ) := by
    exact_mod_cast (show 2 * m.val + 1 < 4 * D by omega)
  refine Real.sin_pos_of_pos_of_lt_pi (by unfold rieszAngle; positivity) ?_
  unfold rieszAngle
  rw [div_div, div_lt_iff₀ (by positivity)]
  calc ((2 * m.val + 1 : ℕ) : ℝ) * Real.pi < 4 * (D : ℝ) * Real.pi :=
        mul_lt_mul_of_pos_right hm Real.pi_pos
    _ = Real.pi * (2 * (D : ℝ) * 2) := by ring

private theorem rieszRoot_pow_D {D : ℕ} (hD : 1 ≤ D) (m : Fin (2 * D)) :
    rieszRoot D m ^ D = Complex.I * (-1 : ℂ) ^ m.val := by
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rieszRoot, ← Complex.exp_natCast_mul]
  have harg : (D : ℂ) * (Complex.I * (rieszAngle D m : ℂ)) =
      (m.val : ℂ) * ((Real.pi : ℂ) * Complex.I) + ((Real.pi : ℂ) / 2) * Complex.I := by
    unfold rieszAngle; push_cast; field_simp [hDne]
  rw [harg, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I, mul_comm]

private theorem rieszWeight_eq_double_sum {D : ℕ} (hD : 1 ≤ D) (m : Fin (2 * D)) :
    (rieszWeight D m : ℂ) =
      (-Complex.I / (2 * (D : ℂ))) *
        ∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D, rieszRoot D m ^ (a + b + 1) := by
  set θ := rieszAngle D m
  set z := rieszRoot D m
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin : (Real.sin (θ / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_rieszAngle_half_pos hD m).ne'
  have h2 : z = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) ^ 2 := by
    dsimp only [z]; rw [rieszRoot, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hhalf : z - 1 =
      2 * Complex.I * (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    have he : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
        (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hsc : (Real.sin (θ / 2) : ℂ) ^ 2 + (Real.cos (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
    rw [h2, he]
    linear_combination hsc - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  have hz1 : z ≠ 1 := sub_ne_zero.mp <| by
    rw [hhalf]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin)
      (Complex.exp_ne_zero _)
  have hsq_den : (z - 1) ^ 2 = -4 * (Real.sin (θ / 2) : ℂ) ^ 2 * z := by
    rw [hhalf, h2]
    linear_combination 4 * (Real.sin (θ / 2) : ℂ) ^ 2 *
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) ^ 2 * Complex.I_sq
  have hsq_num : (z ^ D - 1) ^ 2 = -2 * Complex.I * (-1 : ℂ) ^ m.val := by
    have hm2 : ((-1 : ℂ) ^ m.val) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [rieszRoot_pow_D hD m, sub_sq, mul_pow, Complex.I_sq, hm2]
    ring
  have hsum : ∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D, z ^ (a + b + 1) =
      z * (∑ a ∈ Finset.range D, z ^ a) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [pow_add, pow_add, pow_one]; ring
  rw [hsum, geom_sum_eq hz1, div_pow, hsq_num, hsq_den]
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  simp only [rieszWeight, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  change (-1 : ℂ) ^ m.val / (4 * (D : ℂ) * (Real.sin (θ / 2) : ℂ) ^ 2) = _
  field_simp [hDne, hsin, hz0]
  linear_combination Complex.I_sq

private theorem sum_rieszRoot_pow {D : ℕ} (hD : 1 ≤ D) {r : ℕ} (hr0 : 1 ≤ r) (hr : r < 4 * D) :
    ∑ m : Fin (2 * D), rieszRoot D m ^ r = if r = 2 * D then -(2 * (D : ℂ)) else 0 := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDneC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hr2
  · subst hr2
    have hterm (m : Fin (2 * D)) : rieszRoot D m ^ (2 * D) = -1 := by
      rw [mul_comm, pow_mul, rieszRoot_pow_D hD m, mul_pow, Complex.I_sq, ← pow_mul,
        mul_comm m.val 2, pow_mul, neg_one_sq, one_pow, mul_one]
    simp [hterm]
  · set ω : ℂ := Complex.exp (Complex.I * (r : ℂ) * ((Real.pi / (D : ℝ) : ℝ) : ℂ))
    have hterm (m : Fin (2 * D)) :
        rieszRoot D m ^ r =
          Complex.exp (Complex.I * (r : ℂ) * ((Real.pi / (2 * (D : ℝ)) : ℝ) : ℂ)) *
            ω ^ m.val := by
      rw [rieszRoot, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1; unfold rieszAngle; push_cast; field_simp [hDneC]; ring
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    have hω1 : ω ≠ 1 := by
      intro h1
      rw [show ω = Complex.exp ((((r : ℝ) * Real.pi / (D : ℝ) : ℝ) : ℂ) * Complex.I) by
        dsimp only [ω]; congr 1; push_cast; ring, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hre : (((r : ℝ) * Real.pi / (D : ℝ) : ℝ) : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
        mul_right_cancel₀ Complex.I_ne_zero (by rw [hk]; push_cast; ring)
      have hR : (r : ℝ) * Real.pi / (D : ℝ) = (k : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_inj.mp hre
      have hrk : (r : ℤ) = 2 * (D : ℤ) * k := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have : (r : ℝ) = 2 * (D : ℝ) * (k : ℝ) := by field_simp [hDne, hpi] at hR; linarith
        exact_mod_cast this
      have hk0 : 0 < k := by nlinarith
      have hk2 : k < 2 := by nlinarith
      have : k = 1 := by omega
      subst this; omega
    have hωpow : ω ^ (2 * D) = 1 := by
      rw [show ω ^ (2 * D) = Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I)) by
        dsimp only [ω]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; field_simp [hDneC]]
      exact Complex.exp_nat_mul_two_pi_mul_I r
    rw [geom_sum_eq hω1, hωpow, sub_self, zero_div, mul_zero]

/-- **M. Riesz's interpolation identity**: for `D ≥ 1` and every integer `k ∈ [-D, D]`,
`∑_{m < 2D} w_m e^{i k t_m} = i k`. -/
private theorem sum_rieszWeight_mul_exp {D : ℕ} (hD : 1 ≤ D) {k : ℤ}
    (hklo : -(D : ℤ) ≤ k) (hkhi : k ≤ D) :
    ∑ m : Fin (2 * D),
        (rieszWeight D m : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (rieszAngle D m : ℂ)) =
      Complex.I * (k : ℂ) := by
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat (j : ℕ) (hj : j ≤ D) :
      ∑ m : Fin (2 * D), (rieszWeight D m : ℂ) * rieszRoot D m ^ j = Complex.I * (j : ℂ) := by
    have hterm (m : Fin (2 * D)) :
        (rieszWeight D m : ℂ) * rieszRoot D m ^ j =
          (-Complex.I / (2 * (D : ℂ))) *
            ∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D, rieszRoot D m ^ (a + b + 1 + j) := by
      rw [rieszWeight_eq_double_sum hD m, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => (pow_add _ _ _).symm
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    have heval :
        (∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D,
            ∑ m : Fin (2 * D), rieszRoot D m ^ (a + b + 1 + j)) = -(2 * (D : ℂ)) * (j : ℂ) := by
      have hinner (a : ℕ) (ha : a ∈ Finset.range D) :
          (∑ b ∈ Finset.range D, ∑ m : Fin (2 * D), rieszRoot D m ^ (a + b + 1 + j)) =
            if D - j ≤ a then -(2 * (D : ℂ)) else 0 := by
        have haD : a < D := Finset.mem_range.mp ha
        trans ∑ b ∈ Finset.range D, if b = 2 * D - 1 - j - a then -(2 * (D : ℂ)) else 0
        · refine Finset.sum_congr rfl fun b hb => ?_
          have hbD : b < D := Finset.mem_range.mp hb
          rw [sum_rieszRoot_pow hD (by omega) (by omega)]
          exact if_congr (by omega) rfl rfl
        · rw [Finset.sum_ite_eq']
          exact if_congr (by simp only [Finset.mem_range]; omega) rfl rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hfilt : (Finset.range D).filter (fun a => D - j ≤ a) = Finset.Ico (D - j) D := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt, Nat.card_Ico, show D - (D - j) = j by omega]
    rw [heval]
    field_simp [hDne]
  have hpow (j : ℕ) (m : Fin (2 * D)) :
      Complex.exp (Complex.I * (j : ℂ) * (rieszAngle D m : ℂ)) = rieszRoot D m ^ j := by
    rw [rieszRoot, ← Complex.exp_natCast_mul]; congr 1; ring
  rcases le_or_gt 0 k with hk0 | hkneg
  · have hk : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk0).symm
    rw [hk]
    simpa only [Int.cast_natCast, hpow] using hnat k.toNat (by omega)
  · set j : ℕ := (-k).toNat
    have hk : k = -(j : ℤ) := by omega
    have hconj := congrArg (starRingEnd ℂ) (hnat j (by omega))
    simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast] at hconj
    rw [hk]
    have hterm (m : Fin (2 * D)) :
        Complex.exp (Complex.I * ((-(j : ℤ) : ℤ) : ℂ) * (rieszAngle D m : ℂ)) =
          starRingEnd ℂ (rieszRoot D m ^ j) := by
      rw [← hpow j m, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, map_natCast, Complex.conj_ofReal, Int.cast_neg,
        Int.cast_natCast]
      ring
    simp_rw [hterm]
    simpa only [Int.cast_neg, Int.cast_natCast, mul_neg, neg_mul] using hconj

private theorem sum_abs_rieszWeight {D : ℕ} (hD : 1 ≤ D) :
    ∑ m : Fin (2 * D), |rieszWeight D m| = (D : ℝ) := by
  have h := sum_rieszWeight_mul_exp hD (k := D) (by omega) le_rfl
  have hterm (m : Fin (2 * D)) :
      (rieszWeight D m : ℂ) * Complex.exp (Complex.I * ((D : ℤ) : ℂ) * (rieszAngle D m : ℂ)) =
        Complex.I * ((|rieszWeight D m| : ℝ) : ℂ) := by
    have hsin : 0 < 4 * (D : ℝ) * Real.sin (rieszAngle D m / 2) ^ 2 := by
      have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
      have := sin_rieszAngle_half_pos hD m; positivity
    have habs : |rieszWeight D m| = (-1 : ℝ) ^ m.val * rieszWeight D m := by
      rw [rieszWeight, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hsin,
        mul_div_assoc', ← sq, ← pow_mul, mul_comm m.val 2, pow_mul, neg_one_sq, one_pow]
    have hexp : Complex.exp (Complex.I * ((D : ℤ) : ℂ) * (rieszAngle D m : ℂ)) =
        Complex.I * (-1 : ℂ) ^ m.val := by
      rw [← rieszRoot_pow_D hD m, rieszRoot, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hexp, habs]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum] at h
  have hcancel : (∑ m : Fin (2 * D), ((|rieszWeight D m| : ℝ) : ℂ)) = (D : ℂ) :=
    mul_left_cancel₀ Complex.I_ne_zero (by simpa using h)
  simpa [Complex.re_sum] using congrArg Complex.re hcancel

end RieszIdentity

/-! ### Hypercube commutator bound `‖K P - P K‖ ≤ 2 D ‖p‖_∞` -/

section HypercubeCommutator

variable {n : ℕ}

/-- Coordinate support of a bit string as a finset. -/
private def toFinset (x : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun j => x j = true

private theorem toFinset_injective : Function.Injective (toFinset (n := n)) := fun x y h =>
  funext fun j => by simpa [toFinset] using Finset.ext_iff.mp h j

/-- Normalized Walsh–Hadamard unitary matrix `H_{x, y} = 2^{-n/2} χ_{supp(y)}(x)`. -/
private noncomputable def walshMat (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  fun x y => (√((2 : ℝ) ^ n) : ℂ)⁻¹ * (chi ℝ (toFinset y) x : ℂ)

/-- Hypercube adjacency matrix `K_{x, y} = ∑_j 1_{y = x^{⊕ j}}`. -/
private def cubeAdjMat (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  fun x y => ∑ j : Fin n, if y = Function.update x j (!x j) then 1 else 0

/-- Diagonal Hamming-weight phase unitary `U(θ) = diag(e^{i |supp(y)| θ})`. -/
private noncomputable def phaseDiag (n : ℕ) (θ : ℝ) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun y => Complex.exp (Complex.I * ((toFinset y).card : ℂ) * (θ : ℂ))

private theorem walshMat_conj_diagonal (p : BitString n → ℝ) (y z : BitString n) :
    ((walshMat n)ᴴ * Matrix.diagonal (fun x => (p x : ℂ)) * walshMat n) y z =
      (fourierCoeff p (symmDiff (toFinset y) (toFinset z)) : ℂ) := by
  have hsq : (√((2 : ℝ) ^ n) : ℂ) ^ 2 = (2 : ℂ) ^ n := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
  have hfc := fourierCoeff_eq_sum p (symmDiff (toFinset y) (toFinset z))
  simp only [Fintype.card_fin] at hfc
  rw [Matrix.mul_assoc, Matrix.mul_apply, hfc]
  simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply, walshMat, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, ← chi_mul_chi, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hsq, div_eq_mul_inv, ← inv_pow]
  ring

private theorem walshMat_conjTranspose_mul (n : ℕ) : (walshMat n)ᴴ * walshMat n = 1 := by
  ext y z
  have h := walshMat_conj_diagonal (fun _ : BitString n => (1 : ℝ)) y z
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, fourierCoeff_const,
    ← bot_eq_empty, symmDiff_eq_bot, toFinset_injective.eq_iff, Matrix.one_apply] at h ⊢
  split_ifs at h ⊢ <;> simpa using h

private theorem walshMat_mem_unitary (n : ℕ) :
    walshMat n ∈ unitary (Matrix (BitString n) (BitString n) ℂ) :=
  ⟨walshMat_conjTranspose_mul n,
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (walshMat_conjTranspose_mul n)⟩

private theorem phaseDiag_mem_unitary (n : ℕ) (θ : ℝ) :
    phaseDiag n θ ∈ unitary (Matrix (BitString n) (BitString n) ℂ) := by
  have hmul : (phaseDiag n θ)ᴴ * phaseDiag n θ = 1 := by
    ext y z
    by_cases hyz : y = z
    · subst hyz
      simp only [phaseDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
        ← Complex.exp_conj, ← Complex.exp_add]
      simp [Complex.conj_I]
    · simp [phaseDiag, Matrix.diagonal_conjTranspose, hyz]
  exact ⟨hmul, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hmul⟩

private theorem norm_conj_of_mem_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ unitary (Matrix α α ℂ)) (A : Matrix α α ℂ) :
    ‖Uᴴ * A * U‖ = ‖A‖ := by
  let u : unitary (Matrix α α ℂ) := ⟨U, hU⟩
  change ‖((star u : unitary _) : Matrix α α ℂ) * A * (u : Matrix α α ℂ)‖ = ‖A‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

private theorem walshMat_conj_cubeAdjMat (n : ℕ) :
    (walshMat n)ᴴ * cubeAdjMat n * walshMat n =
      Matrix.diagonal fun y : BitString n => (n : ℂ) - 2 * ((toFinset y).card : ℂ) := by
  have hmul : cubeAdjMat n * walshMat n =
      walshMat n * Matrix.diagonal fun y => (n : ℂ) - 2 * ((toFinset y).card : ℂ) := by
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [cubeAdjMat, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, walshMat, ← Finset.mul_sum]
    set S := toFinset y
    have hflip (j : Fin n) :
        chi ℝ S (Function.update x j (!x j)) = (if j ∈ S then (-1 : ℝ) else 1) * chi ℝ S x := by
      by_cases hj : j ∈ S
      · have hnot : (-1 : ℝ) ^ (!x j).toNat = -((-1 : ℝ) ^ (x j).toNat) := by
          cases x j <;> norm_num
        have hxe : chi ℝ S x = (-1 : ℝ) ^ (x j).toNat * chi ℝ (S.erase j) x := by
          rw [chi, ← Finset.mul_prod_erase S _ hj, ← chi]
        rw [chi_update_of_mem hj, hnot, hxe]; simp [hj]
      · simp [hj, chi_update_of_notMem hj]
    have hsum_sign : (∑ j : Fin n, if j ∈ S then (-1 : ℝ) else 1) = (n : ℝ) - 2 * (S.card : ℝ) := by
      have hrew (j : Fin n) : (if j ∈ S then (-1 : ℝ) else 1) = 1 - if j ∈ S then 2 else 0 := by
        split_ifs <;> ring
      simp [hrew, Finset.sum_sub_distrib, Finset.sum_ite_mem, mul_comm]
    simp_rw [hflip, Complex.ofReal_mul, ← Finset.sum_mul]
    have hsumC : (∑ j : Fin n, ((if j ∈ S then (-1 : ℝ) else 1 : ℝ) : ℂ)) =
        (n : ℂ) - 2 * (S.card : ℂ) := by exact_mod_cast hsum_sign
    rw [hsumC]; ring
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, walshMat_conjTranspose_mul, Matrix.one_mul]

/-- **Hypercube commutator operator-norm bound**: for any real polynomial `p` of degree at most
`D ≥ 1` bounded by `M`, `‖K P - P K‖ ≤ 2 D M`. -/
private theorem norm_cubeAdjMat_comm_le {p : BitString n → ℝ} {D : ℕ} (hD : 1 ≤ D)
    (hp : p ∈ lowDegree ℝ (Fin n) D) {M : ℝ} (hM : 0 ≤ M) (hpM : ∀ x, |p x| ≤ M) :
    ‖cubeAdjMat n * Matrix.diagonal (fun x => (p x : ℂ)) -
      Matrix.diagonal (fun x => (p x : ℂ)) * cubeAdjMat n‖ ≤ 2 * (D : ℝ) * M := by
  set H := walshMat n
  set P : Matrix (BitString n) (BitString n) ℂ := Matrix.diagonal fun x => (p x : ℂ)
  set Phat := Hᴴ * P * H
  set Λ := Hᴴ * cubeAdjMat n * H
  have hH_unit := walshMat_mem_unitary n
  have hH_mul : H * Hᴴ = 1 := hH_unit.2
  have hcomm_conj : Hᴴ * (cubeAdjMat n * P - P * cubeAdjMat n) * H = Λ * Phat - Phat * Λ := by
    simp only [Λ, Phat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc H, hH_mul, Matrix.one_mul]
  have hriesz : (Complex.I / 2) • (Λ * Phat - Phat * Λ) =
      ∑ m : Fin (2 * D), (rieszWeight D m : ℂ) •
        ((phaseDiag n (rieszAngle D m))ᴴ * Phat * phaseDiag n (rieszAngle D m)) := by
    ext y z
    set A := toFinset y
    set B := toFinset z
    set k : ℤ := (B.card : ℤ) - (A.card : ℤ)
    have hlhs : ((Complex.I / 2) • (Λ * Phat - Phat * Λ)) y z =
        Complex.I * (k : ℂ) * Phat y z := by
      simp only [Λ, H, walshMat_conj_cubeAdjMat, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul, A, B, k]
      push_cast; ring
    have hrhs : (∑ m : Fin (2 * D), (rieszWeight D m : ℂ) •
        ((phaseDiag n (rieszAngle D m))ᴴ * Phat * phaseDiag n (rieszAngle D m))) y z =
        (∑ m : Fin (2 * D), (rieszWeight D m : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (rieszAngle D m : ℂ))) * Phat y z := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, phaseDiag,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply,
        Complex.star_def, ← Complex.exp_conj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hexp :
          Complex.exp (starRingEnd ℂ (Complex.I * (A.card : ℂ) * (rieszAngle D m : ℂ))) *
            Complex.exp (Complex.I * (B.card : ℂ) * (rieszAngle D m : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (rieszAngle D m : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [map_mul, Complex.conj_I, map_natCast, Complex.conj_ofReal, k]
        push_cast; ring
      linear_combination (rieszWeight D m : ℂ) * Phat y z * hexp
    rw [hlhs, hrhs]
    by_cases hS : (symmDiff A B).card ≤ D
    · have hcard_le (X Y : Finset (Fin n)) : X.card ≤ Y.card + (symmDiff X Y).card :=
        (Finset.card_le_card fun i hi => by
          simp only [Finset.mem_union, Finset.mem_symmDiff]; tauto).trans
          (Finset.card_union_le _ _)
      have hAB := hcard_le A B
      have hBA : B.card ≤ A.card + (symmDiff A B).card := by
        simpa only [symmDiff_comm] using hcard_le B A
      rw [sum_rieszWeight_mul_exp hD (by omega) (by omega)]
    · have h0 : Phat y z = 0 := by
        dsimp only [Phat, H, P]
        rw [walshMat_conj_diagonal, fourierCoeff_eq_zero_of_mem_lowDegree hp (not_le.mp hS),
          Complex.ofReal_zero]
      simp [h0]
  have hPhat_le : ‖Phat‖ ≤ M := by
    rw [show ‖Phat‖ = ‖P‖ from norm_conj_of_mem_unitary hH_unit P, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hM).mpr fun x => by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hpM x
  have hnorm_lhs : ‖(Complex.I / 2) • (Λ * Phat - Phat * Λ)‖ =
      (1 / 2 : ℝ) * ‖cubeAdjMat n * P - P * cubeAdjMat n‖ := by
    rw [← hcomm_conj, norm_smul, norm_div, Complex.norm_I, Complex.norm_ofNat,
      norm_conj_of_mem_unitary hH_unit]
  have hbound : (1 / 2 : ℝ) * ‖cubeAdjMat n * P - P * cubeAdjMat n‖ ≤ (D : ℝ) * M := by
    rw [← hnorm_lhs, hriesz]
    calc ‖∑ m : Fin (2 * D), (rieszWeight D m : ℂ) •
            ((phaseDiag n (rieszAngle D m))ᴴ * Phat * phaseDiag n (rieszAngle D m))‖
        ≤ ∑ m : Fin (2 * D), ‖(rieszWeight D m : ℂ) •
            ((phaseDiag n (rieszAngle D m))ᴴ * Phat * phaseDiag n (rieszAngle D m))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m : Fin (2 * D), |rieszWeight D m| * M := Finset.sum_le_sum fun m _ => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            norm_conj_of_mem_unitary (phaseDiag_mem_unitary n _) Phat]
          exact mul_le_mul_of_nonneg_left hPhat_le (abs_nonneg _)
      _ = (∑ m : Fin (2 * D), |rieszWeight D m|) * M := (Finset.sum_mul _ _ _).symm
      _ = (D : ℝ) * M := by rw [sum_abs_rieszWeight hD]
  linarith

/-- **Hypercube commutator bilinear bound**: for any real polynomial `p` of degree at most `D`
bounded by `M`, `|⟨u, (K P - P K) v⟩| ≤ 2 D M ‖u‖₂ ‖v‖₂`. -/
private theorem abs_bilinear_commutator_le {p : BitString n → ℝ} {D : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) {M : ℝ} (hM : 0 ≤ M) (hpM : ∀ x, |p x| ≤ M)
    (u v : BitString n → ℝ) :
    |∑ x : BitString n, ∑ j : Fin n, u x * v (Function.update x j (!x j)) *
        (p (Function.update x j (!x j)) - p x)| ≤
      2 * (D : ℝ) * M * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hconst (x y : BitString n) : p x = p y := by
      rw [← sum_fourierCoeff_mul_chi p x, ← sum_fourierCoeff_mul_chi p y]
      refine Finset.sum_congr rfl fun S _ => ?_
      rcases Finset.eq_empty_or_nonempty S with rfl | hne
      · simp
      · simp [fourierCoeff_eq_zero_of_mem_lowDegree hp (Finset.card_pos.mpr hne)]
    have h0 (x : BitString n) (j : Fin n) : p (Function.update x j (!x j)) - p x = 0 :=
      sub_eq_zero.mpr (hconst _ _)
    simp only [h0, mul_zero, Finset.sum_const_zero, abs_zero]
    positivity
  · let P : Matrix (BitString n) (BitString n) ℂ := Matrix.diagonal fun x => (p x : ℂ)
    let A : Matrix (BitString n) (BitString n) ℂ := cubeAdjMat n * P - P * cubeAdjMat n
    let uE : EuclideanSpace ℂ (BitString n) := WithLp.toLp 2 fun x => (u x : ℂ)
    let vE : EuclideanSpace ℂ (BitString n) := WithLp.toLp 2 fun y => (v y : ℂ)
    have hnorm_vec (z : BitString n → ℝ) :
        ‖(WithLp.toLp 2 fun x => (z x : ℂ) : EuclideanSpace ℂ (BitString n))‖ =
          √(∑ x, z x ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [Complex.norm_real, Real.norm_eq_abs]
    have hinner :
        inner ℂ uE (Matrix.toEuclideanCLM (𝕜 := ℂ) A vE) =
          ((∑ x : BitString n, ∑ j : Fin n, u x * v (Function.update x j (!x j)) *
            (p (Function.update x j (!x j)) - p x) : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hmul (x : BitString n) :
          (Matrix.toEuclideanCLM (𝕜 := ℂ) A vE).ofLp x = ∑ y, A x y * (v y : ℂ) := rfl
      simp only [dotProduct, hmul, uE, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        A, P, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, cubeAdjMat,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    calc |∑ x : BitString n, ∑ j : Fin n, u x * v (Function.update x j (!x j)) *
            (p (Function.update x j (!x j)) - p x)|
        = ‖inner ℂ uE (Matrix.toEuclideanCLM (𝕜 := ℂ) A vE)‖ := by
            rw [hinner, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖uE‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A vE‖ := norm_inner_le_norm _ _
      _ ≤ ‖uE‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖vE‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖A‖ * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2) := by
            rw [hnorm_vec u, hnorm_vec v]
            change _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * _ * _
            ring
      _ ≤ 2 * (D : ℝ) * M * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2) := by
            gcongr
            exact norm_cubeAdjMat_comm_le hD hp hM hpM

/-- Spectral sensitivity is bounded linearly by approximate degree: for any Boolean function
`f : BooleanFunction n` and error budget `ε : ℝ≥0` with `(ε : ℝ) < 1 / 2`,
`λ(f) ≤ ((1 + 2 ε) / (1 - 2 ε)) · adeg_ε(f)`. -/
theorem spectralSensitivity_le_approxDegree {n : ℕ} (f : BooleanFunction n)
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    BitString.spectralSensitivity f ≤
      ((1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ))) *
        (Cslib.QueryComplexity.approxDegree ε f : ℝ) := by
  set D := Cslib.QueryComplexity.approxDegree ε f
  set δ : ℝ := 2 * (ε : ℝ)
  have h1e : 0 < 1 - δ := by simp only [δ]; linarith
  have hK : 0 ≤ ((1 + δ) / (1 - δ)) * (D : ℝ) := by positivity
  obtain ⟨p₀, hp₀, hp₀f⟩ :=
    Cslib.QueryComplexity.exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  let p : BitString n → ℝ := fun x => 1 - 2 * p₀ x
  have hp : p ∈ lowDegree ℝ (Fin n) D :=
    Submodule.sub_mem _ (const_mem_lowDegree D 1) (Submodule.smul_mem _ (2 : ℝ) hp₀)
  have hpf (x : BitString n) : |signVal (f x) - p x| ≤ δ := by
    have hrew : signVal (f x) - p x = 2 * (p₀ x - bitVal ℝ (f x)) := by
      rw [signVal_eq_one_sub_two_mul_bitVal]; simp only [p]; ring
    rw [hrew, abs_mul, abs_of_pos two_pos]
    linarith [hp₀f x]
  have hpM (x : BitString n) : |p x| ≤ 1 + δ := by
    have := abs_sub_abs_le_abs_sub (p x) (signVal (f x))
    rw [abs_signVal, abs_sub_comm (p x)] at this
    linarith [hpf x]
  refine BitString.spectralSensitivity_le_of_forall_sum_le hK fun u w hu0 hw0 hu1 hw1 => ?_
  let fiber (z : BitString n → ℝ) (b : Bool) (x : BitString n) : ℝ := if f x = b then z x else 0
  have hfiber_sum (z : BitString n → ℝ) (hz : ∑ x, z x ^ 2 = 1) :
      (∑ x, fiber z false x ^ 2) + (∑ x, fiber z true x ^ 2) = 1 := by
    rw [← Finset.sum_add_distrib, ← hz]
    exact Finset.sum_congr rfl fun x _ => by cases h : f x <;> simp [fiber, h]
  have hcross (a b : BitString n → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      ∑ x, ∑ j ∈ BitString.sensitiveCoords f x,
          fiber a false x * fiber b true (Function.update x j (!x j)) ≤
        ((1 + δ) / (1 - δ)) * (D : ℝ) *
          √(∑ x, fiber a false x ^ 2) * √(∑ y, fiber b true y ^ 2) := by
    have hlow :
        2 * (1 - δ) * (∑ x, ∑ j ∈ BitString.sensitiveCoords f x,
            fiber a false x * fiber b true (Function.update x j (!x j))) ≤
          -(∑ x : BitString n, ∑ j : Fin n,
            fiber a false x * fiber b true (Function.update x j (!x j)) *
              (p (Function.update x j (!x j)) - p x)) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, BitString.sensitiveCoords, Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hfx : f x = false
      · by_cases hfy : f (Function.update x j (!x j)) = true
        · have hsens : BitString.IsSensitiveCoord f x j := by
            simp [BitString.IsSensitiveCoord, hfx, hfy]
          have hgap : 2 * (1 - δ) ≤ -(p (Function.update x j (!x j)) - p x) := by
            have h1 := (abs_le.mp (hpf x)).2
            have h2 := (abs_le.mp (hpf (Function.update x j (!x j)))).1
            simp only [hfx, hfy, signVal_false, signVal_true] at h1 h2
            linarith
          simp only [hsens, ↓reduceIte, fiber, hfx, hfy]
          rw [mul_comm (2 * (1 - δ)), ← mul_neg]
          exact mul_le_mul_of_nonneg_left hgap (mul_nonneg (ha x) (hb _))
        · simp [fiber, hfy]
      · simp [fiber, hfx]
    have hbound := hlow.trans ((neg_le_abs _).trans
      (abs_bilinear_commutator_le hp (by positivity) hpM (fiber a false) (fiber b true)))
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 2 * (1 - δ))
    calc 2 * (1 - δ) * _ ≤ _ := hbound
      _ = _ := by field_simp [h1e.ne']
  have hsplit :
      (∑ x, ∑ j ∈ BitString.sensitiveCoords f x, u x * w (Function.update x j (!x j))) =
      (∑ x, ∑ j ∈ BitString.sensitiveCoords f x,
        fiber u false x * fiber w true (Function.update x j (!x j))) +
      (∑ x, ∑ j ∈ BitString.sensitiveCoords f x,
        fiber w false x * fiber u true (Function.update x j (!x j))) := by
    have hsym := BitString.sum_sum_sensitiveCoords_update f
      (fun j y => fiber w false y * fiber u true (Function.update y j (!y j)))
    simp only [Function.update_self, Bool.not_not, Function.update_idem,
      Function.update_eq_self] at hsym
    rw [← hsym, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsens : f (Function.update x j (!x j)) ≠ f x := BitString.mem_sensitiveCoords.mp hj
    cases hfx : f x <;> cases hfy : f (Function.update x j (!x j)) <;>
      simp [fiber, hfx, hfy, mul_comm] at hsens ⊢
  have ham (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * √a * √b ≤ a + b := by
    simpa [Real.sq_sqrt ha, Real.sq_sqrt hb] using two_mul_le_add_sq (√a) (√b)
  have hnn (z : BitString n → ℝ) (b : Bool) : 0 ≤ ∑ x, fiber z b x ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs :
      √(∑ x, fiber u false x ^ 2) * √(∑ y, fiber w true y ^ 2) +
      √(∑ x, fiber w false x ^ 2) * √(∑ y, fiber u true y ^ 2) ≤ 1 := by
    linarith [hfiber_sum u hu1, hfiber_sum w hw1,
      ham _ _ (hnn u false) (hnn w true), ham _ _ (hnn w false) (hnn u true)]
  rw [hsplit]
  have h12 := add_le_add (hcross u w hu0 hw0) (hcross w u hw0 hu0)
  have h3 := mul_le_mul_of_nonneg_left hcs hK
  linarith

/-- Quadratic upper bound on exact degree in terms of approximate degree: for any Boolean function
`f : BooleanFunction n` and error budget `ε : ℝ≥0` with `(ε : ℝ) < 1 / 2`,
`deg(f) ≤ ((1 + 2 ε) / (1 - 2 ε))² · adeg_ε(f)²`. -/
theorem degree_le_approxDegree_sq {n : ℕ} (f : BooleanFunction n)
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    (Cslib.QueryComplexity.degree f : ℝ) ≤
      ((1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ))) ^ 2 *
        (Cslib.QueryComplexity.approxDegree ε f : ℝ) ^ 2 := by
  have h1 := Cslib.QueryComplexity.degree_le_spectralSensitivity_sq f
  have h2 := spectralSensitivity_le_approxDegree f hε
  calc (Cslib.QueryComplexity.degree f : ℝ)
      ≤ BitString.spectralSensitivity f ^ 2 := h1
    _ ≤ (((1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ))) *
          (Cslib.QueryComplexity.approxDegree ε f : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (BitString.spectralSensitivity_nonneg f) h2 2
    _ = ((1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ))) ^ 2 *
          (Cslib.QueryComplexity.approxDegree ε f : ℝ) ^ 2 := by ring

/-- Concrete constant-error specialization: for every Boolean function `f : BooleanFunction n`,
`deg(f) ≤ 4 · adeg_{1/6}(f)²` (corresponding to `η = 2ε / (1 + 2ε) = 1/4` in the normalized
signed convention of [AaronsonBenDavidKothariRaoTal2021], §4.3). -/
theorem degree_le_four_mul_approxDegree_sq {n : ℕ} (f : BooleanFunction n) :
    Cslib.QueryComplexity.degree f ≤
      4 * Cslib.QueryComplexity.approxDegree (1 / 6 : ℝ≥0) f ^ 2 := by
  have h := degree_le_approxDegree_sq f (ε := (1 / 6 : ℝ≥0)) (by norm_num)
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  have hreal : (Cslib.QueryComplexity.degree f : ℝ) ≤
      4 * (Cslib.QueryComplexity.approxDegree (1 / 6 : ℝ≥0) f : ℝ) ^ 2 := by linarith
  exact_mod_cast hreal

end HypercubeCommutator

end Cslib.QueryComplexity
