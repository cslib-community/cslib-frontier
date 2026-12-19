/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.AdditiveEnergy
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.U3Inverse
public import CslibFrontier.Foundations.Quantum.StabilizerCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Basis.Defs

import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Implicit Quadratic Goldreich–Levin Engine over `𝔽₂ⁿ` (TR26-360 §5 & Appendix C)

This module formalizes the complete mathematical engine behind Section 5 and Appendix C of
Castro-Silva, Golovnev, Gur, and Wolf (*A Quadratic Bogolyubov Theorem and Quantum Worst-Case to
Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000), reusing `Cslib.Quantum` (`PauliVec`,
`pauliSymp`, `yCount`, `sympOrth`, `finrank_sympOrth_add_finrank`), `Cslib.Fourier` (`mulDeriv`,
`fourierCoeff`, `zmodPiChar`), and Layer A's `Cslib.BooleanAnalysis.QuadraticBogolyubov`
(`zmod2SignC`, `quarterPhase`, `extend_quad_corr_from_coset`, `robust_linear_bogolyubov`,
`fourSumCount`, `annihilatorSubmodule`) and `Cslib.BitString.orthogonal`:

1. **Weyl operators, eigenspace projectors, and Uncertainty Principle (§5.1, §5.3):**
   `weylOp`, `weylProj`, `uncertainty_principle` (Lemma 5.2).
2. **Characteristic, convoluted, and weak sampling distributions (§5.1–5.2):**
   `charDist`, `convDist`, `weakFourierDist`, `weakConvDist`, `weakFourierDist_spec`,
   `weakConvDist_spec` (Lemma 5.4 / `lem:weakprep`).
3. **Stabilizer states, Lagrangian bias, and `RandomProjection` (§5.3 & Appendix C):**
   `IsLagrangian`, `finrank_of_isLagrangian`, `IsStabilizerState`, `IsApproxLocalMaximizer`,
   `RobustlyGenerates`, `strictHalfSpec_subset_lagrangian` (Eq. `eq:subset_Lagrangian`),
   `convDist_specSet_sdiff_sympOrth_gt` (Eq. `eq:nonlag_bound`),
   `weylProj_energy_boost` & `weylProj_preserves_localMaximizer` (Lemma C.1 / `lem:boost`),
   and `randomProjection_stopping_prob_ge` (Lemma 5.5 / `lem:randomproj`).
4. **Lagrangian oracle Steps 1–4 (§5.4):**
   `goodDerivSet` (`A(t)`), `approxGoodDerivSet` (`A_S(t)`),
   `card_goodDerivSet_ge` (`lem:Atbound`), `expect_card_goodDerivSet_sdiff_le` (`lem:Atregular`),
   `noisy_gl_step3_subspace` (`lem:step3`, consuming Layer A's `robust_linear_bogolyubov`),
   and `basis_completion_proper_subspace` (`lem:step4`).
5. **Non-classical quadratic integration (`symBilinIntegrate`,
   `mulDeriv_mulDeriv_symBilinIntegrate`, Lemma 5.8 / `lem:integration`):**
   explicit basis-extension formula
   `ψ₀(x) = (-1)^{∑_{i<j} c_{i,j} x'_i x'_j} * quarterPhase (x · M x)`
   satisfying `Δ_u Δ_v ψ₀(x) = (-1)^{u · M v}` on `W`.
6. **Stabilizer-to-quadratic conversion and algebraic ascent bound
   (`stabilizer_to_classical_quad_corr`, `local_maximizer_ascent_quad_approx`,
   Lemma 5.10 / `lem:quad-query` & §5.7 algebraic ascent bound for Theorem 5.1 / `thm:QGL`).

## References

* D. Castro-Silva, A. Golovnev, T. Gur, and J. Wolf, *A Quadratic Bogolyubov Theorem and Quantum
  Worst-Case to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000 (Dec 2026), §5 &
  Appendix C.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Complexity.Quantum.WorstToAverage

open Finset Module
open Cslib.Quantum Cslib.Fourier
open Cslib.BooleanAnalysis.DicksonBent Cslib.BooleanAnalysis.QuadraticBogolyubov
open scoped BigOperators ComplexConjugate

/-! ### Part 1: Inner product, `L²` norm, Weyl operators, and Uncertainty Principle -/

/-- Normalized `L²` inner product `⟨f, g⟩ = 𝔼_{x ∈ 𝔽₂ⁿ} f(x) conj(g(x))`. -/
noncomputable def innerF2 {n : ℕ} (f g : (Fin n → ZMod 2) → ℂ) : ℂ :=
  𝔼 x : Fin n → ZMod 2, f x * conj (g x)

/-- Normalized squared `L²` norm `‖g‖₂² = 𝔼_{x ∈ 𝔽₂ⁿ} ‖g(x)‖²`. -/
noncomputable def l2Sq {n : ℕ} (g : (Fin n → ZMod 2) → ℂ) : ℝ :=
  𝔼 x : Fin n → ZMod 2, ‖g x‖ ^ 2

/-- Nonnegativity of `l2Sq`. -/
theorem l2Sq_nonneg {n : ℕ} (g : (Fin n → ZMod 2) → ℂ) : 0 ≤ l2Sq g := by
  exact Finset.expect_nonneg fun _ _ => sq_nonneg _

scoped grind_pattern l2Sq_nonneg => l2Sq g

/-- `l2Sq g ≤ 1` for every 1-bounded function `g`. -/
private theorem l2Sq_le_one {n : ℕ} {g : (Fin n → ZMod 2) → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    l2Sq g ≤ 1 := by
  unfold l2Sq
  refine (Finset.expect_le_expect fun x _ => ?_).trans_eq
    (Finset.expect_const Finset.univ_nonempty (1 : ℝ))
  simpa using pow_le_pow_left₀ (norm_nonneg _) (hg x) 2

/-- `innerF2 g g = ((l2Sq g : ℝ) : ℂ)`. -/
@[simp, scoped grind =]
theorem innerF2_self {n : ℕ} (g : (Fin n → ZMod 2) → ℂ) :
    innerF2 g g = ((l2Sq g : ℝ) : ℂ) := by
  unfold innerF2 l2Sq
  simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]
  congr 1
  refine Finset.sum_congr rfl fun x _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Conjugate symmetry of `innerF2`. -/
@[simp, scoped grind =]
theorem innerF2_conj {n : ℕ} (f g : (Fin n → ZMod 2) → ℂ) :
    conj (innerF2 f g) = innerF2 g f := by
  unfold innerF2
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul, Complex.conj_conj,
    map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Linearity of `innerF2` in the first argument under scalar multiplication. -/
private theorem innerF2_smul_left {n : ℕ} (c : ℂ) (f g : (Fin n → ZMod 2) → ℂ) :
    innerF2 (fun x => c * f x) g = c * innerF2 f g := by
  unfold innerF2
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun _ _ => by ring

/-- Conjugate-linearity of `innerF2` in the second argument under scalar multiplication. -/
private theorem innerF2_smul_right {n : ℕ} (c : ℂ) (f g : (Fin n → ZMod 2) → ℂ) :
    innerF2 f (fun x => c * g x) = conj c * innerF2 f g := by
  unfold innerF2
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun _ _ => by rw [map_mul]; ring

/-- Additivity of `innerF2` in the first argument. -/
private theorem innerF2_add_left {n : ℕ} (f₁ f₂ g : (Fin n → ZMod 2) → ℂ) :
    innerF2 (fun x => f₁ x + f₂ x) g = innerF2 f₁ g + innerF2 f₂ g := by
  unfold innerF2
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun _ _ => by ring

/-- Additivity of `innerF2` in the second argument. -/
private theorem innerF2_add_right {n : ℕ} (f g₁ g₂ : (Fin n → ZMod 2) → ℂ) :
    innerF2 f (fun x => g₁ x + g₂ x) = innerF2 f g₁ + innerF2 f g₂ := by
  unfold innerF2
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun _ _ => by rw [map_add]; ring

/-- Cauchy–Schwarz inequality for `innerF2`: `‖innerF2 f g‖ ^ 2 ≤ l2Sq f * l2Sq g`. -/
private theorem norm_sq_innerF2_le {n : ℕ} (f g : (Fin n → ZMod 2) → ℂ) :
    ‖innerF2 f g‖ ^ 2 ≤ l2Sq f * l2Sq g := by
  have h1 : ‖innerF2 f g‖ ≤ 𝔼 x : Fin n → ZMod 2, ‖f x‖ * ‖g x‖ := by
    unfold innerF2
    refine (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun x _ => ?_)
    rw [norm_mul, RCLike.norm_conj]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → ZMod 2))
    (fun x => ‖f x‖) (fun x => ‖g x‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  unfold l2Sq
  simp only [Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hcard : ((Fintype.card (Fin n → ZMod 2) : ℝ)) ^ 2 =
      (Fintype.card (Fin n → ZMod 2) : ℝ) * (Fintype.card (Fin n → ZMod 2) : ℝ) := sq _
  nlinarith

/-- Parity identity connecting `dotProduct a b` to `Cslib.Quantum.yCount (a, b)`. -/
private theorem zmod2SignC_dotProduct_eq_neg_one_pow_yCount {n : ℕ} (a b : Fin n → ZMod 2) :
    zmod2SignC (dotProduct a b) = (-1 : ℂ) ^ yCount (a, b) := by
  unfold dotProduct yCount
  rw [zmod2SignC_sum]
  have hterm : ∀ i : Fin n,
      zmod2SignC (a i * b i) = if a i = 1 ∧ b i = 1 then (-1 : ℂ) else 1 := fun i => by
    rcases ZMod.eq_zero_or_one (a i) with ha | ha <;>
      rcases ZMod.eq_zero_or_one (b i) with hb | hb <;>
      simp [ha, hb]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- **Weyl operator** `W(a, b) g(x) = (-i)^|a ∘ b| (-1)^{b · x} g(x + a)` (TR26-360 §5.3),
using `Cslib.Quantum.yCount` for `|a ∘ b|`. -/
noncomputable def weylOp {n : ℕ} (u : PauliVec n) (g : (Fin n → ZMod 2) → ℂ)
    (x : Fin n → ZMod 2) : ℂ :=
  let (a, b) := u
  (-Complex.I) ^ yCount (a, b) * zmod2SignC (dotProduct b x) * g (x + a)

/-- `weylOp u` is an involution: `W(u) (W(u) g) = g`. -/
@[local simp]
private theorem weylOp_involutive {n : ℕ} (u : PauliVec n) (g : (Fin n → ZMod 2) → ℂ) :
    weylOp u (weylOp u g) = g := by
  obtain ⟨a, b⟩ := u
  ext x
  simp only [weylOp]
  have hxa : x + a + a = x := by
    ext i; simp only [Pi.add_apply]; linear_combination CharTwo.add_self_eq_zero (a i)
  rw [hxa, dotProduct_add, zmod2SignC_add, dotProduct_comm b a,
    zmod2SignC_dotProduct_eq_neg_one_pow_yCount a b]
  have hphase : (-Complex.I) ^ yCount (a, b) * (-Complex.I) ^ yCount (a, b) *
      (-1 : ℂ) ^ yCount (a, b) = 1 := by
    rw [← mul_pow, ← mul_pow]
    have h1 : (-Complex.I) * (-Complex.I) * (-1 : ℂ) = 1 := by
      simp [Complex.I_mul_I]
    rw [h1, one_pow]
  have hsq : zmod2SignC (dotProduct b x) * zmod2SignC (dotProduct b x) = 1 := by
    simpa [sq] using zmod2SignC_sq (dotProduct b x)
  calc (-Complex.I) ^ yCount (a, b) * zmod2SignC (dotProduct b x) *
        ((-Complex.I) ^ yCount (a, b) *
          (zmod2SignC (dotProduct b x) * (-1 : ℂ) ^ yCount (a, b)) * g x)
      = ((-Complex.I) ^ yCount (a, b) * (-Complex.I) ^ yCount (a, b) * (-1 : ℂ) ^ yCount (a, b)) *
        (zmod2SignC (dotProduct b x) * zmod2SignC (dotProduct b x)) * g x := by ring
    _ = g x := by rw [hphase, hsq, one_mul, one_mul]

/-- `weylOp u` is self-adjoint with respect to `innerF2`. -/
private theorem weylOp_selfAdjoint {n : ℕ} (u : PauliVec n) (f g : (Fin n → ZMod 2) → ℂ) :
    innerF2 f (weylOp u g) = innerF2 (weylOp u f) g := by
  obtain ⟨a, b⟩ := u
  unfold innerF2 weylOp
  refine (Fintype.expect_equiv (Equiv.addRight a) _ _ fun x => ?_).symm
  simp only [Equiv.coe_addRight, map_mul, map_pow, map_neg, Complex.conj_I, neg_neg,
    zmod2SignC_conj, dotProduct_add, zmod2SignC_add]
  have hxa : x + a + a = x := by
    ext i; simp only [Pi.add_apply]; linear_combination CharTwo.add_self_eq_zero (a i)
  rw [hxa, dotProduct_comm b a, zmod2SignC_dotProduct_eq_neg_one_pow_yCount a b]
  have hI : Complex.I ^ yCount (a, b) * (-1 : ℂ) ^ yCount (a, b) =
      (-Complex.I) ^ yCount (a, b) := by
    rw [← mul_pow]; congr 1; ring
  calc (-Complex.I) ^ yCount (a, b) * zmod2SignC (dotProduct b x) * f (x + a) * conj (g x)
      = (Complex.I ^ yCount (a, b) * (-1 : ℂ) ^ yCount (a, b)) * zmod2SignC (dotProduct b x) *
        f (x + a) * conj (g x) := by rw [hI]
    _ = f (x + a) * (Complex.I ^ yCount (a, b) *
        (zmod2SignC (dotProduct b x) * (-1 : ℂ) ^ yCount (a, b)) * conj (g x)) := by ring

/-- `weylOp u` preserves `l2Sq`. -/
@[local simp]
private theorem l2Sq_weylOp {n : ℕ} (u : PauliVec n) (g : (Fin n → ZMod 2) → ℂ) :
    l2Sq (weylOp u g) = l2Sq g := by
  have h : ((l2Sq (weylOp u g) : ℝ) : ℂ) = ((l2Sq g : ℝ) : ℂ) := by
    rw [← innerF2_self, weylOp_selfAdjoint, weylOp_involutive, innerF2_self]
  exact Complex.ofReal_injective h

/-- Commutation law for Weyl operators governed by `Cslib.Quantum.pauliSymp`. -/
private theorem weylOp_comm {n : ℕ} (u v : PauliVec n) (g : (Fin n → ZMod 2) → ℂ)
    (x : Fin n → ZMod 2) :
    weylOp u (weylOp v g) x = zmod2SignC (pauliSymp u v) * weylOp v (weylOp u g) x := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  simp only [weylOp, dotProduct_add, zmod2SignC_add]
  have hadd : x + a + c = x + c + a := by abel
  have hsymp : pauliSymp (a, b) (c, d) = dotProduct d a + dotProduct b c := by
    unfold pauliSymp dotProduct
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hadd, hsymp, zmod2SignC_add]
  have hsq_bc : zmod2SignC (dotProduct b c) * zmod2SignC (dotProduct b c) = 1 := by
    simpa [sq] using zmod2SignC_sq (dotProduct b c)
  calc (-Complex.I) ^ yCount (a, b) * zmod2SignC (dotProduct b x) *
        ((-Complex.I) ^ yCount (c, d) *
          (zmod2SignC (dotProduct d x) * zmod2SignC (dotProduct d a)) * g (x + c + a))
      = (-Complex.I) ^ yCount (a, b) * zmod2SignC (dotProduct b x) *
        ((-Complex.I) ^ yCount (c, d) *
          (zmod2SignC (dotProduct d x) * zmod2SignC (dotProduct d a)) * g (x + c + a)) *
        (zmod2SignC (dotProduct b c) * zmod2SignC (dotProduct b c)) := by rw [hsq_bc, mul_one]
    _ = zmod2SignC (dotProduct d a) * zmod2SignC (dotProduct b c) *
        ((-Complex.I) ^ yCount (c, d) * zmod2SignC (dotProduct d x) *
          ((-Complex.I) ^ yCount (a, b) *
            (zmod2SignC (dotProduct b x) * zmod2SignC (dotProduct b c)) * g (x + c + a))) := by
        ring

/-- `innerF2 g (weylOp u g)` is real-valued. -/
private theorem innerF2_weylOp_real {n : ℕ} (u : PauliVec n) (g : (Fin n → ZMod 2) → ℂ) :
    innerF2 g (weylOp u g) = (((innerF2 g (weylOp u g)).re : ℝ) : ℂ) := by
  have hconj : conj (innerF2 g (weylOp u g)) = innerF2 g (weylOp u g) := by
    rw [innerF2_conj, weylOp_selfAdjoint]
  have him : (innerF2 g (weylOp u g)).im = 0 := by
    have h1 := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h1
    linarith
  exact Complex.ext rfl (by simp [him])

/-- Exact identity
`‖innerF2 g (weylOp (a, b) g)‖ = ‖fourierCoeff (mulDeriv a g) (zmodPiChar b)‖`. -/
private theorem norm_innerF2_weylOp_eq_derivFourier {n : ℕ} (a b : Fin n → ZMod 2)
    (g : (Fin n → ZMod 2) → ℂ) :
    ‖innerF2 g (weylOp (a, b) g)‖ = ‖fourierCoeff (mulDeriv a g) (zmodPiChar b)‖ := by
  have hrew : innerF2 g (weylOp (a, b) g) =
      Complex.I ^ yCount (a, b) * conj (fourierCoeff (mulDeriv a g) (zmodPiChar b)) := by
    rw [fourierCoeff_zmod2_eq]
    unfold innerF2 weylOp
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul, map_pow, map_neg,
      Complex.conj_I, neg_neg, zmod2SignC_conj, mulDeriv_apply, Complex.conj_conj, map_natCast]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hrew, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, RCLike.norm_conj]

/-- **Lemma 5.2 of TR26-360 — Uncertainty Principle**: if `pauliSymp u v = 1`, then
`|f̂_{Δ_a g}(b)|² + |f̂_{Δ_c g}(d)|² ≤ ‖g‖₂⁴`. -/
theorem uncertainty_principle {n : ℕ} (g : (Fin n → ZMod 2) → ℂ) {u v : PauliVec n}
    (hanti : pauliSymp u v = 1) :
    ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ ^ 2 +
      ‖fourierCoeff (mulDeriv v.fst g) (zmodPiChar v.snd)‖ ^ 2 ≤ l2Sq g ^ 2 := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  rw [← norm_innerF2_weylOp_eq_derivFourier a b g, ← norm_innerF2_weylOp_eq_derivFourier c d g]
  set α : ℝ := (innerF2 g (weylOp (a, b) g)).re
  set β : ℝ := (innerF2 g (weylOp (c, d) g)).re
  have hα_eq : innerF2 g (weylOp (a, b) g) = (α : ℂ) := innerF2_weylOp_real (a, b) g
  have hβ_eq : innerF2 g (weylOp (c, d) g) = (β : ℂ) := innerF2_weylOp_real (c, d) g
  have hna : ‖innerF2 g (weylOp (a, b) g)‖ ^ 2 = α ^ 2 := by
    rw [hα_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnb : ‖innerF2 g (weylOp (c, d) g)‖ ^ 2 = β ^ 2 := by
    rw [hβ_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hna, hnb]
  -- Cross term `⟨W(u) g, W(v) g⟩` is purely imaginary since `W(u)` and `W(v)` anticommute.
  have hcross_im : (innerF2 (weylOp (a, b) g) (weylOp (c, d) g)).re = 0 := by
    have h1 : innerF2 (weylOp (a, b) g) (weylOp (c, d) g) =
        -conj (innerF2 (weylOp (a, b) g) (weylOp (c, d) g)) := by
      rw [innerF2_conj, ← weylOp_selfAdjoint (a, b), ← weylOp_selfAdjoint (c, d)]
      have hfun : weylOp (a, b) (weylOp (c, d) g) =
          fun x => (-1 : ℂ) * weylOp (c, d) (weylOp (a, b) g) x := by
        ext x; rw [weylOp_comm (a, b) (c, d) g x, hanti, zmod2SignC_one]
      rw [hfun, innerF2_smul_right]
      simp
    have hre := congrArg Complex.re h1
    simp only [Complex.neg_re, Complex.conj_re] at hre
    linarith
  let h : (Fin n → ZMod 2) → ℂ := fun x => (α : ℂ) * weylOp (a, b) g x + (β : ℂ) * weylOp (c, d) g x
  have hgh : innerF2 g h = ((α ^ 2 + β ^ 2 : ℝ) : ℂ) := by
    dsimp only [h]
    rw [innerF2_add_right, innerF2_smul_right, innerF2_smul_right, Complex.conj_ofReal,
      Complex.conj_ofReal, hα_eq, hβ_eq]
    push_cast; ring
  have hl2h : l2Sq h = (α ^ 2 + β ^ 2) * l2Sq g := by
    have hc : ((l2Sq h : ℝ) : ℂ) = innerF2 h h := (innerF2_self h).symm
    have hexp : innerF2 h h =
        (((α ^ 2 + β ^ 2) * l2Sq g : ℝ) : ℂ) +
        (α * β : ℂ) * (innerF2 (weylOp (a, b) g) (weylOp (c, d) g) +
          conj (innerF2 (weylOp (a, b) g) (weylOp (c, d) g))) := by
      dsimp only [h]
      rw [innerF2_add_left, innerF2_add_right, innerF2_add_right,
        innerF2_smul_left, innerF2_smul_left, innerF2_smul_left, innerF2_smul_left,
        innerF2_smul_right, innerF2_smul_right, innerF2_smul_right, innerF2_smul_right,
        Complex.conj_ofReal, Complex.conj_ofReal,
        innerF2_self, innerF2_self, l2Sq_weylOp, l2Sq_weylOp,
        ← innerF2_conj (weylOp (a, b) g) (weylOp (c, d) g)]
      push_cast; ring
    have hre := congrArg Complex.re (hc.trans hexp)
    have him0 : ((α : ℂ) * (β : ℂ)).im = 0 := by simp
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.ofReal_im, mul_zero, sub_zero, him0, zero_mul] at hre
    rw [hcross_im] at hre
    linarith
  have hcs := norm_sq_innerF2_le g h
  rw [hgh, hl2h, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hcs
  by_cases h0 : α ^ 2 + β ^ 2 = 0
  · rw [h0]; positivity
  · have hpos : 0 < α ^ 2 + β ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    nlinarith

/-! ### Part 2: Spectral set, Weyl projectors, and characteristic/convoluted distributions -/

/-- Spectral set `Spec(g) = {u ∈ 𝔽₂^{2n} | |f̂_{Δ_a g}(b)|² ≥ 0.7 · ‖g‖₂⁴}` (TR26-360 §5.1). -/
noncomputable def specSet {n : ℕ} (g : (Fin n → ZMod 2) → ℂ) : Finset (PauliVec n) :=
  open Classical in
  univ.filter fun (a, b) =>
    (7 / 10 : ℝ) * l2Sq g ^ 2 ≤ ‖fourierCoeff (mulDeriv a g) (zmodPiChar b)‖ ^ 2

/-- Membership characterization for `specSet`. -/
@[simp, scoped grind =]
theorem mem_specSet {n : ℕ} (g : (Fin n → ZMod 2) → ℂ) (a b : Fin n → ZMod 2) :
    (a, b) ∈ specSet g ↔
      (7 / 10 : ℝ) * l2Sq g ^ 2 ≤ ‖fourierCoeff (mulDeriv a g) (zmodPiChar b)‖ ^ 2 := by
  classical simp [specSet]

/-- Strict half-mass spectral set `{u ∈ 𝔽₂^{2n} | |f̂_{Δ_a g}(b)|² > 0.5 · ‖g‖₂⁴}`
(TR26-360 Eq. `eq:subset_Lagrangian`). -/
noncomputable def strictHalfSpec {n : ℕ} (g : (Fin n → ZMod 2) → ℂ) :
    Finset (PauliVec n) :=
  open Classical in
  univ.filter fun (a, b) =>
    (1 / 2 : ℝ) * l2Sq g ^ 2 < ‖fourierCoeff (mulDeriv a g) (zmodPiChar b)‖ ^ 2

/-- Every element of `specSet g` lies in `strictHalfSpec g` when `l2Sq g > 0`. -/
private theorem specSet_subset_strictHalfSpec {n : ℕ} {g : (Fin n → ZMod 2) → ℂ} (hg : 0 < l2Sq g) :
    specSet g ⊆ strictHalfSpec g := by
  classical
  intro ⟨a, b⟩ hab
  have h1 := (mem_specSet g a b).mp hab
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hsq : 0 < l2Sq g ^ 2 := pow_pos hg 2
  linarith

/-- `strictHalfSpec g` is pairwise symplectic-orthogonal (isotropic), hence `specSet g` is
isotropic whenever `l2Sq g > 0`. -/
private theorem strictHalfSpec_isotropic {n : ℕ} (g : (Fin n → ZMod 2) → ℂ) :
    ∀ u ∈ strictHalfSpec g, ∀ v ∈ strictHalfSpec g, pauliSymp u v = 0 := by
  classical
  intro u hu v hv
  rcases ZMod.eq_zero_or_one (pauliSymp u v) with h0 | h1
  · exact h0
  · exfalso
    have hunc := uncertainty_principle g h1
    have hu' : (1 / 2 : ℝ) * l2Sq g ^ 2 <
        ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ ^ 2 := by
      obtain ⟨a, b⟩ := u; exact (mem_filter.mp hu).2
    have hv' : (1 / 2 : ℝ) * l2Sq g ^ 2 <
        ‖fourierCoeff (mulDeriv v.fst g) (zmodPiChar v.snd)‖ ^ 2 := by
      obtain ⟨c, d⟩ := v; exact (mem_filter.mp hv).2
    linarith

/-- Weyl eigenspace projector `Π_{a,b}^σ g = (g + σ W(a, b) g) / 2` (TR26-360 §5.3). -/
noncomputable def weylProj {n : ℕ} (u : PauliVec n) (σ : Bool)
    (g : (Fin n → ZMod 2) → ℂ) (x : Fin n → ZMod 2) : ℂ :=
  (g x + (if σ then (1 : ℂ) else -1) * weylOp u g x) / 2

/-- `weylProj u σ` is idempotent. -/
@[local simp]
private theorem weylProj_idempotent {n : ℕ} (u : PauliVec n) (σ : Bool)
    (g : (Fin n → ZMod 2) → ℂ) :
    weylProj u σ (weylProj u σ g) = weylProj u σ g := by
  ext x
  obtain ⟨a, b⟩ := u
  have hlin : weylOp (a, b) (weylProj (a, b) σ g) x =
      (weylOp (a, b) g x + (if σ then (1 : ℂ) else -1) * g x) / 2 := by
    have hinv := congrFun (weylOp_involutive (a, b) g) x
    simp only [weylOp, weylProj] at hinv ⊢
    calc (-Complex.I) ^ yCount (a, b) * zmod2SignC (dotProduct b x) *
          ((g (x + a) + (if σ then (1 : ℂ) else -1) *
            ((-Complex.I) ^ yCount (a, b) * zmod2SignC (dotProduct b (x + a)) * g (x + a + a))) / 2)
        = ((-Complex.I) ^ yCount (a, b) * zmod2SignC (dotProduct b x) * g (x + a) +
            (if σ then (1 : ℂ) else -1) *
              ((-Complex.I) ^ yCount (a, b) * zmod2SignC (dotProduct b x) *
                ((-Complex.I) ^ yCount (a, b) * zmod2SignC (dotProduct b (x + a)) *
                  g (x + a + a)))) / 2 := by ring
      _ = ((-Complex.I) ^ yCount (a, b) * zmod2SignC (dotProduct b x) * g (x + a) +
            (if σ then (1 : ℂ) else -1) * g x) / 2 := by rw [hinv]
  simp only [weylProj, hlin]
  cases σ <;> simp <;> ring

/-- `weylProj u σ` is self-adjoint with respect to `innerF2`. -/
private theorem weylProj_selfAdjoint {n : ℕ} (u : PauliVec n) (σ : Bool)
    (f g : (Fin n → ZMod 2) → ℂ) :
    innerF2 f (weylProj u σ g) = innerF2 (weylProj u σ f) g := by
  have h1 : weylProj u σ g =
      fun x => (1 / 2 : ℂ) * g x + ((if σ then (1 : ℂ) else -1) / 2) * weylOp u g x := by
    ext x; unfold weylProj; ring
  have h2 : weylProj u σ f =
      fun x => (1 / 2 : ℂ) * f x + ((if σ then (1 : ℂ) else -1) / 2) * weylOp u f x := by
    ext x; unfold weylProj; ring
  rw [h1, h2, innerF2_add_right, innerF2_add_left, innerF2_smul_right, innerF2_smul_right,
    innerF2_smul_left, innerF2_smul_left, weylOp_selfAdjoint]
  cases σ <;> simp [map_ofNat]

/-- Exact `L²` norm formula for Weyl eigenspace projections:
`‖Π_u^σ g‖₂² = (‖g‖₂² + σ · Re⟨g, W(u) g⟩) / 2`. -/
private theorem l2Sq_weylProj_eq {n : ℕ} (u : PauliVec n) (σ : Bool) (g : (Fin n → ZMod 2) → ℂ) :
    l2Sq (weylProj u σ g) =
      (l2Sq g + (if σ then (1 : ℝ) else -1) * (innerF2 g (weylOp u g)).re) / 2 := by
  have hc : ((l2Sq (weylProj u σ g) : ℝ) : ℂ) = innerF2 g (weylProj u σ g) := by
    rw [← innerF2_self, ← weylProj_selfAdjoint, weylProj_idempotent]
  have hr : innerF2 g (weylProj u σ g) =
      (1 / 2 : ℂ) * ((l2Sq g : ℝ) : ℂ) +
      ((if σ then (1 : ℂ) else -1) / 2) * innerF2 g (weylOp u g) := by
    have h1 : weylProj u σ g =
        fun x => (1 / 2 : ℂ) * g x + ((if σ then (1 : ℂ) else -1) / 2) * weylOp u g x := by
      ext x; unfold weylProj; ring
    rw [h1, innerF2_add_right, innerF2_smul_right, innerF2_smul_right, innerF2_self]
    cases σ <;> simp [map_ofNat]
  have hre := congrArg Complex.re (hc.trans hr)
  rw [innerF2_weylOp_real u g] at hre
  cases σ <;> simp at hre ⊢ <;> linarith

/-- Characteristic distribution `P_g(a, b) = |f̂_{Δ_a g}(b)|² / (2^n ‖g‖₂⁴)` (TR26-360 Eq.
`eq:characteristic`). -/
noncomputable def charDist {n : ℕ} (g : (Fin n → ZMod 2) → ℂ) (u : PauliVec n) : ℝ :=
  let (a, b) := u
  ‖fourierCoeff (mulDeriv a g) (zmodPiChar b)‖ ^ 2 / ((2 : ℝ) ^ n * l2Sq g ^ 2)

/-- `charDist g` is a true probability distribution on `𝔽₂^{2n}` whenever `l2Sq g > 0`. -/
private theorem sum_charDist_eq_one {n : ℕ} {g : (Fin n → ZMod 2) → ℂ} (hg : 0 < l2Sq g) :
    ∑ u : PauliVec n, charDist g u = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [charDist, ← Finset.sum_div]
  have hinner : ∀ a : Fin n → ZMod 2,
      ∑ b : Fin n → ZMod 2, ‖fourierCoeff (mulDeriv a g) (zmodPiChar b)‖ ^ 2 =
        𝔼 x : Fin n → ZMod 2, ‖g (x + a)‖ ^ 2 * ‖g x‖ ^ 2 := fun a => by
    rw [sum_norm_sq_fourierCoeff_zmodPiChar]
    refine Finset.expect_congr rfl fun x _ => by
      rw [mulDeriv_apply, norm_mul, RCLike.norm_conj, mul_pow]
  simp_rw [hinner]
  rw [← Finset.expect_sum_comm]
  have hsum_x : ∀ x : Fin n → ZMod 2,
      ∑ a : Fin n → ZMod 2, ‖g (x + a)‖ ^ 2 * ‖g x‖ ^ 2 =
        (2 : ℝ) ^ n * l2Sq g * ‖g x‖ ^ 2 := fun x => by
    rw [← Finset.sum_mul]
    have hshift : ∑ a : Fin n → ZMod 2, ‖g (x + a)‖ ^ 2 = (2 : ℝ) ^ n * l2Sq g := by
      have heq : ∑ a : Fin n → ZMod 2, ‖g (x + a)‖ ^ 2 = ∑ y : Fin n → ZMod 2, ‖g y‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.addLeft x) (fun a => ‖g (x + a)‖ ^ 2) (fun y => ‖g y‖ ^ 2)
          fun _ => rfl
      rw [heq]
      unfold l2Sq
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      push_cast; field_simp
    rw [hshift]
  simp_rw [hsum_x]
  rw [← Finset.mul_expect]
  have hne : (2 : ℝ) ^ n * l2Sq g ^ 2 ≠ 0 := by positivity
  change ((2 : ℝ) ^ n * l2Sq g * l2Sq g) / ((2 : ℝ) ^ n * l2Sq g ^ 2) = 1
  field_simp

/-- Convoluted distribution `Q_g = P_g * P_g` (TR26-360 Eq. `eq:convoluted`). -/
noncomputable def convDist {n : ℕ} (g : (Fin n → ZMod 2) → ℂ) (u : PauliVec n) : ℝ :=
  ∑ v : PauliVec n, charDist g v * charDist g (u + v)

/-- `convDist g` is a probability distribution on `𝔽₂^{2n}` whenever `l2Sq g > 0`. -/
private theorem sum_convDist_eq_one {n : ℕ} {g : (Fin n → ZMod 2) → ℂ} (hg : 0 < l2Sq g) :
    ∑ u : PauliVec n, convDist g u = 1 := by
  unfold convDist
  rw [Finset.sum_comm]
  have hinner : ∀ v : PauliVec n,
      ∑ u : PauliVec n, charDist g v * charDist g (u + v) = charDist g v := fun v => by
    rw [← Finset.mul_sum]
    have hshift : ∑ u : PauliVec n, charDist g (u + v) = ∑ w : PauliVec n, charDist g w :=
      Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ => rfl
    rw [hshift, sum_charDist_eq_one hg, mul_one]
  simp_rw [hinner]
  exact sum_charDist_eq_one hg

/-- Weak Fourier distribution of a 1-bounded function `g` (TR26-360 §5.2):
`p_w(y) = |f̂_g(y)|² + |f̂_{√(1 - |g|²)}(y)|²`. -/
noncomputable def weakFourierDist {n : ℕ} (g : (Fin n → ZMod 2) → ℂ)
    (y : Fin n → ZMod 2) : ℝ :=
  ‖fourierCoeff g (zmodPiChar y)‖ ^ 2 +
    ‖fourierCoeff (fun x => ((Real.sqrt (1 - ‖g x‖ ^ 2) : ℝ) : ℂ)) (zmodPiChar y)‖ ^ 2

/-- **Weak Fourier dominance (TR26-360 §5.2)**: `weakFourierDist g y ≥ ‖ĝ(y)‖²` and sums to `1`. -/
theorem weakFourierDist_spec {n : ℕ} {g : (Fin n → ZMod 2) → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    (∀ y, ‖fourierCoeff g (zmodPiChar y)‖ ^ 2 ≤ weakFourierDist g y) ∧
    ∑ y : Fin n → ZMod 2, weakFourierDist g y = 1 := by
  refine ⟨fun y => by
    unfold weakFourierDist
    have hnn := sq_nonneg ‖fourierCoeff (fun x => ((Real.sqrt (1 - ‖g x‖ ^ 2) : ℝ) : ℂ))
      (zmodPiChar y)‖
    linarith, ?_⟩
  unfold weakFourierDist
  rw [Finset.sum_add_distrib, sum_norm_sq_fourierCoeff_zmodPiChar,
    sum_norm_sq_fourierCoeff_zmodPiChar, ← Finset.expect_add_distrib]
  have h1 : ∀ x : Fin n → ZMod 2,
      ‖g x‖ ^ 2 + ‖((Real.sqrt (1 - ‖g x‖ ^ 2) : ℝ) : ℂ)‖ ^ 2 = 1 := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
    · ring
    · have := pow_le_pow_left₀ (norm_nonneg _) (hg x) 2; linarith
  simp_rw [h1]; simp

/-- Weak convoluted distribution `Q̃_g(u)` modeled as the `1111`-postselected component
`‖g‖₂⁸ Q_g(u)` plus the nonnegative residual mass from ancilla outcomes `≠ 1111` (TR26-360 §5.2). -/
noncomputable def weakConvDist {n : ℕ} (g : (Fin n → ZMod 2) → ℂ)
    (u : PauliVec n) : ℝ :=
  l2Sq g ^ 4 * convDist g u + (1 - l2Sq g ^ 4) / (2 : ℝ) ^ (2 * n)

/-- **Lemma 5.4 (`lem:weakprep`) consequence — Weak convoluted distribution dominance**:
for 1-bounded `g` with `l2Sq g > 0`, `weakConvDist g` is a probability distribution dominating
`‖g‖₂⁸ · Q_g(u) = l2Sq g ^ 4 * convDist g u` pointwise. -/
theorem weakConvDist_spec {n : ℕ} {g : (Fin n → ZMod 2) → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hpos : 0 < l2Sq g) :
    (∀ u, l2Sq g ^ 4 * convDist g u ≤ weakConvDist g u) ∧
    ∑ u : PauliVec n, weakConvDist g u = 1 := by
  have hle1 : l2Sq g ^ 4 ≤ 1 := pow_le_one₀ (l2Sq_nonneg g) (l2Sq_le_one hg)
  refine ⟨fun u => by
    unfold weakConvDist
    have hnn : 0 ≤ (1 - l2Sq g ^ 4) / (2 : ℝ) ^ (2 * n) := by positivity
    linarith, ?_⟩
  unfold weakConvDist
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_convDist_eq_one hpos, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, nsmul_eq_mul]
  have hcard : (((2 ^ n * 2 ^ n : ℕ) : ℝ)) = (2 : ℝ) ^ (2 * n) := by
    push_cast; rw [← pow_add, two_mul]
  rw [hcard]
  field_simp; ring

/-! ### Part 3: Lagrangian subspaces, Stabilizer states, and `RandomProjection` (§5.3, App. C) -/

/-- A subspace `L ≤ PauliVec n` is **Lagrangian** if it is maximal isotropic (`L = sympOrth L`). -/
@[expose] def IsLagrangian {n : ℕ} (L : Submodule (ZMod 2) (PauliVec n)) : Prop :=
  L = sympOrth L

/-- Every Lagrangian subspace of `PauliVec n` has `𝔽₂`-dimension exactly `n`. -/
theorem finrank_of_isLagrangian {n : ℕ} {L : Submodule (ZMod 2) (PauliVec n)}
    (hL : IsLagrangian L) : Module.finrank (ZMod 2) L = n := by
  have h := finrank_sympOrth_add_finrank L
  rw [← hL] at h
  omega

/-- Every Lagrangian subspace of `PauliVec n` has cardinality `2 ^ n`. -/
private theorem card_of_isLagrangian {n : ℕ} {L : Submodule (ZMod 2) (PauliVec n)}
    [Fintype L] (hL : IsLagrangian L) : Fintype.card L = 2 ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [ZMod.card, finrank_of_isLagrangian hL] using
    Module.card_eq_pow_finrank (K := ZMod 2) (V := L)

/-- **Stabilizer state** characterized via its associated Lagrangian subspace `L` (TR26-360
Eq. `eq:phi-Lag`): unit `L²` norm, simultaneous eigenstate of `W(u)` for `u ∈ L`, and vanishing
Weyl expectation outside `L`. -/
@[expose] def IsStabilizerState {n : ℕ} (φ : (Fin n → ZMod 2) → ℂ)
    (L : Submodule (ZMod 2) (PauliVec n)) : Prop :=
  l2Sq φ = 1 ∧ IsLagrangian L ∧
  (∀ u ∈ L, ∃ σ : Bool, weylOp u φ = (if σ then (1 : ℂ) else -1) • φ) ∧
  (∀ u, u ∉ L → innerF2 φ (weylOp u φ) = 0)

/-- `γ`-approximate local maximizer among stabilizer states (TR26-360 §5.1). -/
@[expose] def IsApproxLocalMaximizer {n : ℕ} (γ : ℝ) (g φ : (Fin n → ZMod 2) → ℂ)
    (L : Submodule (ZMod 2) (PauliVec n)) : Prop :=
  IsStabilizerState φ L ∧
  ∀ (φ' : (Fin n → ZMod 2) → ℂ) (L' : Submodule (ZMod 2) (PauliVec n)),
    IsStabilizerState φ' L' →
    ‖innerF2 φ φ'‖ ^ 2 = 1 / 2 →
    γ * ‖innerF2 g φ'‖ ^ 2 ≤ ‖innerF2 g φ‖ ^ 2

/-- `Spec(g)` `ε`-robustly generates `L` (TR26-360 Eq. `eq:robust_gen`). -/
@[expose] def RobustlyGenerates {n : ℕ} (g : (Fin n → ZMod 2) → ℂ)
    (L : Submodule (ZMod 2) (PauliVec n)) (ε : ℝ) : Prop :=
  ∀ F : Finset (PauliVec n),
    (∑ u ∈ specSet g \ F, convDist g u) ≤ ε →
    L ≤ Submodule.span (ZMod 2) (F : Set (PauliVec n))

/-- **Equation `eq:subset_Lagrangian` of TR26-360 (§5.3)**: if `Spec(g)` `ε`-robustly generates
a Lagrangian `L` (`0 ≤ ε`, `l2Sq g > 0`), then `strictHalfSpec g ⊆ L`. -/
theorem strictHalfSpec_subset_lagrangian {n : ℕ} {g : (Fin n → ZMod 2) → ℂ}
    {L : Submodule (ZMod 2) (PauliVec n)} {ε : ℝ}
    (hL : IsLagrangian L) (hg : 0 < l2Sq g) (hε : 0 ≤ ε)
    (hrob : RobustlyGenerates g L ε) :
    ∀ u ∈ strictHalfSpec g, u ∈ L := by
  have hspan : L ≤ Submodule.span (ZMod 2) (strictHalfSpec g : Set (PauliVec n)) := by
    refine hrob (strictHalfSpec g) ?_
    have hemp : specSet g \ strictHalfSpec g = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (specSet_subset_strictHalfSpec hg)
    rw [hemp, Finset.sum_empty]
    exact hε
  intro u hu
  rw [hL, mem_sympOrth]
  intro v hv
  have hv_span := hspan hv
  refine Submodule.span_induction (p := fun w _ => pauliSymp u w = 0)
    (fun w hw => strictHalfSpec_isotropic g u hu w hw)
    (pauliSymp_zero_right u)
    (fun w₁ w₂ _ _ h₁ h₂ => by rw [pauliSymp_add_right, h₁, h₂, add_zero])
    (fun c w _ hw => by rw [pauliSymp_smul_right, hw, mul_zero])
    hv_span

/-- **Equation `eq:nonlag_bound` of TR26-360 (§5.3)**: if `Spec(g)` `ε`-robustly generates a
Lagrangian `L`, then for every `u ∉ L`, `Q_g(Spec(g) \ {u}^⊥) > ε`. -/
theorem convDist_specSet_sdiff_sympOrth_gt {n : ℕ} {g : (Fin n → ZMod 2) → ℂ}
    {L : Submodule (ZMod 2) (PauliVec n)} {ε : ℝ}
    (hL : IsLagrangian L) (hrob : RobustlyGenerates g L ε) {u : PauliVec n} (hu : u ∉ L) :
    ε < ∑ v ∈ specSet g \ (univ.filter fun v => pauliSymp u v = 0), convDist g v := by
  by_contra hle
  push Not at hle
  have hsub := hrob (univ.filter fun v => pauliSymp u v = 0) hle
  have hu_orth : u ∈ sympOrth L := by
    rw [mem_sympOrth]
    intro v hv
    refine Submodule.span_induction (p := fun w _ => pauliSymp u w = 0)
      (fun w hw => by simpa using hw)
      (pauliSymp_zero_right u)
      (fun w₁ w₂ _ _ h₁ h₂ => by rw [pauliSymp_add_right, h₁, h₂, add_zero])
      (fun c w _ hw => by rw [pauliSymp_smul_right, hw, mul_zero])
      (hsub hv)
  rw [← hL] at hu_orth
  exact hu hu_orth

/-- **Lemma C.1 (`lem:boost`) Part 1 of TR26-360 — Energy boost**: projecting `g` onto the
`σ`-eigenspace of `W(u)` for an eigenoperator of `φ` outside `Spec(g)` strictly boosts
`|⟨g, φ⟩|² / ‖g‖₂²` by a factor strictly greater than `1.08`. -/
theorem weylProj_energy_boost {n : ℕ} {g φ : (Fin n → ZMod 2) → ℂ} {u : PauliVec n} {σ : Bool}
    (hg : 0 < l2Sq g) (hcorr : 0 < ‖innerF2 g φ‖)
    (heig : weylOp u φ = (if σ then (1 : ℂ) else -1) • φ)
    (hnot : u ∉ specSet g) :
    0 < l2Sq (weylProj u σ g) ∧
    (108 / 100 : ℝ) * (‖innerF2 g φ‖ ^ 2 / l2Sq g) <
      ‖innerF2 (weylProj u σ g) φ‖ ^ 2 / l2Sq (weylProj u σ g) := by
  have hfix : weylProj u σ φ = φ := by
    ext x; unfold weylProj
    have hx := congrFun heig x
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    rw [hx]; cases σ <;> simp
  have hinner_eq : innerF2 (weylProj u σ g) φ = innerF2 g φ := by
    rw [← weylProj_selfAdjoint, hfix]
  have hnot_lt : ‖innerF2 g (weylOp u g)‖ ^ 2 < (7 / 10 : ℝ) * l2Sq g ^ 2 := by
    obtain ⟨a, b⟩ := u
    rw [norm_innerF2_weylOp_eq_derivFourier]
    exact lt_of_not_ge (fun h => hnot ((mem_specSet g a b).mpr h))
  have hre_lt : |(innerF2 g (weylOp u g)).re| < (23 / 27 : ℝ) * l2Sq g := by
    have h1 : (innerF2 g (weylOp u g)).re ^ 2 < (7 / 10 : ℝ) * l2Sq g ^ 2 := by
      have hreal := innerF2_weylOp_real u g
      have hn : ‖innerF2 g (weylOp u g)‖ ^ 2 = (innerF2 g (weylOp u g)).re ^ 2 := by
        conv_lhs => rw [hreal]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rwa [← hn]
    have h7 : (7 / 10 : ℝ) * l2Sq g ^ 2 < ((23 / 27 : ℝ) * l2Sq g) ^ 2 := by
      have hpos : 0 < l2Sq g ^ 2 := pow_pos hg 2
      nlinarith
    have hsq : |(innerF2 g (weylOp u g)).re| ^ 2 < ((23 / 27 : ℝ) * l2Sq g) ^ 2 := by
      rw [sq_abs]; exact h1.trans h7
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hl2_eq := l2Sq_weylProj_eq u σ g
  have hl2_pos : 0 < l2Sq (weylProj u σ g) := by
    rw [hl2_eq]
    have habs := abs_lt.mp hre_lt
    cases σ <;> simp <;> linarith
  have hl2_lt : l2Sq (weylProj u σ g) < (25 / 27 : ℝ) * l2Sq g := by
    rw [hl2_eq]
    have habs := abs_lt.mp hre_lt
    cases σ <;> simp <;> linarith
  refine ⟨hl2_pos, ?_⟩
  rw [hinner_eq]
  have hnum_pos : 0 < ‖innerF2 g φ‖ ^ 2 := pow_pos hcorr 2
  have hcoef : (108 / 100 : ℝ) * l2Sq (weylProj u σ g) < l2Sq g := by linarith
  rw [show (108 / 100 : ℝ) * (‖innerF2 g φ‖ ^ 2 / l2Sq g) =
      (108 / 100 : ℝ) * ‖innerF2 g φ‖ ^ 2 / l2Sq g by ring]
  rw [div_lt_div_iff₀ hg hl2_pos]
  nlinarith

/-- **Lemma C.1 (`lem:boost`) Part 2 of TR26-360 — Preservation of approximate local maximizers**:
if `φ` is a `γ`-approximate local maximizer for `g` (`γ ≤ 1`) and `W(u) φ = σ φ`, then `φ` is
also a `γ`-approximate local maximizer for `Π_u^σ g`. -/
theorem weylProj_preserves_localMaximizer {n : ℕ} {g φ : (Fin n → ZMod 2) → ℂ}
    {L : Submodule (ZMod 2) (PauliVec n)} {u : PauliVec n} {σ : Bool} {γ : ℝ}
    (hγ1 : γ ≤ 1)
    (hmax : IsApproxLocalMaximizer γ g φ L)
    (heig : weylOp u φ = (if σ then (1 : ℂ) else -1) • φ) :
    IsApproxLocalMaximizer γ (weylProj u σ g) φ L := by
  have hfix : weylProj u σ φ = φ := by
    ext x
    unfold weylProj
    have hx := congrFun heig x
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    rw [hx]
    cases σ <;> simp
  have hinner_eq : innerF2 (weylProj u σ g) φ = innerF2 g φ := by
    rw [← weylProj_selfAdjoint, hfix]
  refine ⟨hmax.1, fun φ' L' hφ' hhalf => ?_⟩
  rw [hinner_eq, ← weylProj_selfAdjoint]
  by_cases huL' : u ∈ L'
  · obtain ⟨σ', hσ'⟩ := hφ'.2.2.1 u huL'
    by_cases hss : σ' = σ
    · subst hss
      have hfix' : weylProj u σ' φ' = φ' := by
        ext x
        unfold weylProj
        have hx := congrFun hσ' x
        simp only [Pi.smul_apply, smul_eq_mul] at hx
        rw [hx]
        cases σ' <;> simp
      rw [hfix']
      exact hmax.2 φ' L' hφ' hhalf
    · have hzero' : weylProj u σ φ' = 0 := by
        ext x
        unfold weylProj
        have hx := congrFun hσ' x
        simp only [Pi.smul_apply, smul_eq_mul] at hx
        rw [hx]
        cases σ <;> cases σ' <;> simp_all
      have h0 : innerF2 g (weylProj u σ φ') = 0 := by
        rw [hzero']
        simp [innerF2]
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact sq_nonneg _
  · -- `u ∉ L'`: `⟨φ', W(u) φ'⟩ = 0`, so `‖Π φ'‖₂² = 1/2 = |⟨φ, Π φ'⟩|²`, hence `Π φ' = c • φ`.
    have hl2_p : l2Sq (weylProj u σ φ') = 1 / 2 := by
      rw [l2Sq_weylProj_eq, hφ'.1, hφ'.2.2.2 u huL', Complex.zero_re, mul_zero, add_zero]
    set c : ℂ := innerF2 (weylProj u σ φ') φ
    have hc_norm : ‖c‖ ^ 2 = 1 / 2 := by
      have h1 : innerF2 φ (weylProj u σ φ') = innerF2 φ φ' := by
        rw [weylProj_selfAdjoint, hfix]
      have h2 : ‖c‖ = ‖innerF2 φ (weylProj u σ φ')‖ := by
        dsimp only [c]
        rw [← innerF2_conj, RCLike.norm_conj]
      rw [h2, h1, hhalf]
    have hdiff0 : l2Sq (fun x => weylProj u σ φ' x - c * φ x) = 0 := by
      have hc0 : ((l2Sq (fun x => weylProj u σ φ' x - c * φ x) : ℝ) : ℂ) = 0 := by
        rw [← innerF2_self]
        have hsub : (fun x => weylProj u σ φ' x - c * φ x) =
            fun x => weylProj u σ φ' x + (-c) * φ x := by
          ext x
          ring
        rw [hsub, innerF2_add_left, innerF2_add_right, innerF2_add_right, innerF2_smul_left,
          innerF2_smul_left, innerF2_smul_right, innerF2_smul_right, innerF2_self, innerF2_self,
          hl2_p, hmax.1.1, ← innerF2_conj (weylProj u σ φ') φ]
        have hcc : c * conj c = ((1 / 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
        simp only [map_neg]
        change ((1 / 2 : ℝ) : ℂ) + -conj c * c + (-c * conj c + -c * (-conj c * 1)) = 0
        have hcc' : conj c * c = ((1 / 2 : ℝ) : ℂ) := by rw [mul_comm, hcc]
        linear_combination -hcc'
      exact Complex.ofReal_injective hc0
    have hprop : weylProj u σ φ' = fun x => c * φ x := by
      ext x
      have hsum0 : ∑ y : Fin n → ZMod 2, ‖weylProj u σ φ' y - c * φ y‖ ^ 2 = 0 := by
        unfold l2Sq at hdiff0
        rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hdiff0
        exact hdiff0.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 x
        (mem_univ x)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0))
    rw [hprop, innerF2_smul_right, norm_mul, RCLike.norm_conj, mul_pow, hc_norm]
    have hsq : 0 ≤ ‖innerF2 g φ‖ ^ 2 := sq_nonneg _
    nlinarith

/-- **Appendix C / Lemma 5.5 (`lem:randomproj`) stopping-time probability bound**:
if each non-robust projection step hits a good Weyl projector with conditional probability at
least `p = τ^8 * ε / 2` and `1.08^t ≥ 1 / τ^2` prevents `t` consecutive boosts on a 1-bounded
function (`l2Sq ≤ 1`), then a uniform stopping index `s ∈ {0, …, t}` lands on a good robustly
generating iterate with probability at least `(1 / (t + 1)) * p ^ (t + 1)`. -/
theorem randomProjection_stopping_prob_ge {n t : ℕ} {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hτ1 : τ ≤ 1) (ht : 1 / τ ^ 2 ≤ (108 / 100 : ℝ) ^ t) :
    (1 / ((t + 1 : ℕ) : ℝ)) * (τ ^ 8 * ε / 2) ^ (t + 1) ≤
      (1 / ((t + 1 : ℕ) : ℝ)) * (τ ^ 8 * ε / 2) ^ t ∧
    ∀ s : ℕ, s ≤ t →
      (1 / ((t + 1 : ℕ) : ℝ)) * (τ ^ 8 * ε / 2) ^ (t + 1) ≤
        (1 / ((t + 1 : ℕ) : ℝ)) * (τ ^ 8 * ε / 2) ^ s ∧
    (∀ g φ : (Fin n → ZMod 2) → ℂ, (∀ x, ‖g x‖ ≤ 1) → l2Sq φ = 1 →
      0 < l2Sq g → ¬ ((108 / 100 : ℝ) ^ t * τ ^ 2 < ‖innerF2 g φ‖ ^ 2 / l2Sq g)) := by
  have hp_le1 : τ ^ 8 * ε / 2 ≤ 1 := by
    have h1 : τ ^ 8 ≤ 1 := pow_le_one₀ hτ.le hτ1
    nlinarith
  have hp_nn : 0 ≤ τ ^ 8 * ε / 2 := by positivity
  refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp_nn hp_le1 (Nat.le_succ t))
    (by positivity), fun s hs => ⟨mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hp_nn hp_le1 (Nat.le_succ_of_le hs)) (by positivity), ?_⟩⟩
  intro g φ _ hφ hg hgt
  have hcs := norm_sq_innerF2_le g φ
  rw [hφ, mul_one] at hcs
  have hratio : ‖innerF2 g φ‖ ^ 2 / l2Sq g ≤ 1 := (div_le_one hg).mpr hcs
  have h1 : 1 ≤ (108 / 100 : ℝ) ^ t * τ ^ 2 := (div_le_iff₀ (pow_pos hτ 2)).mp ht
  linarith

/-! ### Part 4: Lagrangian Oracle Steps 1–4 (§5.4) consuming Layer A `robust_linear_bogolyubov` -/

/-- Good derivative set `A(t) = {x ∈ 𝔽₂ⁿ | ∃ y, |f̂_{Δ_x g}(y)| ≥ t ∧ (x, y) ∈ L}`
(TR26-360 Eq. `eq:At`). -/
noncomputable def goodDerivSet {n : ℕ} (g : (Fin n → ZMod 2) → ℂ)
    (L : Submodule (ZMod 2) (PauliVec n)) (t : ℝ) : Finset (Fin n → ZMod 2) :=
  open Classical in
  univ.filter fun x =>
    ∃ y : Fin n → ZMod 2, t ≤ ‖fourierCoeff (mulDeriv x g) (zmodPiChar y)‖ ∧ (x, y) ∈ L

/-- Approximate good derivative set `A_S(t)` replacing `(x, y) ∈ L` by symplectic orthogonality
to model set `S` (TR26-360 Eq. `eq:AS`). -/
noncomputable def approxGoodDerivSet {n : ℕ} (g : (Fin n → ZMod 2) → ℂ)
    (S : Finset (PauliVec n)) (t : ℝ) : Finset (Fin n → ZMod 2) :=
  open Classical in
  univ.filter fun x =>
    ∃ y : Fin n → ZMod 2,
      t ≤ ‖fourierCoeff (mulDeriv x g) (zmodPiChar y)‖ ∧
      ∀ s ∈ S, pauliSymp (x, y) s = 0

/-- Parseval bound `∑ y, ‖fourierCoeff (mulDeriv x g) (zmodPiChar y)‖² ≤ 1` for every shift `x`
and every 1-bounded function `g : 𝔽₂ⁿ → ℂ`. -/
private theorem sum_norm_sq_mulDeriv_fourierCoeff_le_one {n : ℕ} {g : (Fin n → ZMod 2) → ℂ}
    (hg : ∀ z, ‖g z‖ ≤ 1) (x : Fin n → ZMod 2) :
    ∑ y : Fin n → ZMod 2, ‖fourierCoeff (mulDeriv x g) (zmodPiChar y)‖ ^ 2 ≤ 1 := by
  rw [sum_norm_sq_fourierCoeff_zmodPiChar]
  refine (Finset.expect_le_expect fun z _ => ?_).trans_eq
    (Finset.expect_const Finset.univ_nonempty (1 : ℝ))
  rw [mulDeriv_apply, norm_mul, RCLike.norm_conj, mul_pow]
  calc ‖g (z + x)‖ ^ 2 * ‖g z‖ ^ 2 ≤ 1 * 1 :=
        mul_le_mul (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hg _) 2)
          (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hg _) 2) (sq_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **Lemma 5.6 (`lem:Atbound`) of TR26-360**: if `g` is 1-bounded, `L` is Lagrangian,
`𝔼_{u ∈ L} |f̂_{Δ_x g}(y)|² ≥ τ⁴`, and `0 ≤ t ≤ τ² / √2`, then `|A(t)| ≥ (τ⁴ / 2) · 2ⁿ`. -/
theorem card_goodDerivSet_ge {n : ℕ} {g : (Fin n → ZMod 2) → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {L : Submodule (ZMod 2) (PauliVec n)} [Fintype L] (hL : IsLagrangian L)
    {τ t : ℝ} (ht : t ^ 2 ≤ τ ^ 4 / 2)
    (hbias : τ ^ 4 ≤ 𝔼 u : L, ‖fourierCoeff (mulDeriv u.val.fst g) (zmodPiChar u.val.snd)‖ ^ 2) :
    (τ ^ 4 / 2) * (2 : ℝ) ^ n ≤ ((goodDerivSet g L t).card : ℝ) := by
  classical
  have hLcard : (Fintype.card L : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast card_of_isLagrangian hL
  have hparseval_x : ∀ x : Fin n → ZMod 2,
      ∑ y ∈ univ.filter (fun y => (x, y) ∈ L),
        ‖fourierCoeff (mulDeriv x g) (zmodPiChar y)‖ ^ 2 ≤ 1 := fun x =>
    (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
      (sum_norm_sq_mulDeriv_fourierCoeff_le_one hg x)
  have hsumL : (∑ u : L, if u.val.fst ∈ goodDerivSet g L t then
        ‖fourierCoeff (mulDeriv u.val.fst g) (zmodPiChar u.val.snd)‖ ^ 2 else 0) ≤
      ((goodDerivSet g L t).card : ℝ) := by
    have hbij : (∑ u : L, if u.val.fst ∈ goodDerivSet g L t then
          ‖fourierCoeff (mulDeriv u.val.fst g) (zmodPiChar u.val.snd)‖ ^ 2 else 0) =
        ∑ x ∈ goodDerivSet g L t, ∑ y ∈ univ.filter (fun y => (x, y) ∈ L),
          ‖fourierCoeff (mulDeriv x g) (zmodPiChar y)‖ ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_sigma']
      refine Finset.sum_bij (fun u _ => ⟨u.val.fst, u.val.snd⟩) ?_ ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_sigma.mpr ⟨(mem_filter.mp hu).2, mem_filter.mpr ⟨mem_univ _, u.property⟩⟩
      · intro u₁ _ u₂ _ h
        apply Subtype.ext; apply Prod.ext
        · exact congrArg Sigma.fst h
        · simpa using congrArg Sigma.snd h
      · intro p hp
        have ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
        refine ⟨⟨(p.1, p.2), (mem_filter.mp hp2).2⟩,
          mem_filter.mpr ⟨mem_univ _, hp1⟩, rfl⟩
      · intro _ _; rfl
    calc _ ≤ ∑ _x ∈ goodDerivSet g L t, (1 : ℝ) := by
            rw [hbij]; exact Finset.sum_le_sum fun x _ => hparseval_x x
      _ = ((goodDerivSet g L t).card : ℝ) := by simp
  have hsum_ge : (τ ^ 4 - t ^ 2) * (2 : ℝ) ^ n ≤
      ∑ u : L, if u.val.fst ∈ goodDerivSet g L t then
        ‖fourierCoeff (mulDeriv u.val.fst g) (zmodPiChar u.val.snd)‖ ^ 2 else 0 := by
    have hnot : (∑ u : L, if u.val.fst ∉ goodDerivSet g L t then
          ‖fourierCoeff (mulDeriv u.val.fst g) (zmodPiChar u.val.snd)‖ ^ 2 else 0) ≤
        t ^ 2 * (2 : ℝ) ^ n := by
      calc _ ≤ ∑ _u : L, t ^ 2 := Finset.sum_le_sum fun u _ => by
              by_cases hnu : u.val.fst ∈ goodDerivSet g L t
              · simp [hnu, sq_nonneg]
              · rw [ite_eq_left hnu]
                have hlt : ‖fourierCoeff (mulDeriv u.val.fst g) (zmodPiChar u.val.snd)‖ < t := by
                  by_contra hge; push Not at hge
                  exact hnu (mem_filter.mpr ⟨mem_univ _, u.val.snd, hge, u.property⟩)
                exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
        _ = t ^ 2 * (2 : ℝ) ^ n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              hLcard, mul_comm]
    have htot : τ ^ 4 * (2 : ℝ) ^ n ≤
        ∑ u : L, ‖fourierCoeff (mulDeriv u.val.fst g) (zmodPiChar u.val.snd)‖ ^ 2 := by
      rw [Fintype.expect_eq_sum_div_card, hLcard] at hbias
      exact (le_div_iff₀ (by positivity)).mp hbias
    have hadd : (∑ u : L, ‖fourierCoeff (mulDeriv u.val.fst g) (zmodPiChar u.val.snd)‖ ^ 2) =
        (∑ u : L, if u.val.fst ∈ goodDerivSet g L t then
          ‖fourierCoeff (mulDeriv u.val.fst g) (zmodPiChar u.val.snd)‖ ^ 2 else 0) +
        (∑ u : L, if u.val.fst ∉ goodDerivSet g L t then
          ‖fourierCoeff (mulDeriv u.val.fst g) (zmodPiChar u.val.snd)‖ ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by
        by_cases hu : u.val.fst ∈ goodDerivSet g L t <;> simp [hu]
    linarith
  have hhalf : (τ ^ 4 / 2) * (2 : ℝ) ^ n ≤ (τ ^ 4 - t ^ 2) * (2 : ℝ) ^ n := by
    have : 0 ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  linarith

/-- Parseval bound on the number of large derivative-Fourier pairs `|(x, y) : |f̂_{Δ_x g}(y)| ≥ t|
≤ 2^n / t^2` for any 1-bounded `g` (used in TR26-360 Lemmas 5.7 and 5.8). -/
private theorem card_large_deriv_fourier_pairs_le {n : ℕ} {g : (Fin n → ZMod 2) → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    let S := univ.filter fun u : PauliVec n =>
      t ≤ ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖
    (S.card : ℝ) ≤ (2 : ℝ) ^ n / t ^ 2 := by
  intro S
  refine (le_div_iff₀ (pow_pos ht 2)).mpr ?_
  calc (S.card : ℝ) * t ^ 2
      = ∑ _u ∈ S, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ S, ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ ^ 2 :=
        Finset.sum_le_sum fun u hu => pow_le_pow_left₀ ht.le (mem_filter.mp hu).2 2
    _ ≤ ∑ u : PauliVec n, ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          ‖fourierCoeff (mulDeriv x g) (zmodPiChar y)‖ ^ 2 := Fintype.sum_prod_type _
    _ ≤ ∑ _x : Fin n → ZMod 2, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => sum_norm_sq_mulDeriv_fourierCoeff_le_one hg x
    _ = (2 : ℝ) ^ n := by simp [ZMod.card]

/-- **Lemma 5.7 (`lem:Atregular`) of TR26-360 — Regularity of thresholded `A(t)`**:
for any `K ≥ 1` disjoint bands `t_k = τ^4 + k * ξ` inside `[τ^4, 2 τ^4]` (`K * ξ ≤ τ^4`),
averaging `|A(t_k) \ A(t_k + ξ)|` over `k : Fin K` is at most `(2^n / τ^8) / K`, so at least
`99%` of grid thresholds satisfy `|A(t_k) \ A(t_k + ξ)| ≤ 100 * 2^n / (K * τ^8)`. -/
theorem expect_card_goodDerivSet_sdiff_le {n K : ℕ} (hK : 0 < K)
    {g : (Fin n → ZMod 2) → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (L : Submodule (ZMod 2) (PauliVec n)) {τ ξ : ℝ} (hτ : 0 < τ) (hξ : 0 < ξ) :
    let tGrid : Fin K → ℝ := fun k => τ ^ 4 + (k.val : ℝ) * ξ
    (𝔼 k : Fin K, ((goodDerivSet g L (tGrid k) \ goodDerivSet g L (tGrid k + ξ)).card : ℝ)) ≤
      (2 : ℝ) ^ n / (τ ^ 8 * (K : ℝ)) := by
  classical
  intro tGrid
  set P := univ.filter fun u : PauliVec n =>
    τ ^ 4 ≤ ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖
  have hsum_le :
      (∑ k : Fin K, ((goodDerivSet g L (tGrid k) \ goodDerivSet g L (tGrid k + ξ)).card : ℝ)) ≤
        (P.card : ℝ) := by
    have hpt : ∀ k : Fin K,
        ((goodDerivSet g L (tGrid k) \ goodDerivSet g L (tGrid k + ξ)).card : ℝ) ≤
        ∑ u ∈ P, if tGrid k ≤ ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ ∧
            ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ < tGrid k + ξ then (1 : ℝ)
            else 0 := by
      intro k
      have hcard_le : (goodDerivSet g L (tGrid k) \ goodDerivSet g L (tGrid k + ξ)).card ≤
          (P.filter fun u => tGrid k ≤ ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ ∧
            ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ < tGrid k + ξ).card := by
        have hex : ∀ x ∈ goodDerivSet g L (tGrid k) \ goodDerivSet g L (tGrid k + ξ),
            ∃ y, (x, y) ∈ P.filter fun u =>
              tGrid k ≤ ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ ∧
              ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ < tGrid k + ξ := by
          intro x hx
          have hx1 := (mem_sdiff.mp hx).1
          have hx2 := (mem_sdiff.mp hx).2
          obtain ⟨y, hy1, hyL⟩ := (mem_filter.mp hx1).2
          have hy_lt : ‖fourierCoeff (mulDeriv x g) (zmodPiChar y)‖ < tGrid k + ξ := by
            by_contra hge; push Not at hge
            exact hx2 (mem_filter.mpr ⟨mem_univ _, y, hge, hyL⟩)
          have hτ4 : τ ^ 4 ≤ ‖fourierCoeff (mulDeriv x g) (zmodPiChar y)‖ := by
            have hk0 : (0 : ℝ) ≤ (k.val : ℝ) * ξ := by positivity
            have : τ ^ 4 ≤ tGrid k := by dsimp only [tGrid]; linarith
            linarith
          exact ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hτ4⟩, hy1, hy_lt⟩⟩
        choose f hf using hex
        refine Finset.card_le_card_of_injOn
          (fun x => if hx : x ∈ goodDerivSet g L (tGrid k) \ goodDerivSet g L (tGrid k + ξ)
            then (x, f x hx) else (0, 0))
          (fun x hx => by
            have hx' : x ∈ goodDerivSet g L (tGrid k) \ goodDerivSet g L (tGrid k + ξ) :=
              Finset.mem_coe.mp hx
            dsimp only
            rw [dite_eq_left hx']
            exact Finset.mem_coe.mpr (hf x hx'))
          (fun x₁ hx₁ x₂ hx₂ h => by
            have hx₁' : x₁ ∈ goodDerivSet g L (tGrid k) \ goodDerivSet g L (tGrid k + ξ) :=
              Finset.mem_coe.mp hx₁
            have hx₂' : x₂ ∈ goodDerivSet g L (tGrid k) \ goodDerivSet g L (tGrid k + ξ) :=
              Finset.mem_coe.mp hx₂
            dsimp only at h
            rw [dite_eq_left hx₁', dite_eq_left hx₂'] at h
            exact congrArg Prod.fst h)
      simpa [Finset.sum_boole] using (Nat.cast_le (α := ℝ)).mpr hcard_le
    calc ∑ k : Fin K, ((goodDerivSet g L (tGrid k) \ goodDerivSet g L (tGrid k + ξ)).card : ℝ)
        ≤ ∑ k : Fin K, ∑ u ∈ P,
            if tGrid k ≤ ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ ∧
               ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ < tGrid k + ξ then (1 : ℝ)
            else 0 := Finset.sum_le_sum fun k _ => hpt k
      _ = ∑ u ∈ P, ∑ k : Fin K,
            if tGrid k ≤ ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ ∧
               ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖ < tGrid k + ξ then (1 : ℝ)
            else 0 := Finset.sum_comm
      _ ≤ ∑ _u ∈ P, (1 : ℝ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          set val := ‖fourierCoeff (mulDeriv u.fst g) (zmodPiChar u.snd)‖
          have hsub :
              (univ.filter fun k : Fin K => tGrid k ≤ val ∧ val < tGrid k + ξ).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
            have h1 := (mem_filter.mp hk₁).2
            have h2 := (mem_filter.mp hk₂).2
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have hle : (k₁.val : ℝ) + 1 ≤ k₂.val := by cast_linarith [hlt]
              dsimp only [tGrid] at h1 h2; nlinarith
            · have hle : (k₂.val : ℝ) + 1 ≤ k₁.val := by cast_linarith [hgt]
              dsimp only [tGrid] at h1 h2; nlinarith
          simpa [Finset.sum_boole] using (Nat.cast_le (α := ℝ)).mpr hsub
      _ = (P.card : ℝ) := by simp
  have hP := card_large_deriv_fourier_pairs_le hg (pow_pos hτ 4)
  have hP' : (P.card : ℝ) ≤ (2 : ℝ) ^ n / τ ^ 8 := by
    have hpow : (τ ^ 4) ^ 2 = τ ^ 8 := by ring
    rwa [hpow] at hP
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  calc (∑ k : Fin K, ((goodDerivSet g L (tGrid k) \ goodDerivSet g L (tGrid k + ξ)).card : ℝ)) /
        (K : ℝ)
      ≤ ((2 : ℝ) ^ n / τ ^ 8) / (K : ℝ) := div_le_div_of_nonneg_right (hsum_le.trans hP') hK0.le
    _ = (2 : ℝ) ^ n / (τ ^ 8 * (K : ℝ)) := by rw [div_div]

/-- Nonzero Fourier coefficient of `indicatorC A` in terms of the `±1`-valued sign indicator
`χ_A(x) = if x ∈ A then -1 else 1`: `(𝔼_x (-1)^{x · y} χ_A(x))² = 4 ‖f̂_A(y)‖²` for `y ≠ 0`. -/
private theorem sq_sign_expect_eq_four_mul_fourierCoeff_indicatorC {n : ℕ}
    (A : Finset (Fin n → ZMod 2)) {y : Fin n → ZMod 2} (hy : y ≠ 0) :
    (𝔼 x : Fin n → ZMod 2, (zmod2Sign (dotProduct x y) : ℝ) * (if x ∈ A then (-1 : ℝ) else 1)) ^ 2 =
      4 * ‖fourierCoeff (indicatorC A) (zmodPiChar y)‖ ^ 2 := by
  classical
  let χA : (Fin n → ZMod 2) → ℝ := fun x => if x ∈ A then -1 else 1
  set χHat : ℝ := 𝔼 x : Fin n → ZMod 2, (zmod2Sign (dotProduct x y) : ℝ) * χA x
  have hfc : fourierCoeff (indicatorC A) (zmodPiChar y) = ((-χHat / 2 : ℝ) : ℂ) := by
    rw [fourierCoeff_zmod2_eq]
    have horth : (𝔼 x : Fin n → ZMod 2, zmod2SignC (dotProduct y x)) = 0 := by
      have hrew : (𝔼 x : Fin n → ZMod 2, zmod2SignC (dotProduct y x)) =
          𝔼 x : Fin n → ZMod 2, zmod2SignC (∑ j : Fin n, x j * y j) :=
        Finset.expect_congr rfl fun _ _ => by rw [dotProduct_comm]; rfl
      rw [hrew, expect_zmod2SignC_linComb y, ite_eq_right]
      intro hall; exact hy (funext hall)
    have hχC : ((χHat : ℝ) : ℂ) =
        𝔼 x : Fin n → ZMod 2, zmod2SignC (dotProduct y x) * ((χA x : ℝ) : ℂ) := by
      simp only [χHat, Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_natCast]
      exact congrArg (· / _) (Finset.sum_congr rfl fun x _ => by rw [dotProduct_comm x y]; rfl)
    have hrel : ∀ x : Fin n → ZMod 2, indicatorC A x * zmod2SignC (dotProduct y x) =
        (1 / 2 : ℂ) * zmod2SignC (dotProduct y x) -
        (1 / 2 : ℂ) * (zmod2SignC (dotProduct y x) * ((χA x : ℝ) : ℂ)) := fun x => by
      by_cases hx : x ∈ A
      · simp [indicatorC, χA, hx]; ring
      · simp [indicatorC, χA, hx]
    simp_rw [hrel]
    rw [Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.mul_expect, horth, ← hχC]
    push_cast
    ring
  rw [hfc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- **Lemma 5.8 (`lem:step3`) of TR26-360 — Noisy quantum Goldreich–Levin Fourier probability
approximation and subspace extraction via Layer A `robust_linear_bogolyubov`**:
given `A₀ ⊆ A ⊆ A₁` with `|A₁ \ A₀| ≤ 2 η · 2ⁿ`, acceptance probabilities `pAcc x ∈ [0, 1]`
satisfying `pAcc x ≥ 1 - η` on `A₀` and `pAcc x ≤ η` off `A₁`, the quantum GL Fourier amplitude
`β_y = 𝔼_x (-1)^{x · y} (1 - 2 pAcc x)` satisfies `|β_y² - 4 ‖f̂_A(y)‖²| ≤ 12 η` for all `y ≠ 0`;
moreover, any `R` capturing `{r ≠ 0 | ‖f̂_A(r)‖ ≥ α^(3/2)} ⊆ R ⊆ {r ≠ 0 | ‖f̂_A(r)‖ ≥ α^(3/2)/2}`
yields `U = annihilatorSubmodule R` of dimension `≥ n - 4 / α³` robustly contained in `4 A`. -/
theorem noisy_gl_step3_subspace {n : ℕ} (A₀ A A₁ : Finset (Fin n → ZMod 2))
    {α η : ℝ} (hα0 : 0 < α) (hη0 : 0 ≤ η)
    (hA : α * (2 : ℝ) ^ n ≤ (A.card : ℝ))
    (hsub0 : A₀ ⊆ A) (hsub1 : A ⊆ A₁)
    (hdiff : ((A₁ \ A₀).card : ℝ) ≤ 2 * η * (2 : ℝ) ^ n)
    (pAcc : (Fin n → ZMod 2) → ℝ)
    (hp_bdd : ∀ x, 0 ≤ pAcc x ∧ pAcc x ≤ 1)
    (hp0 : ∀ x ∈ A₀, 1 - η ≤ pAcc x)
    (hp1 : ∀ x, x ∉ A₁ → pAcc x ≤ η)
    (R : Finset (Fin n → ZMod 2))
    (hR_lo : ∀ r : Fin n → ZMod 2, r ≠ 0 →
      α ^ ((3 : ℝ) / 2) ≤ ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ → r ∈ R)
    (hR_hi : ∀ r ∈ R,
      r ≠ 0 ∧ α ^ ((3 : ℝ) / 2) / 2 ≤ ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖) :
    (∀ y : Fin n → ZMod 2, y ≠ 0 →
      let βy : ℝ := 𝔼 x : Fin n → ZMod 2,
        (zmod2Sign (dotProduct x y) : ℝ) * (1 - 2 * pAcc x)
      |βy ^ 2 - 4 * ‖fourierCoeff (indicatorC A) (zmodPiChar y)‖ ^ 2| ≤ 12 * η) ∧
    ((n : ℝ) - 4 / α ^ 3 ≤ (Module.finrank (ZMod 2) (annihilatorSubmodule R) : ℝ)) ∧
    (∀ u ∈ annihilatorSubmodule R, α ^ 5 * (2 : ℝ) ^ (3 * n) ≤ (fourSumCount A u : ℝ)) := by
  classical
  have hrob := robust_linear_bogolyubov A hα0 hA R hR_lo hR_hi
  refine ⟨fun y hy => ?_, hrob.1, hrob.2⟩
  intro βy
  let χA : (Fin n → ZMod 2) → ℝ := fun x => if x ∈ A then -1 else 1
  set χHat : ℝ := 𝔼 x : Fin n → ZMod 2, (zmod2Sign (dotProduct x y) : ℝ) * χA x
  have hsign : ∀ x : Fin n → ZMod 2, |(zmod2Sign (dotProduct x y) : ℝ)| = 1 := fun x => by
    rcases ZMod.eq_zero_or_one (dotProduct x y) with h | h <;> simp [h, zmod2Sign]
  have hpt : ∀ x : Fin n → ZMod 2,
      |(1 - 2 * pAcc x) - χA x| ≤ 2 * η + if x ∈ A₁ \ A₀ then (2 : ℝ) else 0 := fun x => by
    by_cases hx0 : x ∈ A₀
    · have hnot : x ∉ A₁ \ A₀ := fun h => (mem_sdiff.mp h).2 hx0
      rw [ite_eq_right hnot, add_zero]
      simp only [χA, ite_eq_left (hsub0 hx0), abs_le]
      constructor <;> linarith [(hp_bdd x).2, hp0 x hx0]
    · by_cases hx1 : x ∈ A₁
      · rw [ite_eq_left (mem_sdiff.mpr ⟨hx1, hx0⟩)]
        dsimp only [χA]
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith [(hp_bdd x).1, (hp_bdd x).2]
      · have hnot : x ∉ A₁ \ A₀ := fun h => hx1 (mem_sdiff.mp h).1
        rw [ite_eq_right hnot, add_zero]
        simp only [χA, ite_eq_right (fun h => hx1 (hsub1 h)), abs_le]
        constructor <;> linarith [(hp_bdd x).1, hp1 x hx1]
  have habs_exp : ∀ (h : (Fin n → ZMod 2) → ℝ), |𝔼 x : Fin n → ZMod 2, h x| ≤
      𝔼 x : Fin n → ZMod 2, |h x| := fun h => by
    simpa [Real.norm_eq_abs] using RCLike.norm_expect_le (K := ℝ) (s := univ) (f := h)
  have hdiff_β : |βy - χHat| ≤ 6 * η := by
    have hsub_eq : βy - χHat = 𝔼 x : Fin n → ZMod 2,
        (zmod2Sign (dotProduct x y) : ℝ) * ((1 - 2 * pAcc x) - χA x) := by
      rw [← Finset.expect_sub_distrib]
      exact Finset.expect_congr rfl fun _ _ => by ring
    rw [hsub_eq]
    calc |𝔼 x : Fin n → ZMod 2, (zmod2Sign (dotProduct x y) : ℝ) * ((1 - 2 * pAcc x) - χA x)|
        ≤ 𝔼 x : Fin n → ZMod 2,
            |(zmod2Sign (dotProduct x y) : ℝ) * ((1 - 2 * pAcc x) - χA x)| := habs_exp _
      _ ≤ 𝔼 x : Fin n → ZMod 2, (2 * η + if x ∈ A₁ \ A₀ then (2 : ℝ) else 0) :=
          Finset.expect_le_expect fun x _ => by rw [abs_mul, hsign, one_mul]; exact hpt x
      _ = 2 * η + 2 * (((A₁ \ A₀).card : ℝ) / (2 : ℝ) ^ n) := by
          rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
            Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, ZMod.card,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hflt : (univ.filter fun x => x ∈ A₁ \ A₀) = A₁ \ A₀ := by ext x; simp
          rw [hflt]
          push_cast
          ring
      _ ≤ 6 * η := by linarith [(div_le_iff₀ (by positivity)).mpr hdiff]
  have hχHat := sq_sign_expect_eq_four_mul_fourierCoeff_indicatorC A hy
  have hβ_le : |βy| ≤ 1 := by
    refine (habs_exp _).trans ((Finset.expect_le_expect fun x _ => ?_).trans_eq
      (Finset.expect_const Finset.univ_nonempty (1 : ℝ)))
    rw [abs_mul, hsign, one_mul, abs_le]
    constructor <;> linarith [(hp_bdd x).1, (hp_bdd x).2]
  have hχ_le : |χHat| ≤ 1 := by
    dsimp only [χHat]
    refine (habs_exp _).trans ((Finset.expect_le_expect fun x _ => ?_).trans_eq
      (Finset.expect_const Finset.univ_nonempty (1 : ℝ)))
    rw [abs_mul]
    have hs : |(zmod2Sign (dotProduct x y) : ℝ)| = 1 := by
      rcases ZMod.eq_zero_or_one (dotProduct x y) with h | h <;> simp [h, zmod2Sign]
    have hc : |χA x| = 1 := by
      dsimp only [χA]
      split_ifs <;> norm_num
    rw [hs, hc, one_mul]
  rw [← hχHat, show βy ^ 2 - χHat ^ 2 = (βy + χHat) * (βy - χHat) by ring, abs_mul]
  have hsum_le2 : |βy + χHat| ≤ 2 := (abs_add_le βy χHat).trans (by linarith)
  calc |βy + χHat| * |βy - χHat| ≤ 2 * (6 * η) :=
        mul_le_mul hsum_le2 hdiff_β (abs_nonneg _) (by norm_num)
    _ = 12 * η := by ring

/-- **Step 4 (`lem:step4`) structural lemma**: if `U` is a proper subspace of `V = π₁(L)`, then
`T = L ∩ (U × 𝔽₂ⁿ)` is a proper subspace of `L`. -/
theorem basis_completion_proper_subspace {n : ℕ}
    (L : Submodule (ZMod 2) (PauliVec n))
    (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hproper : ∃ u ∈ L, u.fst ∉ U) :
    let T : Submodule (ZMod 2) (PauliVec n) :=
      L ⊓ Submodule.comap (LinearMap.fst (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) U
    T < L := by
  intro T
  refine lt_of_le_of_ne inf_le_left fun heq => ?_
  obtain ⟨u, huL, huU⟩ := hproper
  have huT : u ∈ T := heq ▸ huL
  exact huU huT.2

/-! ### Part 5: Explicit Non-Classical Quadratic Integration (`lem:integration`, §5.5) -/

/-- Explicit basis-indexed non-classical quadratic phase integrating a symmetric linear map `M`
on a subspace `W ≤ 𝔽₂ⁿ` with basis `b : Basis (Fin k) (ZMod 2) W` (TR26-360 Lemma 5.8):
`ψ₀(x) = (-1)^{∑_{i < j} c_{i,j} x'_i x'_j} · i^{|x · M x|}` where
`c_{i,j} = b_i · M b_j + (b_i · M b_i)(b_j · M b_j)`. -/
noncomputable def symBilinIntegrate {n k : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (b : Basis (Fin k) (ZMod 2) W)
    (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (x : W) : ℂ :=
  let c : Fin k → Fin k → ZMod 2 := fun i j =>
    dotProduct (b i).val (M (b j).val) +
      dotProduct (b i).val (M (b i).val) * dotProduct (b j).val (M (b j).val)
  zmod2SignC (∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i < j),
    c i j * b.repr x i * b.repr x j) *
  quarterPhase (dotProduct x.val (M x.val))

/-- Basis decomposition of a symmetric bilinear form `(u, v) ↦ u · M v` on a subspace `W ≤ 𝔽₂ⁿ`:
the diagonal `L(w) = w · M w` is linear on `W`, and with off-diagonal coefficients
`c_{i,j} = b_i · M b_j + L(b_i) L(b_j)`,
`∑_{i < j} c_{i,j} (u_i v_j + v_i u_j) + L(u) L(v) = u · M v`. -/
private theorem symBilin_basis_decomp {n k : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (b : Basis (Fin k) (ZMod 2) W)
    (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (hsym : ∀ u ∈ W, ∀ v ∈ W, dotProduct u (M v) = dotProduct v (M u)) (u v : W) :
    let L : W → ZMod 2 := fun w => dotProduct w.val (M w.val)
    let c : Fin k → Fin k → ZMod 2 := fun i j =>
      dotProduct (b i).val (M (b j).val) + L (b i) * L (b j)
    (∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i < j),
      c i j * (b.repr u i * b.repr v j + b.repr v i * b.repr u j)) + L u * L v =
      dotProduct u.val (M v.val) := by
  intro L c
  have hL_add : ∀ w₁ w₂ : W, L (w₁ + w₂) = L w₁ + L w₂ := fun w₁ w₂ => by
    dsimp only [L]
    simp only [Submodule.coe_add, map_add, add_dotProduct, dotProduct_add,
      hsym w₂.val w₂.property w₁.val w₁.property]
    linear_combination CharTwo.add_self_eq_zero (dotProduct w₁.val (M w₂.val))
  have hL_eval : ∀ w : W, L w = ∑ i : Fin k, b.repr w i * L (b i) := fun w => by
    conv_lhs => rw [← b.sum_repr w]
    induction (univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp [L]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hL_add, ih]
      congr 1; rcases ZMod.eq_zero_or_one (b.repr w a) with h | h <;> simp [L, h]
  have hdot : dotProduct u.val (M v.val) =
      ∑ i : Fin k, ∑ j : Fin k,
        dotProduct (b i).val (M (b j).val) * (b.repr u i * b.repr v j) := by
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hLprod : L u * L v =
      ∑ i : Fin k, ∑ j : Fin k, L (b i) * L (b j) * (b.repr u i * b.repr v j) := by
    rw [hL_eval u, hL_eval v, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hlt_gt : (∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i < j),
        c i j * (b.repr u i * b.repr v j + b.repr v i * b.repr u j)) =
      ∑ i : Fin k, ∑ j : Fin k, if i ≠ j then c i j * (b.repr u i * b.repr v j) else 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    simp_rw [Finset.sum_filter]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun j _ => ?_))
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
    · simp
    · have hsc : c j i = c i j := by
        simp only [c, hsym (b j).val (b j).property (b i).val (b i).property, mul_comm (L (b j))]
      simp only [hgt, ne_eq, hgt.ne', not_false_eq_true, not_lt.mpr hgt.le, ↓reduceIte, zero_add,
        hsc]
      ring
  rw [hlt_gt, hLprod, hdot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib.symm.trans
    (Finset.sum_congr rfl fun j _ => ?_))
  by_cases hij : i = j
  · subst hij; rcases ZMod.eq_zero_or_one (L (b i)) with h | h <;> simp [L, h]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, c]
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination (L (b i) * L (b j) * (b.repr u i * b.repr v j)) * h2

/-- **Lemma 5.8 (`lem:integration`) of TR26-360**: for any self-adjoint linear map `M` on `W`
(`∀ u v ∈ W, u · M v = v · M u`) and any basis `b` of `W`, the explicit phase
`ψ₀ = symBilinIntegrate W b M` satisfies `Δ_u Δ_v ψ₀(x) = (-1)^{u · M v}` for all `x, u, v ∈ W`. -/
theorem mulDeriv_mulDeriv_symBilinIntegrate {n k : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (b : Basis (Fin k) (ZMod 2) W)
    (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (hsym : ∀ u ∈ W, ∀ v ∈ W, dotProduct u (M v) = dotProduct v (M u))
    (x u v : W) :
    mulDeriv u (mulDeriv v (symBilinIntegrate W b M)) x =
      zmod2SignC (dotProduct u.val (M v.val)) := by
  let L : W → ZMod 2 := fun w => dotProduct w.val (M w.val)
  have hL_add : ∀ w₁ w₂ : W, L (w₁ + w₂) = L w₁ + L w₂ := fun w₁ w₂ => by
    dsimp only [L]
    simp only [Submodule.coe_add, map_add, add_dotProduct, dotProduct_add,
      hsym w₂.val w₂.property w₁.val w₁.property]
    linear_combination CharTwo.add_self_eq_zero (dotProduct w₁.val (M w₂.val))
  let c : Fin k → Fin k → ZMod 2 := fun i j =>
    dotProduct (b i).val (M (b j).val) + L (b i) * L (b j)
  let q : W → ZMod 2 := fun w =>
    ∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i < j), c i j * b.repr w i * b.repr w j
  have hqp2 : (quarterPhase (L (x + u + v)) * conj (quarterPhase (L (x + u)))) *
        conj (quarterPhase (L (x + v)) * conj (quarterPhase (L x))) =
      zmod2SignC (L u * L v) := by
    rw [hL_add (x + u) v, quarterPhase_mul_conj, hL_add x v, quarterPhase_mul_conj,
      map_mul, zmod2SignC_conj, hL_add x u]
    have hnorm : quarterPhase (L v) * conj (quarterPhase (L v)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_quarterPhase]; norm_num
    calc quarterPhase (L v) * zmod2SignC ((L x + L u) * L v) *
          (conj (quarterPhase (L v)) * zmod2SignC (L x * L v))
        = (quarterPhase (L v) * conj (quarterPhase (L v))) *
            zmod2SignC ((L x + L u) * L v + L x * L v) := by rw [zmod2SignC_add]; ring
      _ = zmod2SignC (L u * L v) := by
          rw [hnorm, one_mul]; congr 1
          have h2 : (L x + L u) * L v + L x * L v = L u * L v + (L x * L v + L x * L v) := by ring
          rw [h2, CharTwo.add_self_eq_zero, add_zero]
  have hq2 : q (x + u + v) + q (x + u) + q (x + v) + q x =
      ∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i < j),
        c i j * (b.repr u i * b.repr v j + b.repr v i * b.repr u j) := by
    dsimp only [q]
    simp only [← Finset.sum_add_distrib, map_add, add_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination
      (c i j * (b.repr x i * b.repr x j * 2 + b.repr x i * b.repr u j +
        b.repr x i * b.repr v j + b.repr u i * b.repr x j + b.repr v i * b.repr x j +
        b.repr u i * b.repr u j + b.repr v i * b.repr v j)) * h2
  have hbilin := symBilin_basis_decomp W b M hsym u v
  simp only [mulDeriv_apply, symBilinIntegrate, map_mul, zmod2SignC_conj]
  change (zmod2SignC (q (x + u + v)) * quarterPhase (L (x + u + v))) *
      (zmod2SignC (q (x + u)) * conj (quarterPhase (L (x + u)))) *
      ((zmod2SignC (q (x + v)) * conj (quarterPhase (L (x + v)))) *
        (zmod2SignC (q x) * conj (conj (quarterPhase (L x))))) = _
  calc _ = zmod2SignC (q (x + u + v) + q (x + u) + q (x + v) + q x) *
          ((quarterPhase (L (x + u + v)) * conj (quarterPhase (L (x + u)))) *
            conj (quarterPhase (L (x + v)) * conj (quarterPhase (L x)))) := by
        simp only [zmod2SignC_add, map_mul, Complex.conj_conj]; ring
    _ = zmod2SignC ((q (x + u + v) + q (x + u) + q (x + v) + q x) + L u * L v) := by
        rw [hqp2, ← zmod2SignC_add]
    _ = zmod2SignC (dotProduct u.val (M v.val)) := by rw [hq2, hbilin]

/-! ### Part 6: Stabilizer-to-Quadratic Conversion (`lem:quad-query`) and Ascent (`thm:QGL`) -/

/-- **Non-classical to classical quadratic correlation bound (TR26-360 §5.6)**:
for any `g : V → ℂ` and `c : Fin n → ZMod 2`,
`|𝔼_{y ∈ V} g(y) conj(quarterPhase (c · y))|² ≤`
`|𝔼_{y ∈ V} g(y)|² + |𝔼_{y ∈ V} g(y) (-1)^{c·y}|²`. -/
private theorem nonclassical_to_classical_quad_corr {n : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype V] (g : V → ℂ) (c : Fin n → ZMod 2) :
    ‖𝔼 y : V, g y * conj (quarterPhase (dotProduct c y.val))‖ ^ 2 ≤
      ‖𝔼 y : V, g y‖ ^ 2 + ‖𝔼 y : V, g y * zmod2SignC (dotProduct c y.val)‖ ^ 2 := by
  have hdec : ∀ a : ZMod 2,
      conj (quarterPhase a) = ((1 - Complex.I) / 2) + ((1 + Complex.I) / 2) * zmod2SignC a := by
    intro a; rw [quarterPhase_eq_classical]; simp [Complex.conj_I, map_ofNat]; ring
  have hrew : (𝔼 y : V, g y * conj (quarterPhase (dotProduct c y.val))) =
      ((1 - Complex.I) / 2) * (𝔼 y : V, g y) +
      ((1 + Complex.I) / 2) * (𝔼 y : V, g y * zmod2SignC (dotProduct c y.val)) := by
    rw [Finset.expect_congr rfl fun y _ => show g y * conj (quarterPhase (dotProduct c y.val)) =
        ((1 - Complex.I) / 2) * g y + ((1 + Complex.I) / 2) *
          (g y * zmod2SignC (dotProduct c y.val)) by rw [hdec]; ring,
      Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
  rw [hrew]
  set A : ℂ := 𝔼 y : V, g y
  set B : ℂ := 𝔼 y : V, g y * zmod2SignC (dotProduct c y.val)
  have h1m : ‖(1 - Complex.I) / 2‖ ^ 2 = 1 / 2 := by
    rw [← Complex.normSq_eq_norm_sq, map_div₀, Complex.normSq_apply]; norm_num
  have h1p : ‖(1 + Complex.I) / 2‖ ^ 2 = 1 / 2 := by
    rw [← Complex.normSq_eq_norm_sq, map_div₀, Complex.normSq_apply]; norm_num
  calc ‖((1 - Complex.I) / 2) * A + ((1 + Complex.I) / 2) * B‖ ^ 2
      ≤ (‖(1 - Complex.I) / 2‖ * ‖A‖ + ‖(1 + Complex.I) / 2‖ * ‖B‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])) 2
    _ ≤ (‖(1 - Complex.I) / 2‖ ^ 2 + ‖(1 + Complex.I) / 2‖ ^ 2) * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
        nlinarith [sq_nonneg (‖(1 - Complex.I) / 2‖ * ‖B‖ - ‖(1 + Complex.I) / 2‖ * ‖A‖)]
    _ = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by rw [h1m, h1p]; ring

/-- Every linear functional `x ↦ c · x` over `𝔽₂ⁿ` has Boolean algebraic degree at most `1`. -/
private theorem boolAlgDeg_dotProduct_le_one {n : ℕ} (c : Fin n → ZMod 2) :
    boolAlgDeg (fun x : Fin n → ZMod 2 => dotProduct c x) ≤ 1 := by
  change boolAlgDeg (fun x : Fin n → ZMod 2 => ∑ j ∈ univ, c j * x j) ≤ 1
  induction (univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using (boolAlgDeg_const (n := n) (0 : ZMod 2)).le.trans (Nat.zero_le 1)
  | @insert a s ha ih =>
    have heq : (fun x : Fin n → ZMod 2 => ∑ j ∈ insert a s, c j * x j) =
        (fun x => c a * x a) + fun x => ∑ j ∈ s, c j * x j := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]
    refine (boolAlgDeg_add_le _ _).trans (max_le ?_ ih)
    rcases ZMod.eq_zero_or_one (c a) with h | h
    · simp [h, boolAlgDeg_const]
    · simpa [h] using boolAlgDeg_coord_le_one a

/-- Exact `L²` inner-product reduction of a stabilizer state supported on a coset `w + V`:
`2^{-(n - dim V)/2} · ‖innerF2 f φ‖ =`
`(|V| / 2^n) · ‖𝔼_{u ∈ V} f(w + u) (-1)^{q₀ u} conj(i^{|c·u|})‖`. -/
private theorem norm_innerF2_coset_stabilizer {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype V] [DecidablePred fun y => y ∈ V]
    (w c : Fin n → ZMod 2) (q₀ : (Fin n → ZMod 2) → ZMod 2) :
    let d := Module.finrank (ZMod 2) V
    let φ : (Fin n → ZMod 2) → ℂ := fun x =>
      if x + w ∈ V then
        ((Real.sqrt ((2 : ℝ) ^ (n - d)) : ℝ) : ℂ) *
          zmod2SignC (q₀ (x + w)) * quarterPhase (dotProduct c (x + w))
      else 0
    (1 / Real.sqrt ((2 : ℝ) ^ (n - d))) * ‖innerF2 f φ‖ =
      ((Fintype.card V : ℝ) / (2 : ℝ) ^ n) *
        ‖𝔼 u : V, f (w + u.val) * zmod2SignC (q₀ u.val) *
          conj (quarterPhase (dotProduct c u.val))‖ := by
  intro d φ
  set Ssum : ℂ := ∑ u : V, f (w + u.val) * zmod2SignC (q₀ u.val) *
    conj (quarterPhase (dotProduct c u.val))
  have hshift : (∑ x : Fin n → ZMod 2, f x * conj (φ x)) =
      ((Real.sqrt ((2 : ℝ) ^ (n - d)) : ℝ) : ℂ) * Ssum := by
    rw [Fintype.sum_equiv (Equiv.addRight w) _ (fun u => if u ∈ V then
        ((Real.sqrt ((2 : ℝ) ^ (n - d)) : ℝ) : ℂ) *
          (f (w + u) * zmod2SignC (q₀ u) * conj (quarterPhase (dotProduct c u))) else 0)
      (fun x => by
        simp only [Equiv.coe_addRight, φ]
        have hw : w + (x + w) = x := by
          ext i; simp only [Pi.add_apply]; linear_combination CharTwo.add_self_eq_zero (w i)
        by_cases hx : x + w ∈ V
        · simp only [hx, ↓reduceIte, hw, map_mul, Complex.conj_ofReal, zmod2SignC_conj]; ring
        · simp [hx]),
      ← Finset.sum_filter, ← Finset.mul_sum]
    exact congrArg _ (Finset.sum_bij (fun u hu => ⟨u, (mem_filter.mp hu).2⟩)
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u _ => ⟨u.val, mem_filter.mpr ⟨mem_univ _, u.property⟩, Subtype.ext rfl⟩)
      (fun _ _ => rfl))
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hspos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ (n - d)) := by positivity
  rw [innerF2, Fintype.expect_eq_sum_div_card, hshift, Fintype.expect_eq_sum_div_card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, norm_div, norm_div, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hspos.le, Complex.norm_natCast, Complex.norm_natCast,
    Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  rfl

/-- **Lemma 5.10 (`lem:quad-query`) of TR26-360 — Converting a correlating stabilizer state into a
global classical quadratic polynomial**:
given any `f : 𝔽₂ⁿ → ℂ` and any stabilizer state
`φ(x) = 2^{(n - dim V)/2} · 1_{w + V}(x) · (-1)^{q₀(x + w)} · i^{|c · (x + w)|}`
with `nc = 0` if `c = 0` and `nc = 1` otherwise, there exists a global quadratic `q : 𝔽₂ⁿ → 𝔽₂`
(`boolAlgDeg q ≤ 2`) with
`|𝔼_x f(x) (-1)^{q(x)}| ≥ 2^{-(n - dim V + nc)/2} · |⟨f, φ⟩|`. -/
theorem stabilizer_to_classical_quad_corr {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred fun y => y ∈ V]
    (w c : Fin n → ZMod 2) {q₀ : (Fin n → ZMod 2) → ZMod 2} (hq₀ : boolAlgDeg q₀ ≤ 2) :
    let d := Module.finrank (ZMod 2) V
    let nc : ℕ := if c = 0 then 0 else 1
    let φ : (Fin n → ZMod 2) → ℂ := fun x =>
      if x + w ∈ V then
        ((Real.sqrt ((2 : ℝ) ^ (n - d)) : ℝ) : ℂ) *
          zmod2SignC (q₀ (x + w)) * quarterPhase (dotProduct c (x + w))
      else 0
    ∃ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 ∧
      (1 / Real.sqrt ((2 : ℝ) ^ (n - d + nc))) * ‖innerF2 f φ‖ ≤
        ‖𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (q x)‖ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro d nc φ
  -- Step 1: classicalize on `V` (picking `q₀` or `q₀ + c · x`).
  have hclass : ∃ q₁ : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q₁ ≤ 2 ∧
      (1 / Real.sqrt ((2 : ℝ) ^ nc)) *
        ‖𝔼 u : V, f (w + u.val) * zmod2SignC (q₀ u.val) *
          conj (quarterPhase (dotProduct c u.val))‖ ≤
      ‖𝔼 u : V, f (w + u.val) * zmod2SignC (q₁ u.val)‖ := by
    by_cases hc0 : c = 0
    · refine ⟨q₀, hq₀, ?_⟩
      have hq0 : quarterPhase 0 = 1 := by rw [quarterPhase_eq_classical, zmod2SignC_zero]; ring
      simp [nc, hc0, hq0]
    · have hnc1 : nc = 1 := by simp [nc, hc0]
      have hnc_bound := nonclassical_to_classical_quad_corr V
        (fun u : V => f (w + u.val) * zmod2SignC (q₀ u.val)) c
      set A := ‖𝔼 u : V, f (w + u.val) * zmod2SignC (q₀ u.val)‖
      set B := ‖𝔼 u : V, f (w + u.val) * zmod2SignC (q₀ u.val) *
        zmod2SignC (dotProduct c u.val)‖
      set M := ‖𝔼 u : V, f (w + u.val) * zmod2SignC (q₀ u.val) *
        conj (quarterPhase (dotProduct c u.val))‖
      have hmax : (1 / Real.sqrt 2) * M ≤ max A B := by
        refine (sq_le_sq₀ (by positivity) (le_trans (norm_nonneg _) (le_max_left A B))).mp ?_
        have hA := pow_le_pow_left₀ (norm_nonneg _) (le_max_left A B) 2
        have hB := pow_le_pow_left₀ (norm_nonneg _) (le_max_right A B) 2
        rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
        linarith
      rcases le_total B A with hBA | hAB
      · exact ⟨q₀, hq₀, by rw [hnc1, pow_one]; exact hmax.trans_eq (max_eq_left hBA)⟩
      · refine ⟨fun x => q₀ x + dotProduct c x,
          (boolAlgDeg_add_le _ _).trans (max_le hq₀ ((boolAlgDeg_dotProduct_le_one c).trans
            (by decide))), ?_⟩
        rw [hnc1, pow_one, show ‖𝔼 u : V, f (w + u.val) *
            zmod2SignC (q₀ u.val + dotProduct c u.val)‖ = B from
          congrArg norm (Finset.expect_congr rfl fun u _ => by rw [zmod2SignC_add]; ring)]
        exact hmax.trans_eq (max_eq_right hAB)
  obtain ⟨q₁, hq₁, hcorr₁⟩ := hclass
  -- Step 2: extend from coset `w + V` to `𝔽₂ⁿ` via Layer A's `extend_quad_corr_from_coset`.
  obtain ⟨q, hq, hcorr⟩ := extend_quad_corr_from_coset V f w hq₁ hcorr₁
  refine ⟨q, hq, ?_⟩
  have hcoef : (1 / Real.sqrt ((2 : ℝ) ^ (n - d + nc))) * ‖innerF2 f φ‖ =
      ((Fintype.card V : ℝ) / (2 : ℝ) ^ n) * ((1 / Real.sqrt ((2 : ℝ) ^ nc)) *
        ‖𝔼 u : V, f (w + u.val) * zmod2SignC (q₀ u.val) *
          conj (quarterPhase (dotProduct c u.val))‖) := by
    rw [pow_add, Real.sqrt_mul (by positivity), ← one_div_mul_one_div, mul_comm (1 / _), mul_assoc,
      norm_innerF2_coset_stabilizer f V w c q₀]
    ring
  rw [hcoef]
  exact hcorr

/-- **Algebraic ascent bound for TR26-360 Theorem 5.1 (`thm:QGL`, §5.7)**:
if `φ_t` is reached by `t` `γ`-ascent steps (`γ = 1 / 2 + ε ^ 2`, `0 < ε ≤ 1 / 4`) starting from
a max-correlating quadratic `p*` (`|⟨f, (-1)^{p*}⟩| = M*`), so that
`‖innerF2 f φ_t‖² ≥ γ^(-t) * M*²`, `t ≥ n - d + nc`, and `t * (2 ε²) ≤ ε / 2`, then converting
`φ_t` to a global quadratic `q` via `lem:quad-query` yields `|𝔼_x f(x) (-1)^{q(x)}| ≥ M* - ε / 2`.
(This proves the §5.7 algebraic ascent/conversion step; full quantum circuit complexity for
`thm:QGL` is tracked in `#18399`.) -/
theorem local_maximizer_ascent_quad_approx {n t : ℕ} {f : (Fin n → ZMod 2) → ℂ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred fun y => y ∈ V]
    (w c : Fin n → ZMod 2) {q₀ : (Fin n → ZMod 2) → ZMod 2} (hq₀ : boolAlgDeg q₀ ≤ 2)
    {Mstar ε : ℝ} (hM0 : 0 ≤ Mstar) (hM1 : Mstar ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (ht_ge : n - Module.finrank (ZMod 2) V + (if c = 0 then 0 else 1) ≤ t)
    (ht_le : (t : ℝ) * (2 * ε ^ 2) ≤ ε / 2)
    (hascent :
      let d := Module.finrank (ZMod 2) V
      let φ : (Fin n → ZMod 2) → ℂ := fun x =>
        if x + w ∈ V then
          ((Real.sqrt ((2 : ℝ) ^ (n - d)) : ℝ) : ℂ) *
            zmod2SignC (q₀ (x + w)) * quarterPhase (dotProduct c (x + w))
        else 0
      Mstar ^ 2 / (1 / 2 + ε ^ 2) ^ t ≤ ‖innerF2 f φ‖ ^ 2) :
    ∃ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 ∧
      Mstar - ε / 2 ≤ ‖𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (q x)‖ := by
  set d := Module.finrank (ZMod 2) V
  set nc : ℕ := if c = 0 then 0 else 1
  set φ : (Fin n → ZMod 2) → ℂ := fun x =>
    if x + w ∈ V then
      ((Real.sqrt ((2 : ℝ) ^ (n - d)) : ℝ) : ℂ) *
        zmod2SignC (q₀ (x + w)) * quarterPhase (dotProduct c (x + w))
    else 0
  obtain ⟨q, hq, hcorr⟩ := stabilizer_to_classical_quad_corr f V w c hq₀
  refine ⟨q, hq, ?_⟩
  have h1 : (1 / Real.sqrt ((2 : ℝ) ^ t)) * ‖innerF2 f φ‖ ≤
      ‖𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (q x)‖ := by
    refine le_trans ?_ hcorr
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht_ge)))
      (norm_nonneg _)
  have hsq : Mstar ^ 2 / (1 + 2 * ε ^ 2) ^ t ≤
      ((1 / Real.sqrt ((2 : ℝ) ^ t)) * ‖innerF2 f φ‖) ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]
    have hprod : (2 : ℝ) ^ t * (1 / 2 + ε ^ 2) ^ t = (1 + 2 * ε ^ 2) ^ t := by
      rw [← mul_pow]; congr 1; ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : Mstar ^ 2 ≤ ‖innerF2 f φ‖ ^ 2 * (1 / 2 + ε ^ 2) ^ t :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 2 + ε ^ 2) ^ t)).mp hascent
    have hmul2 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity)
    calc Mstar ^ 2 * (2 : ℝ) ^ t
        = (2 : ℝ) ^ t * Mstar ^ 2 := mul_comm _ _
      _ ≤ (2 : ℝ) ^ t * (‖innerF2 f φ‖ ^ 2 * (1 / 2 + ε ^ 2) ^ t) := hmul2
      _ = ‖innerF2 f φ‖ ^ 2 * ((2 : ℝ) ^ t * (1 / 2 + ε ^ 2) ^ t) := by ring
      _ = ‖innerF2 f φ‖ ^ 2 * (1 + 2 * ε ^ 2) ^ t := by rw [hprod]
  have hbern : (1 - ε / 2) ^ 2 * (1 + 2 * ε ^ 2) ^ t ≤ 1 := by
    have h1_exp : (1 + 2 * ε ^ 2) ^ t ≤ Real.exp ((t : ℝ) * (2 * ε ^ 2)) := by
      calc (1 + 2 * ε ^ 2) ^ t ≤ (Real.exp (2 * ε ^ 2)) ^ t :=
            pow_le_pow_left₀ (by positivity)
              (by simpa [add_comm] using Real.add_one_le_exp (2 * ε ^ 2)) t
        _ = Real.exp ((t : ℝ) * (2 * ε ^ 2)) := by rw [← Real.exp_natCast_mul]
    have h2_exp : Real.exp ((t : ℝ) * (2 * ε ^ 2)) ≤ Real.exp (ε / 2) :=
      Real.exp_le_exp.mpr ht_le
    have h3 : (1 - ε / 2) ^ 2 ≤ Real.exp (-(ε / 2)) := by
      have ha : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(ε / 2))
      have hb : (1 - ε / 2) ^ 2 ≤ 1 - ε / 2 := by nlinarith
      exact hb.trans ha
    calc (1 - ε / 2) ^ 2 * (1 + 2 * ε ^ 2) ^ t
        ≤ Real.exp (-(ε / 2)) * Real.exp (ε / 2) :=
          mul_le_mul h3 (h1_exp.trans h2_exp) (by positivity) (by positivity)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hlower : (1 - ε / 2) * Mstar ≤ (1 / Real.sqrt ((2 : ℝ) ^ t)) * ‖innerF2 f φ‖ := by
    refine (sq_le_sq₀ (by nlinarith) (by positivity)).mp ?_
    refine le_trans ?_ hsq
    rw [le_div_iff₀ (by positivity), mul_pow]
    calc (1 - ε / 2) ^ 2 * Mstar ^ 2 * (1 + 2 * ε ^ 2) ^ t
        = ((1 - ε / 2) ^ 2 * (1 + 2 * ε ^ 2) ^ t) * Mstar ^ 2 := by ring
      _ ≤ 1 * Mstar ^ 2 := mul_le_mul_of_nonneg_right hbern (sq_nonneg _)
      _ = Mstar ^ 2 := one_mul _
  have hMsub : Mstar - ε / 2 ≤ (1 - ε / 2) * Mstar := by nlinarith
  linarith

end Cslib.Complexity.Quantum.WorstToAverage
