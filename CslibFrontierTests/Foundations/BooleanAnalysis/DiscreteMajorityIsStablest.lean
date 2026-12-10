/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.DiscreteMajorityIsStablest
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Concrete Non-Vacuity Tests and Axiom Audit for `DiscreteMajorityIsStablest`

Instantiates the definitions and theorems of
`CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv` and
`CslibFrontier.Foundations.BooleanAnalysis.DiscreteMajorityIsStablest` on concrete Boolean
functions and Gaussian quantile regimes, verifying non-vacuity and checking axiom sets:

1. **Nontrivial `η_* ≤ 1 / 8` regime witness**: a non-constant small-amplitude perturbation
   `f(x) = 1/2 + 2⁻³⁰ signVal (x 0)` at `ρ = 1/2`, where `discreteMajorityIsStablest_poly` yields
   `Stab_{1/2}[f] ≤ 1/3 + 1/8` (strictly sharper than the trivial `1/3 + 1/4` bound);
2. **Disjoint-support two-function witness**: dictator on bit `0` vs. 3-bit majority on bits
   `1, 2, 3` in `Fin 4 → Bool`, where every common influence `√(Inf_i[f] Inf_i[g]) = 0` so
   `discreteTwoFunctionBorell_poly` yields literally zero additive error (`≤ 1/3`);
3. **Asymptotic balanced `Maj_{2m+1}` witness**: instantiating
   `discreteMajorityIsStablest_balanced_poly` at `ρ = 1/2` on `majority (2 * m + 1)` with explicit
   polynomial error `O((2m + 1)^{-1/20})`;
4. **Zero-`κ` small-`ρ` witness**: instantiating `discreteMajorityIsStablest_zeroKappa` at
   `ρ = 1/100`;
5. **Negative-`ρ` MAX-CUT witnesses**: instantiating `discreteMajorityIsStablest_neg_rho_poly`
   and `discreteMajorityIsStablest_neg_rho_zeroKappa` at `ρ = -1/2` (`Λ_{-1/2}(1/2, 1/2) = 1/6`);
6. **Polynomial noisy-influence witnesses**: instantiating
   `discreteMajorityIsStablest_stableInfluence_poly` and
   `discreteMajorityIsStablest_neg_rho_stableInfluence_poly` on `(1 + signVal (parityOn univ)) / 2`
   at `ρ = ±1/2`, `ε = 1/4`;
7. **Theorem 5 sharp fourth-order coefficient & ellipse witnesses**: verifying `(0, 0)` lies
   inside the positive ellipse, `(10, 10)` lies outside, and instantiating the sharp lower bound
   `le_of_twoPointBorellDefect_le_mul_sq_mul_sq`;
8. **`#print axioms` guards** for the public declarations of both modules.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.DiscreteMajorityIsStablest

open Cslib Cslib.BitString Finset ProbabilityTheory Real
open scoped BigOperators

theorem arccos_one_half : arccos (1 / 2) = π / 3 := by
  rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]

theorem arcsin_one_half : arcsin (1 / 2) = π / 6 := by
  rw [← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]

theorem two_div_pi_arcsin_half : 2 / π * arcsin (1 / 2) = 1 / 3 := by
  rw [arcsin_one_half]
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp [hpi]
  ring

theorem gaussianQuadrant_half : gaussianQuadrant (1 / 2) (1 / 2) (1 / 2) = 1 / 3 := by
  rw [gaussianQuadrant_half_half (by norm_num [abs_of_pos]), arccos_one_half]
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp [hpi]
  ring

theorem gaussianQuadrant_neg_half : gaussianQuadrant (-1 / 2) (1 / 2) (1 / 2) = 1 / 6 := by
  have h := gaussianQuadrant_neg (ρ := 1 / 2) (by norm_num [abs_of_pos])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (1 / 2)
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, gaussianQuadrant_half] at h
  linarith

theorem discreteBorellConst_half_le_two : discreteBorellConst (1 / 2) ≤ 2 := by
  unfold discreteBorellConst
  have hnum : ((1 / 2 : ℝ) / 2) ^ ((3 * (1 / 2 : ℝ) - 1) / (1 + 1 / 2)) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hden :
      (9 / 16 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ 2) ^ ((5 - 3 * (1 / 2 : ℝ)) / (2 * (1 + 1 / 2))) := by
    have h1 : (1 - (1 / 2 : ℝ) ^ 2) ^ (2 : ℝ) ≤
        (1 - (1 / 2 : ℝ) ^ 2) ^ ((5 - 3 * (1 / 2 : ℝ)) / (2 * (1 + 1 / 2))) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (1 - (1 / 2 : ℝ) ^ 2) ^ (2 : ℝ) = 9 / 16 := by norm_num
    linarith
  have hdiv : ((1 / 2 : ℝ) / 2) ^ ((3 * (1 / 2 : ℝ) - 1) / (1 + 1 / 2)) /
      (1 - (1 / 2 : ℝ) ^ 2) ^ ((5 - 3 * (1 / 2 : ℝ)) / (2 * (1 + 1 / 2))) ≤ 1 / (9 / 16) :=
    div_le_div₀ zero_le_one hnum (by norm_num) hden
  linarith

/-! ### 1. Nontrivial `η_* ≤ 1/8` regime witness for Theorem 1 -/

/-- Non-constant small-amplitude perturbation `f(x) = 1/2 + 2⁻³⁰ signVal (x 0)` at `ρ = 1/2`:
`discreteMajorityIsStablest_poly` yields `Stab_{1/2}[f] ≤ 1/3 + 1/8`, strictly below the trivial
`1/3 + 1/4` cap (witnessing the active nontrivial `η_* ≤ 1/8` optimization regime). -/
theorem nontrivial_eta_regime_witness :
    let f : (Fin 1 → Bool) → ℝ := fun x => 1 / 2 + (1 / 2 : ℝ) ^ 30 * signVal (x 0)
    f (fun _ => false) ≠ f (fun _ => true) ∧
      noiseStability (1 / 2) f ≤ 1 / 3 + 1 / 8 := by
  intro f
  refine ⟨by simp only [f, signVal]; norm_num, ?_⟩
  have hf : ∀ x : Fin 1 → Bool, f x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    simp only [f]
    cases x 0 <;> simp only [signVal] <;> constructor <;> norm_num
  have hmean : (𝔼 x : Fin 1 → Bool, f x) = 1 / 2 := by
    rw [Fin.expect_univ_cons_bool]
    simp only [f, Fin.cons_zero, signVal, Fintype.expect_const]
    norm_num
  have hinf : ∀ i : Fin 1, influence i f ≤ (1 / 2 : ℝ) ^ 60 := fun i => by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [influence, Fin.expect_univ_cons_bool]
    have hd : ∀ (b : Bool) (y : Fin 0 → Bool),
        derivative (0 : Fin 1) f (Fin.cons b y) = (1 / 2 : ℝ) ^ 30 := fun b y => by
      have hu1 : Function.update (Fin.cons (α := fun _ => Bool) b y) 0 false 0 = false := by simp
      have hu2 : Function.update (Fin.cons (α := fun _ => Bool) b y) 0 true 0 = true := by simp
      simp only [derivative, f, hu1, hu2, signVal]
      norm_num
    simp only [hd, Fintype.expect_const]
    norm_num
  have hmain := discreteMajorityIsStablest_poly (ρ := 1 / 2) (τ := (1 / 2 : ℝ) ^ 60)
    (by norm_num) (by norm_num) (by positivity) hf hinf
  rw [hmean, gaussianQuadrant_half] at hmain
  refine hmain.trans ?_
  have hA1 : (discreteBorellConst (1 / 2) / 16) ^ ((1 + (1 / 2 : ℝ)) / (6 - 2 * (1 / 2))) ≤ 1 := by
    have hApos := discreteBorellConst_pos (ρ := 1 / 2) (by norm_num) (by norm_num)
    have hA2 := discreteBorellConst_half_le_two
    exact Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
  have hτ : ((1 / 2 : ℝ) ^ 60) ^ ((1 - (1 / 2 : ℝ)) / (6 - 2 * (1 / 2))) = 1 / 64 := by
    rw [← Real.rpow_natCast (1 / 2 : ℝ) 60, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hτ]
  linarith

/-! ### 2. Disjoint-support two-function witness with literally zero additive error (`τ = 0`) -/

/-- Dictator on bit `0` and 3-bit majority on bits `1, 2, 3` in `Fin 4 → Bool` are both non-constant
`{0, 1}`-valued balanced functions, yet have zero common influence `√(Inf_i[f] Inf_i[g]) = 0` on
every bit; `discreteTwoFunctionBorell_poly` yields `𝔼[f · T_{1/2} g] ≤ 1 / 3` with zero error. -/
theorem disjoint_support_two_function_witness :
    let f : (Fin 4 → Bool) → ℝ := fun x => if x 0 then 0 else 1
    let g : (Fin 4 → Bool) → ℝ := fun x => (1 + signVal (majority 3 fun j => x j.succ)) / 2
    (∀ i : Fin 4, √(influence i f * influence i g) = 0) ∧
      𝔼 x, f x * noiseOp (1 / 2) g x ≤ 1 / 3 := by
  intro f g
  have hinf_f_succ : ∀ j : Fin 3, influence j.succ f = 0 := fun j => by
    rw [influence]
    have hd : ∀ x : Fin 4 → Bool, derivative j.succ f x = 0 := fun x => by
      simp only [derivative, f, Function.update_of_ne (Fin.succ_ne_zero j).symm, sub_self, zero_div]
    simp_rw [hd, zero_pow two_ne_zero]
    exact Fintype.expect_const 0
  have hinf_g_zero : influence (0 : Fin 4) g = 0 := by
    rw [influence]
    have hd : ∀ x : Fin 4 → Bool, derivative (0 : Fin 4) g x = 0 := fun x => by
      have h1 : (fun j : Fin 3 => Function.update x 0 false j.succ) = fun j => x j.succ :=
        funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
      have h2 : (fun j : Fin 3 => Function.update x 0 true j.succ) = fun j => x j.succ :=
        funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
      simp only [derivative, g, h1, h2, sub_self, zero_div]
    simp_rw [hd, zero_pow two_ne_zero]
    exact Fintype.expect_const 0
  have hcommon : ∀ i : Fin 4, √(influence i f * influence i g) = 0 := fun i =>
    Fin.cases (by rw [hinf_g_zero, mul_zero, Real.sqrt_zero])
      (fun j => by rw [hinf_f_succ j, zero_mul, Real.sqrt_zero]) i
  refine ⟨hcommon, ?_⟩
  have hf : ∀ x : Fin 4 → Bool, f x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    simp only [f]; cases x 0 <;> norm_num
  have hg : ∀ x : Fin 4 → Bool, g x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    simp only [g]; cases majority 3 (fun j => x j.succ) <;> simp only [signVal] <;> norm_num
  have hmean_f : (𝔼 x : Fin 4 → Bool, f x) = 1 / 2 := by
    rw [Fin.expect_univ_cons_bool]
    simp only [f, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fintype.expect_const]
    norm_num
  have hmean_g : (𝔼 x : Fin 4 → Bool, g x) = 1 / 2 := by
    rw [Fin.expect_univ_cons_bool]
    have hcons (b : Bool) :
        (𝔼 y : Fin 3 → Bool, g (Fin.cons b y)) =
          (1 + 𝔼 y : Fin 3 → Bool, signVal (majority 3 y)) / 2 := by
      simp only [g, Fin.cons_succ]
      rw [← expect_div, expect_add_distrib, Fintype.expect_const]
    have hmaj : (𝔼 y : Fin 3 → Bool, signVal (majority 3 y)) = 0 := by
      rw [← fourierCoeff_empty]
      exact fourierCoeff_signVal_majority_of_even 1 (by simp)
    rw [hcons false, hcons true, hmaj]
    norm_num
  have htwo := discreteTwoFunctionBorell_poly (ρ := 1 / 2) (τ := 0) (by norm_num) (by norm_num)
    le_rfl hf hg (fun i => (hcommon i).le)
  have hle := htwo.1.trans htwo.2
  rw [hmean_f, hmean_g, gaussianQuadrant_half, Real.zero_rpow (by norm_num), mul_zero, add_zero]
    at hle
  exact hle

/-! ### 3. Asymptotic balanced `Maj_{2m+1}` witness for Theorem 1 -/

private theorem sq_choose_two_mul_div_le (m : ℕ) :
    (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 ≤ 1 / (2 * m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hbinom : (m + 1) * (2 * (m + 1)).choose (m + 1) =
        2 * (2 * m + 1) * (2 * m).choose m := by
      have h1 : (2 * (m + 1)).choose (m + 1) =
          (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Nat.choose_succ_succ]
      have h2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1), show 2 * m + 1 - m = m + 1 by omega]
      have h3 : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose (m + 1) * (m + 1) :=
        Nat.add_one_mul_choose_eq (2 * m) m
      calc (m + 1) * (2 * (m + 1)).choose (m + 1)
          = (m + 1) * ((2 * m + 1).choose m + (2 * m + 1).choose m) := by rw [h1, h2]
        _ = 2 * ((2 * m + 1).choose (m + 1) * (m + 1)) := by rw [h2]; ring
        _ = 2 * (2 * m + 1) * (2 * m).choose m := by rw [← h3]; ring
    have hstep : (((2 * (m + 1)).choose (m + 1) : ℝ) / 4 ^ (m + 1)) =
        ((2 * (m : ℝ) + 1) / (2 * (m + 1))) * (((2 * m).choose m : ℝ) / 4 ^ m) := by
      have hbc : ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
        exact_mod_cast hbinom
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
      push_cast at hbc
      linarith
    rw [hstep, mul_pow]
    have h3 : (((2 * (m : ℝ) + 1) / (2 * (m + 1))) ^ 2 *
        (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2) ≤
        ((2 * (m : ℝ) + 1) / (2 * (m + 1))) ^ 2 * (1 / (2 * m + 1)) :=
      mul_le_mul_of_nonneg_left ih (sq_nonneg _)
    refine h3.trans ?_
    rw [div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith

private theorem influence_signVal_majority_le (m : ℕ) (i : Fin (2 * m + 1)) :
    influence i (fun x => signVal (majority (2 * m + 1) x)) ≤ 1 / √(2 * m + 1) := by
  have hinf : influence i (fun x => signVal (majority (2 * m + 1) x)) =
      ((2 * m).choose m : ℝ) / 4 ^ m := by
    rw [influence]
    have hsq : ∀ x : Fin (2 * m + 1) → Bool,
        derivative i (fun y => signVal (majority (2 * m + 1) y)) x ^ 2 =
          derivative i (fun y => signVal (majority (2 * m + 1) y)) x := fun x => by
      rw [derivative_signVal_majority]
      split_ifs <;> norm_num
    simp_rw [hsq]
    rw [← fourierCoeff_empty, fourierCoeff_derivative]
    simp [notMem_empty, insert_empty_eq, fourierCoeff_signVal_majority_singleton]
  rw [hinf]
  have hsq : (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 ≤ (1 / √(2 * m + 1)) ^ 2 := by
    conv_rhs => rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    exact sq_choose_two_mul_div_le m
  exact le_of_sq_le_sq hsq (by positivity)

/-- Every odd majority `Maj_{2m+1}` satisfies the direct polynomial Theorem 1 bound at `ρ = 1/2`
with explicit `τ = (2m + 1)^{-1/2}`. -/
theorem majority_balanced_poly_witness (m : ℕ) :
    noiseStability (1 / 2)
        (fun x : Fin (2 * m + 1) → Bool => signVal (majority (2 * m + 1) x)) ≤
      1 / 3 + 16 * (discreteBorellConst (1 / 2) / 8) ^ ((3 : ℝ) / 10) *
        (1 / (4 * √(2 * m + 1))) ^ ((1 : ℝ) / 10) := by
  have hF : ∀ x : Fin (2 * m + 1) → Bool,
      signVal (majority (2 * m + 1) x) ∈ Set.Icc (-1 : ℝ) 1 := fun x => by
    cases majority (2 * m + 1) x <;> simp only [signVal] <;> norm_num
  have hmean : (𝔼 x : Fin (2 * m + 1) → Bool, signVal (majority (2 * m + 1) x)) = 0 := by
    rw [← fourierCoeff_empty]
    exact fourierCoeff_signVal_majority_of_even m (by simp)
  have hmain := discreteMajorityIsStablest_balanced_poly (ρ := 1 / 2) (τ := 1 / √(2 * m + 1))
    (by norm_num) (by norm_num) (by positivity) hF hmean (influence_signVal_majority_le m)
  rw [two_div_pi_arcsin_half] at hmain
  have he1 : (1 + (1 / 2 : ℝ)) / (6 - 2 * (1 / 2)) = 3 / 10 := by norm_num
  have he2 : (1 - (1 / 2 : ℝ)) / (6 - 2 * (1 / 2)) = 1 / 10 := by norm_num
  have hdiv : 1 / √(2 * (m : ℝ) + 1) / 4 = 1 / (4 * √(2 * (m : ℝ) + 1)) := by ring
  rwa [he1, he2, hdiv] at hmain

/-! ### 4. Zero-`κ` Theorem 2 and Negative-`ρ` MAX-CUT Corollary 3 witnesses -/

/-- Theorem 2 (zero-`κ`) witness at small positive correlation `ρ = 1/100`. -/
theorem zeroKappa_small_rho_witness :
    let ρ : ℝ := 1 / 100
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    let f : (Fin 1 → Bool) → ℝ := fun x => 1 / 2 + (1 / 2 : ℝ) ^ 10 * signVal (x 0)
    noiseStability ρ f ≤
      gaussianQuadrant ρ (1 / 2) (1 / 2) +
        8 * ((2 : ℝ) ^ (θ₁ - 2) * ρ * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) /
            (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2)) ^ (1 / (2 * (1 + θ₁))) *
          ((1 / 2 : ℝ) ^ 20) ^ ((1 - ρ ^ 2) / (4 * (2 + ρ ^ 2))) := by
  intro ρ θ₁ f
  have hf : ∀ x : Fin 1 → Bool, f x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    simp only [f]; cases x 0 <;> simp only [signVal] <;> constructor <;> norm_num
  have hmean : (𝔼 x : Fin 1 → Bool, f x) = 1 / 2 := by
    rw [Fin.expect_univ_cons_bool]
    simp only [f, Fin.cons_zero, signVal, Fintype.expect_const]
    norm_num
  have hinf : ∀ i : Fin 1, influence i f ≤ (1 / 2 : ℝ) ^ 20 := fun i => by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [influence, Fin.expect_univ_cons_bool]
    have hd : ∀ (b : Bool) (y : Fin 0 → Bool),
        derivative (0 : Fin 1) f (Fin.cons b y) = (1 / 2 : ℝ) ^ 10 := fun b y => by
      have hu1 : Function.update (Fin.cons (α := fun _ => Bool) b y) 0 false 0 = false := by simp
      have hu2 : Function.update (Fin.cons (α := fun _ => Bool) b y) 0 true 0 = true := by simp
      simp only [derivative, f, hu1, hu2, signVal]
      norm_num
    simp only [hd, Fintype.expect_const]
    norm_num
  have h := discreteMajorityIsStablest_zeroKappa (ρ := ρ) (τ := (1 / 2 : ℝ) ^ 20)
    (by norm_num) (by norm_num) (by positivity) hf hinf
  have hle := h.1.trans h.2
  rw [hmean] at hle ⊢
  exact hle

/-- Corollary 3a & 3b (negative correlation `ρ = -1/2`) MAX-CUT witnesses on `Maj_{2m+1}`:
lower bounds against `Λ_{-1/2}(1/2, 1/2) = 1/6`. -/
theorem neg_rho_majority_witnesses (m : ℕ) :
    let f : (Fin (2 * m + 1) → Bool) → ℝ := fun x => (1 + signVal (majority (2 * m + 1) x)) / 2
    let θ₁ : ℝ := (1 - (1 / 2 : ℝ) ^ 2) / (3 * (1 + (1 / 2 : ℝ) ^ 2))
    1 / 6 - 8 * (discreteBorellConst (1 / 2) * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) / 4) ^
          ((1 + (1 / 2 : ℝ)) / (6 - 2 * (1 / 2))) *
          (1 / (4 * √(2 * m + 1))) ^ ((1 - (1 / 2 : ℝ)) / (6 - 2 * (1 / 2))) ≤
        noiseStability (-1 / 2) f ∧
      1 / 6 - 8 * ((2 : ℝ) ^ (θ₁ - 2) * (1 / 2) * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) /
          (1 - (1 / 2 : ℝ) ^ 2) ^ ((1 + 4 * θ₁) / 2)) ^ (1 / (2 * (1 + θ₁))) *
          (1 / (4 * √(2 * m + 1))) ^ ((1 - (1 / 2 : ℝ) ^ 2) / (4 * (2 + (1 / 2 : ℝ) ^ 2))) ≤
        noiseStability (-1 / 2) f := by
  intro f θ₁
  have hf : ∀ x : Fin (2 * m + 1) → Bool, f x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    simp only [f]; cases majority (2 * m + 1) x <;> simp only [signVal] <;> norm_num
  have hmean : (𝔼 x : Fin (2 * m + 1) → Bool, f x) = 1 / 2 := by
    have hmaj : (𝔼 x : Fin (2 * m + 1) → Bool, signVal (majority (2 * m + 1) x)) = 0 := by
      rw [← fourierCoeff_empty]
      exact fourierCoeff_signVal_majority_of_even m (by simp)
    simp only [f]
    rw [← expect_div, expect_add_distrib, Fintype.expect_const, hmaj]
    norm_num
  have hinf : ∀ i : Fin (2 * m + 1), influence i f ≤ 1 / (4 * √(2 * m + 1)) := fun i => by
    have heq : influence i f =
        influence i (fun x => signVal (majority (2 * m + 1) x)) / 4 := by
      simp only [influence, derivative, f]
      rw [expect_div]
      exact Finset.expect_congr rfl fun x _ => by ring
    rw [heq]
    have h := influence_signVal_majority_le m i
    calc influence i (fun x => signVal (majority (2 * m + 1) x)) / 4
        ≤ (1 / √(2 * m + 1)) / 4 := div_le_div_of_nonneg_right h (by norm_num)
      _ = 1 / (4 * √(2 * m + 1)) := by ring
  have h1 := discreteMajorityIsStablest_neg_rho_poly (ρ := -1 / 2) (τ := 1 / (4 * √(2 * m + 1)))
    (by norm_num) (by norm_num) (by positivity) hf hinf
  have h2 := discreteMajorityIsStablest_neg_rho_zeroKappa (ρ := -1 / 2)
    (τ := 1 / (4 * √(2 * m + 1))) (by norm_num) (by norm_num) (by positivity) hf hinf
  have hneg : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
  dsimp only at h1 h2
  rw [hmean, gaussianQuadrant_neg_half, hneg] at h1 h2
  rw [hmean]
  exact ⟨h1, h2⟩

/-! ### 5. Polynomial noisy-influence Corollary 4a & 4b witnesses on parity -/

private theorem parity_zero_one_satisfies_hypotheses {δ τ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hτ : 0 < τ) :
    let N := Nat.ceil (1 / (δ * τ)) + 2
    let f : (Fin N → Bool) → ℝ := fun x => (1 + signVal (parityOn univ x)) / 2
    (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (𝔼 x, f x) = 1 / 2 ∧
      (∀ i : Fin N, influence i f = 1 / 4) ∧
      (∀ i : Fin N, stableInfluence (1 - δ) i f ≤ τ) := by
  intro N f
  have hNpos : 0 < N := by omega
  have hχ : (fun x : Fin N → Bool => signVal (parityOn univ x)) =
      chi ℝ (univ : Finset (Fin N)) := by
    funext x
    rw [chi_eq_neg_one_pow_parityOn]
    cases parityOn univ x <;> norm_num [signVal]
  have hcoeff_par (S : Finset (Fin N)) :
      fourierCoeff (fun x : Fin N → Bool => signVal (parityOn univ x)) S =
        if S = univ then 1 else 0 := by
    rw [hχ, fourierCoeff_chi]
    by_cases hS : S = univ <;> simp [hS, eq_comm]
  have hne_empty : (∅ : Finset (Fin N)) ≠ univ := by
    intro heq
    have h0 : (⟨0, hNpos⟩ : Fin N) ∈ (∅ : Finset (Fin N)) :=
      heq.symm ▸ Finset.mem_univ (⟨0, hNpos⟩ : Fin N)
    simp at h0
  have hcoeff_f (S : Finset (Fin N)) (hS : S ≠ ∅) :
      fourierCoeff f S = if S = univ then 1 / 2 else 0 := by
    have hf_eq : f = fun x => (1 / 2 : ℝ) + (1 / 2) * signVal (parityOn univ x) := by
      funext x; simp only [f]; ring
    rw [hf_eq, fourierCoeff_add, fourierCoeff_const, ite_eq_right_iff.2 fun h => (hS h).elim,
      zero_add, fourierCoeff_const_mul, hcoeff_par]
    split_ifs <;> ring
  refine ⟨fun x => by simp only [f]; cases parityOn univ x <;> simp only [signVal] <;> norm_num,
    ?_, ?_, ?_⟩
  · have hpar0 : (𝔼 x : Fin N → Bool, signVal (parityOn univ x)) = 0 := by
      rw [← fourierCoeff_empty, hcoeff_par]
      simp only [hne_empty, ↓reduceIte]
    simp only [f]
    rw [← expect_div, expect_add_distrib, Fintype.expect_const, hpar0]
    norm_num
  · intro i
    rw [influence_eq_sum_fourierCoeff_sq]
    have hsum : ∑ S with i ∈ S, fourierCoeff f S ^ 2 =
        ∑ S with i ∈ S, (if S = univ then (1 / 4 : ℝ) else 0) := by
      refine sum_congr rfl fun S hS => ?_
      have hne : S ≠ ∅ := by
        rintro rfl
        exact notMem_empty i (mem_filter.1 hS).2
      rw [hcoeff_f S hne]
      split_ifs <;> norm_num
    rw [hsum, sum_eq_single univ (fun S _ hne => by simp [hne]) (by simp)]
    norm_num
  · intro i
    rw [stableInfluence_eq_sum]
    have hsum : ∑ S with i ∈ S, (1 - δ) ^ (#S - 1) * fourierCoeff f S ^ 2 =
        ∑ S with i ∈ S, (if S = univ then (1 - δ) ^ (N - 1) * (1 / 4) else 0) := by
      refine sum_congr rfl fun S hS => ?_
      have hne : S ≠ ∅ := by
        rintro rfl
        exact notMem_empty i (mem_filter.1 hS).2
      rw [hcoeff_f S hne]
      split_ifs with hU
      · subst hU; simp only [Finset.card_univ, Fintype.card_fin]; norm_num
      · ring
    rw [hsum, sum_eq_single univ (fun S _ hne => by simp [hne]) (by simp)]
    simp only [↓reduceIte]
    have h1 : 1 + ((N - 1 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (N - 1) := by
      simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (N - 1)
    have hprod : (1 - δ) ^ (N - 1) * (1 + δ) ^ (N - 1) ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg δ])
    have hge : 1 / τ ≤ ((N - 1 : ℕ) : ℝ) * δ := by
      have hceil : 1 / (δ * τ) ≤ ((N - 1 : ℕ) : ℝ) := by
        have : Nat.ceil (1 / (δ * τ)) ≤ N - 1 := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      calc 1 / τ = (1 / (δ * τ)) * δ := by field_simp
        _ ≤ ((N - 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right hceil hδ0.le
    have hmul : (1 - δ) ^ (N - 1) * (1 / τ) ≤ 1 := by
      calc (1 - δ) ^ (N - 1) * (1 / τ)
          ≤ (1 - δ) ^ (N - 1) * (((N - 1 : ℕ) : ℝ) * δ) :=
            mul_le_mul_of_nonneg_left hge (pow_nonneg (by linarith) _)
        _ ≤ (1 - δ) ^ (N - 1) * (1 + ((N - 1 : ℕ) : ℝ) * δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
        _ ≤ (1 - δ) ^ (N - 1) * (1 + δ) ^ (N - 1) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
        _ ≤ 1 := hprod
    have hle_tau : (1 - δ) ^ (N - 1) ≤ τ := by
      calc (1 - δ) ^ (N - 1) = ((1 - δ) ^ (N - 1) * (1 / τ)) * τ := by field_simp
        _ ≤ 1 * τ := mul_le_mul_of_nonneg_right hmul hτ.le
        _ = τ := one_mul τ
    linarith [pow_nonneg (by linarith : 0 ≤ 1 - δ) (N - 1)]

/-- Corollary 4a & 4b concrete witnesses on parity at `ρ = ±1/2`, `ε = 1/4`: every bit has
ordinary influence `1/4`, yet `(1 - δ)`-stable influence is at most the explicit polynomial
threshold `discreteMajorityIsStablestTau (1/2) (1/4)`. -/
theorem parity_stableInfluence_poly_witnesses :
    ∃ N : ℕ, 0 < N ∧
      let f : (Fin N → Bool) → ℝ := fun x => (1 + signVal (parityOn univ x)) / 2
      (∀ i : Fin N, influence i f = 1 / 4) ∧
      noiseStability (1 / 2) f ≤ 1 / 3 + 1 / 4 ∧
      1 / 6 - 1 / 4 ≤ noiseStability (-1 / 2) f := by
  set δ := discreteMajorityIsStablestDelta (1 / 2) (1 / 4)
  set τ := discreteMajorityIsStablestTau (1 / 2) (1 / 4)
  have hδ0 : 0 < δ := discreteMajorityIsStablestDelta_pos (by norm_num) (by norm_num)
  have hδ1 : δ ≤ 1 := (discreteMajorityIsStablestDelta_le_half _ _).trans (by norm_num)
  have hτ0 : 0 < τ := discreteMajorityIsStablestTau_pos (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf, hmean, hinf1, hst⟩ := parity_zero_one_satisfies_hypotheses hδ0 hδ1 hτ0
  refine ⟨Nat.ceil (1 / (δ * τ)) + 2, by omega, hinf1, ?_, ?_⟩
  · have hpos := discreteMajorityIsStablest_stableInfluence_poly (ρ := 1 / 2) (ε := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hf hst
    rwa [hmean, gaussianQuadrant_half] at hpos
  · have hst' : ∀ i : Fin (Nat.ceil (1 / (δ * τ)) + 2),
        stableInfluence (1 - discreteMajorityIsStablestDelta (-(-1 / 2)) (1 / 4)) i
          (fun x => (1 + signVal (parityOn univ x)) / 2) ≤
        discreteMajorityIsStablestTau (-(-1 / 2)) (1 / 4) := by
      simpa only [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num] using hst
    have hneg := discreteMajorityIsStablest_neg_rho_stableInfluence_poly (ρ := -1 / 2) (ε := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hf hst'
    rwa [hmean, gaussianQuadrant_neg_half] at hneg

/-! ### 6. Theorem 5 sharp fourth-order ellipse and `K₄(ρ)` witnesses -/

/-- `(0, 0)` lies strictly inside the positive fourth-order Borell ellipse at `ρ = 1/2`, while
`(10, 10)` lies strictly outside it. -/
theorem fourthOrderBorellCoeff_ellipse_witness :
    0 < fourthOrderBorellCoeff (1 / 2) 0 0 ∧ fourthOrderBorellCoeff (1 / 2) 10 10 < 0 := by
  constructor
  · rw [fourthOrderBorellCoeff_pos_iff (by norm_num) (by norm_num)]
    norm_num
  · unfold fourthOrderBorellCoeff
    have hψ := bivariateGaussianPDF_pos (ρ := 1 / 2) (by norm_num [abs_of_pos]) 10 10
    nlinarith

/-- Any untruncated quartic bound `Δ_{1/2}(a, b; u, v) ≤ K u² v²` forces `K ≥ 2 / 3` (and in fact
`K ≥ max (2 / 3) ((π / (6 √(3/4))) (1 / 4) e³)`). -/
theorem quartic_const_lower_bound_witness {K : ℝ}
    (hK : ∀ a b u v : ℝ,
      a + u ∈ Set.Icc (0 : ℝ) 1 → a - u ∈ Set.Icc (0 : ℝ) 1 →
      b + v ∈ Set.Icc (0 : ℝ) 1 → b - v ∈ Set.Icc (0 : ℝ) 1 →
      twoPointBorellDefect (1 / 2) a b u v ≤ K * u ^ 2 * v ^ 2) :
    2 / 3 ≤ K := by
  have h := le_of_twoPointBorellDefect_le_mul_sq_mul_sq (ρ := 1 / 2) (by norm_num) (by norm_num) hK
  have h1 : 16 * ((1 / 2 : ℝ) / 4 - arcsin (1 / 2) / (2 * π)) = 2 / 3 := by
    rw [arcsin_one_half]
    have hpi : π ≠ 0 := pi_ne_zero
    field_simp [hpi]
    ring
  exact h1.symm.trans_le ((le_max_left _ _).trans h)

/-! ### 7. Axiom audit for all headline public declarations -/

/--
info: 'ProbabilityTheory.cdf_gaussianReal_one_lt_seven_eighths' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.cdf_gaussianReal_one_lt_seven_eighths

/--
info: 'ProbabilityTheory.one_lt_gaussianQuantile_one_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.one_lt_gaussianQuantile_one_sub

/--
info: 'ProbabilityTheory.mul_one_sub_cdf_lt_gaussianPDFReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.mul_one_sub_cdf_lt_gaussianPDFReal

/--
info: 'ProbabilityTheory.tendsto_twoPointBorellDefect_div_pow_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.tendsto_twoPointBorellDefect_div_pow_four

/--
info: 'ProbabilityTheory.fourthOrderBorellCoeff_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.fourthOrderBorellCoeff_pos_iff

/--
info: 'ProbabilityTheory.sq_lt_of_fourthOrderBorellCoeff_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.sq_lt_of_fourthOrderBorellCoeff_pos

/--
info: 'ProbabilityTheory.le_of_twoPointBorellDefect_le_mul_sq_mul_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.le_of_twoPointBorellDefect_le_mul_sq_mul_sq

/--
info: 'ProbabilityTheory.twoPointBorellDefect_le_zero_of_mul_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.twoPointBorellDefect_le_zero_of_mul_nonpos

/--
info: 'ProbabilityTheory.twoPointBorellDefect_le_bilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.twoPointBorellDefect_le_bilinear

/--
info: 'ProbabilityTheory.twoPointBorellDefect_le_quartic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.twoPointBorellDefect_le_quartic

/--
info: 'ProbabilityTheory.twoPointBorellDefect_le_zero_of_unbalanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.twoPointBorellDefect_le_zero_of_unbalanced

/--
info: 'ProbabilityTheory.twoPointBorellDefect_le_mixed_zeroKappa' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.twoPointBorellDefect_le_mixed_zeroKappa

/--
info: 'ProbabilityTheory.twoPointBorellDefect_le_mixed_rpow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.twoPointBorellDefect_le_mixed_rpow

/--
info: 'Cslib.BitString.discreteTwoFunctionBorell_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.discreteTwoFunctionBorell_poly

/--
info: 'Cslib.BitString.discreteMajorityIsStablest_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.discreteMajorityIsStablest_poly

/--
info: 'Cslib.BitString.discreteMajorityIsStablest_balanced_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.discreteMajorityIsStablest_balanced_poly

/--
info: 'Cslib.BitString.discreteMajorityIsStablest_zeroKappa' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.discreteMajorityIsStablest_zeroKappa

/--
info: 'Cslib.BitString.discreteMajorityIsStablest_neg_rho_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.discreteMajorityIsStablest_neg_rho_poly

/--
info: 'Cslib.BitString.discreteMajorityIsStablest_neg_rho_zeroKappa' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.discreteMajorityIsStablest_neg_rho_zeroKappa

/--
info: 'Cslib.BitString.discreteMajorityIsStablestDelta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.discreteMajorityIsStablestDelta

/--
info: 'Cslib.BitString.discreteMajorityIsStablestTau' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.discreteMajorityIsStablestTau

/--
info: 'Cslib.BitString.discreteMajorityIsStablest_stableInfluence_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.discreteMajorityIsStablest_stableInfluence_poly

/--
info: 'Cslib.BitString.discreteMajorityIsStablest_neg_rho_stableInfluence_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.discreteMajorityIsStablest_neg_rho_stableInfluence_poly

end CslibFrontierTests.Foundations.BooleanAnalysis.DiscreteMajorityIsStablest
