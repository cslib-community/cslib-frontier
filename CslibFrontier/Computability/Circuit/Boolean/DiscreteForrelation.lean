/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0FourierL1
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Raz–Tal Forrelation, `AC⁰` Indistinguishability, and 1-Local Oracle Lifting

This module develops a self-contained, purely finite-sum formalization of the discrete Raz–Tal
Forrelation distribution (without measure theory) after [RazTal2022], together with original
code-lifted conditioning and 1-local lifting infrastructure:

1. Shifted Forrelation identities (Parseval and uniform second moment).
2. The discrete Raz–Tal distribution `discreteRT n` with `t = N ^ 11` independent uniform
   Rademacher steps and `ε = 1 / (112 * Real.log N)`, and its exact finite Hoeffding tail
   ([RazTal2022], [Hoeffding1963]).
3. Unconditional `AC⁰` indistinguishability (`discreteRT_ac0_indistinguishable`) via stopped-walk
   telescoping, the level-2 shifted Hessian bound from `AC0FourierL1`, and cubic-and-higher tail
   truncation ([RazTal2022], [Tal2017], [Hastad1986]). (Scope: proves the discrete `AC⁰`
   indistinguishability step; does not formalize the full `BQP^O ⊄ PH^O` oracle separation of
   [RazTal2022].)
4. *Original code-lifted conditioning:* concentration of the good YES/NO sets `goodYesSet` and
   `goodNoSet` for any dual-good binary linear code matrix `A` with Hamming ball volume
   `< 2 ^ (3 * m / 10)` and rate `n > 8 * m / 15`, plus the total-variation conditioning bound
   `abs_expect_cond_sub_le`.
5. *Original 1-local oracle lift:* the strictly 1-local lifted oracle slice `liftedSlice`
   (reusing `Cslib.MCSP.truthTable`) and exact `AC⁰` depth/size preservation
   (`liftedSlice_ac0_preserve`).

## Main definitions & results

* `walshHat`, `shiftedForrelation`, `forrelation`, `sum_shiftedForrelation_sq`,
  `expect_uniform_shiftedForrelation_sq`: Walsh–Hadamard transform, Parseval, and uniform moment.
* `discreteRTProb`, `discreteRT`, `hoeffding_walk_tail`: finite discrete Raz–Tal distribution and
  exact Hoeffding tail `Pr[|Z j i| > 1/2] ≤ 2 * Real.exp (- 1 / (8 * rtEps n))`.
* `discreteRT_ac0_indistinguishable`: unconditional `AC⁰` indistinguishability bound after
  [RazTal2022].
* `goodYesSet`, `goodNoSet`, `prob_not_goodYesSet_le`, `prob_not_goodNoSet_le`,
  `abs_expect_cond_sub_le`: original dual-good code concentration and conditioning TV bound.
* `matVec`, `liftedSlice`, `liftedSlice_ac0_preserve`: original 1-local oracle lift and `AC⁰`
  preservation.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [R. Raz and A. Tal, *Oracle separation of BQP and PH*][RazTal2022]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.Circuits.Boolean.Forrelation

open Cslib.BitString Cslib.Circuits.Boolean Finset
open scoped BigOperators

/-! ### Section 1: Shifted Forrelation and Parseval identities -/

private theorem bitString_add_self {n : ℕ} (x : BitString n) : x + x = 0 :=
  funext fun i => BooleanRing.add_self (x i)

private theorem bitString_add_eq_zero_iff {n : ℕ} {x y : BitString n} :
    x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    simpa only [add_assoc, bitString_add_self, add_zero, zero_add] using this
  · rintro rfl
    exact bitString_add_self x

/-- Character orthogonality for the binary dot product in `ℝ` using `signVal`. -/
theorem sum_signVal_dotProduct {n : ℕ} (w : BitString n) :
    ∑ y : BitString n, signVal (w ⬝ᵥ y) = if w = 0 then (2 : ℝ) ^ n else 0 := by
  have h := BitString.sum_ite_dotProduct (R := ℝ) w
  simpa only [signVal, Fintype.card_fin] using h

/-- The normalized Walsh–Hadamard transform of `f : BitString n → Bool`. -/
@[expose] noncomputable def walshHat {n : ℕ} (f : BitString n → Bool) (y : BitString n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, signVal (x ⬝ᵥ y) * signVal (f x)

/-- The shifted Forrelation amplitude `Φ_{f,g}(x')` at shift `x' : BitString n`. -/
@[expose] noncomputable def shiftedForrelation {n : ℕ} (f g : BitString n → Bool)
    (x' : BitString n) : ℝ :=
  (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
    ∑ y : BitString n, signVal (x' ⬝ᵥ y) * signVal (g y) * walshHat f y

/-- The standard Forrelation `Φ_{f,g} = shiftedForrelation f g 0`. -/
@[expose] noncomputable def forrelation {n : ℕ} (f g : BitString n → Bool) : ℝ :=
  shiftedForrelation f g 0

/-- Uniform expectation over a product type splits as an iterated expectation. -/
private theorem expect_prod_type {α β : Type*} [Fintype α] [Fintype β] (G : α × β → ℝ) :
    𝔼 p : α × β, G p = 𝔼 a : α, 𝔼 b : β, G (a, b) := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  rw [← sum_div, div_div, mul_comm]

/-- Orthogonal Parseval identity for the shifted Walsh transform of a real vector. -/
private theorem sum_shiftedWalsh_sq {n : ℕ} (v : BitString n → ℝ) (x' : BitString n) :
    ∑ x : BitString n,
        ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ y : BitString n, signVal ((x + x') ⬝ᵥ y) * v y) ^ 2 =
      ∑ y : BitString n, v y ^ 2 := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq : ∀ x : BitString n,
      ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ y : BitString n, signVal ((x + x') ⬝ᵥ y) * v y) ^ 2 =
      ((2 : ℝ) ^ n)⁻¹ * ∑ y₁, ∑ y₂,
        (v y₁ * v y₂ * signVal (x' ⬝ᵥ (y₁ + y₂))) * signVal ((y₁ + y₂) ⬝ᵥ x) := fun x => by
    rw [mul_pow, inv_pow, Real.sq_sqrt hN.le, sq, sum_mul_sum]
    congr 1; refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
    rw [add_dotProduct x x' y₁, add_dotProduct x x' y₂, dotProduct_add x' y₁ y₂,
      add_dotProduct y₁ y₂ x, dotProduct_comm y₁ x, dotProduct_comm y₂ x]
    simp only [Bool.add_eq_xor, signVal_xor]; ring
  simp_rw [hsq]; rw [← mul_sum, sum_comm]
  have hinner : ∀ y₁ : BitString n,
      (∑ x, ∑ y₂, (v y₁ * v y₂ * signVal (x' ⬝ᵥ (y₁ + y₂))) * signVal ((y₁ + y₂) ⬝ᵥ x)) =
      (2 : ℝ) ^ n * v y₁ ^ 2 := fun y₁ => by
    rw [sum_comm]
    have ht : ∀ y₂, (∑ x, (v y₁ * v y₂ * signVal (x' ⬝ᵥ (y₁ + y₂))) * signVal ((y₁ + y₂) ⬝ᵥ x)) =
        if y₂ = y₁ then (2 : ℝ) ^ n * v y₁ ^ 2 else 0 := fun y₂ => by
      rw [← mul_sum, sum_signVal_dotProduct]
      by_cases hy : y₂ = y₁
      · subst hy
        simp only [bitString_add_self, ↓reduceIte, dotProduct_zero, Bool.zero_eq_false,
          signVal_false, mul_one]; ring
      · have hne : y₁ + y₂ ≠ 0 := fun h => hy (bitString_add_eq_zero_iff.1 h).symm
        simp only [hy, hne, ↓reduceIte, mul_zero]
    simp_rw [ht]; simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  simp_rw [hinner, ← mul_sum]; rw [inv_mul_cancel_left₀ hN.ne']

/-- Parseval's identity for the Walsh–Hadamard transform: `∑ y, walshHat f y ^ 2 = 1`. -/
theorem sum_walshHat_sq {n : ℕ} (f : BitString n → Bool) :
    ∑ y : BitString n, walshHat f y ^ 2 = 1 := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrew : ∀ y : BitString n, walshHat f y ^ 2 = ((2 : ℝ) ^ n)⁻¹ *
      ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ x, signVal ((y + 0) ⬝ᵥ x) * signVal (f x)) ^ 2 := fun y => by
    rw [walshHat, mul_pow, mul_pow, inv_pow (Real.sqrt _), Real.sq_sqrt hN.le, ← mul_assoc,
      ← sq ((2 : ℝ) ^ n)⁻¹]
    congr 2; refine sum_congr rfl fun x _ => by rw [add_zero, dotProduct_comm]
  simp_rw [hrew]; rw [← mul_sum, sum_shiftedWalsh_sq]
  have h1 : ∀ x : BitString n, signVal (f x) ^ 2 = 1 := fun x => by rw [sq, signVal_mul_self]
  simp_rw [h1]
  rw [sum_const, card_univ, BitString.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_cancel₀ hN.ne']

/-- **Parseval's identity for shifted Forrelation**: `∑ x', shiftedForrelation f g x' ^ 2 = 1`. -/
theorem sum_shiftedForrelation_sq {n : ℕ} (f g : BitString n → Bool) :
    ∑ x' : BitString n, shiftedForrelation f g x' ^ 2 = 1 := by
  have hrew : ∀ x' : BitString n, shiftedForrelation f g x' ^ 2 =
      ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
        ∑ y, signVal ((x' + 0) ⬝ᵥ y) * (signVal (g y) * walshHat f y)) ^ 2 := fun x' => by
    rw [shiftedForrelation]; congr 2
    refine sum_congr rfl fun y _ => by rw [add_zero, mul_assoc]
  simp_rw [hrew]; rw [sum_shiftedWalsh_sq]
  have h1 : ∀ y : BitString n, (signVal (g y) * walshHat f y) ^ 2 = walshHat f y ^ 2 := fun y => by
    rw [mul_pow, sq (signVal _), signVal_mul_self, one_mul]
  simp_rw [h1]; exact sum_walshHat_sq f

/-- Expectation of `signVal (g y₁) * signVal (g y₂)` over uniform `g : ι → Bool`. -/
theorem expect_signVal_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (y₁ y₂ : ι) :
    𝔼 g : ι → Bool, signVal (g y₁) * signVal (g y₂) = if y₁ = y₂ then 1 else 0 := by
  have h : (fun g : ι → Bool => signVal (g y₁) * signVal (g y₂)) =
      fun g => chi ℝ {y₁} g * chi ℝ {y₂} g := funext fun g => by rw [chi_singleton, chi_singleton]
  rw [h, expect_chi_mul_chi]; simp only [singleton_inj]

/-- For every fixed `f`, averaging `shiftedForrelation f g x' ^ 2` over uniform `g` equals
`(2 ^ n)⁻¹`. -/
theorem expect_g_shiftedForrelation_sq {n : ℕ} (f : BitString n → Bool) (x' : BitString n) :
    𝔼 g : BitString n → Bool, shiftedForrelation f g x' ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq : ∀ g : BitString n → Bool, shiftedForrelation f g x' ^ 2 = ((2 : ℝ) ^ n)⁻¹ *
      ∑ y₁, ∑ y₂, (signVal (x' ⬝ᵥ y₁) * walshHat f y₁ * (signVal (x' ⬝ᵥ y₂) * walshHat f y₂)) *
        (signVal (g y₁) * signVal (g y₂)) := fun g => by
    rw [shiftedForrelation, mul_pow, inv_pow, Real.sq_sqrt hN.le, sq, sum_mul_sum]
    congr 1; refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => by ring
  simp_rw [hsq]; rw [← mul_expect, expect_sum_comm]
  have hinner : ∀ y₁ : BitString n, (𝔼 g : BitString n → Bool, ∑ y₂,
      (signVal (x' ⬝ᵥ y₁) * walshHat f y₁ * (signVal (x' ⬝ᵥ y₂) * walshHat f y₂)) *
        (signVal (g y₁) * signVal (g y₂))) = walshHat f y₁ ^ 2 := fun y₁ => by
    rw [expect_sum_comm]
    have ht : ∀ y₂, (𝔼 g : BitString n → Bool,
        (signVal (x' ⬝ᵥ y₁) * walshHat f y₁ * (signVal (x' ⬝ᵥ y₂) * walshHat f y₂)) *
          (signVal (g y₁) * signVal (g y₂))) =
        if y₂ = y₁ then walshHat f y₁ ^ 2 else 0 := fun y₂ => by
      rw [← mul_expect, expect_signVal_mul_apply]
      by_cases hy : y₂ = y₁
      · subst hy; simp only [↓reduceIte, mul_one]
        linear_combination walshHat f y₂ ^ 2 * signVal_mul_self (x' ⬝ᵥ y₂)
      · simp only [hy, Ne.symm hy, ↓reduceIte, mul_zero]
    simp_rw [ht]; simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  simp_rw [hinner]; rw [sum_walshHat_sq, mul_one]

/-- **Uniform second moment of shifted Forrelation**: averaging
`shiftedForrelation fg.1 fg.2 x' ^ 2` over uniform `(f, g)` equals `(2 ^ n)⁻¹`. -/
theorem expect_uniform_shiftedForrelation_sq {n : ℕ} (x' : BitString n) :
    𝔼 fg : (BitString n → Bool) × (BitString n → Bool),
      shiftedForrelation fg.1 fg.2 x' ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [expect_prod_type]
  simp_rw [expect_g_shiftedForrelation_sq]; exact expect_const univ_nonempty _

/-! ### Section 2: Discrete Raz–Tal distribution and exact Hoeffding tail -/

/-- Number of discrete Raz–Tal walk steps: `t = N ^ 11` where `N = 2 ^ n`. -/
@[expose] def rtSteps (n : ℕ) : ℕ := (2 ^ n) ^ 11

/-- Variance parameter `ε = 1 / (112 * Real.log (2 ^ n))` of the discrete Raz–Tal walk. -/
@[expose] noncomputable def rtEps (n : ℕ) : ℝ := (112 * Real.log ((2 : ℝ) ^ n))⁻¹

/-- Coordinatewise clamping to `[-1, 1]`. -/
@[expose] noncomputable def trunc1 (u : ℝ) : ℝ := max (-1) (min 1 u)

theorem abs_trunc1_le_one (u : ℝ) : |trunc1 u| ≤ 1 :=
  abs_le.2 ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 u)⟩

theorem trunc1_eq_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) : trunc1 u = u := by
  simp only [trunc1, min_eq_right (le_of_abs_le hu), max_eq_right (neg_le_of_abs_le hu)]

/-- Canonical bijection between `BitString n ⊕ BitString n` and `Fin (2 * 2 ^ n)`. -/
@[expose] def idxEquiv (n : ℕ) : (BitString n ⊕ BitString n) ≃ Fin (2 * 2 ^ n) where
  toFun
    | .inl a => ⟨(BitString.equivFin n a).val, by have := (BitString.equivFin n a).isLt; omega⟩
    | .inr b => ⟨2 ^ n + (BitString.equivFin n b).val, by
        have := (BitString.equivFin n b).isLt; omega⟩
  invFun idx :=
    if h : idx.val < 2 ^ n then .inl ((BitString.equivFin n).symm ⟨idx.val, h⟩)
    else .inr ((BitString.equivFin n).symm ⟨idx.val - 2 ^ n, by omega⟩)
  left_inv
    | .inl a => by simp only [(BitString.equivFin n a).isLt, ↓reduceDIte, Fin.eta,
        Equiv.symm_apply_apply]
    | .inr b => by simp only [show ¬ (2 ^ n + (BitString.equivFin n b).val < 2 ^ n) by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
  right_inv idx := by
    by_cases h : idx.val < 2 ^ n
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]; ext; dsimp only; omega

/-- Encode a pair `(f, g)` of `n`-bit Boolean functions as a bit string of length `2 * 2 ^ n`. -/
@[expose] def encodePair {n : ℕ} (f g : BitString n → Bool) : BitString (2 * 2 ^ n) :=
  fun idx => Sum.elim f g ((idxEquiv n).symm idx)

/-- Decode a bit string of length `2 * 2 ^ n` into a pair `(f, g)` of `n`-bit Boolean functions. -/
@[expose] def decodePair {n : ℕ} (x : BitString (2 * 2 ^ n)) :
    (BitString n → Bool) × (BitString n → Bool) :=
  (fun a => x (idxEquiv n (.inl a)), fun b => x (idxEquiv n (.inr b)))

/-- Equivalence between pairs `(f, g)` and `BitString (2 * 2 ^ n)`. -/
@[expose] def pairEquivBitString (n : ℕ) :
    ((BitString n → Bool) × (BitString n → Bool)) ≃ BitString (2 * 2 ^ n) where
  toFun fg := encodePair fg.1 fg.2
  invFun := decodePair
  left_inv fg := by
    ext a <;> simp only [decodePair, encodePair, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  right_inv x := funext fun idx => by
    simp only [encodePair, decodePair]
    cases h : (idxEquiv n).symm idx with
    | inl a =>
      simp only [Sum.elim_inl, show idxEquiv n (.inl a) = idx by rw [← h, Equiv.apply_symm_apply]]
    | inr b =>
      simp only [Sum.elim_inr, show idxEquiv n (.inr b) = idx by rw [← h, Equiv.apply_symm_apply]]

/-- Single-step `U`-coordinate increment `√(ε / t) * signVal (s a)`. -/
@[expose] noncomputable def stepU (n : ℕ) (s : BitString n → Bool) (a : BitString n) : ℝ :=
  Real.sqrt (rtEps n / (rtSteps n : ℝ)) * signVal (s a)

/-- Single-step `V`-coordinate increment
`√(ε / (t * N)) * ∑ a, signVal (a ⬝ᵥ b) * signVal (s a)`. -/
@[expose] noncomputable def stepV (n : ℕ) (s : BitString n → Bool) (b : BitString n) : ℝ :=
  Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n)) *
    ∑ a : BitString n, signVal (a ⬝ᵥ b) * signVal (s a)

/-- Combined single-step vector `W(s) ∈ ℝ^(2 N)`. -/
@[expose] noncomputable def stepW (n : ℕ) (s : BitString n → Bool) : Fin (2 * 2 ^ n) → ℝ :=
  fun idx => Sum.elim (stepU n s) (stepV n s) ((idxEquiv n).symm idx)

/-- Partial walk position after `j` steps: `Z_j(S) = ∑_{r < j} W(S r)`. -/
@[expose] noncomputable def walkPos (n j : ℕ)
    (S : Fin (rtSteps n) → (BitString n → Bool)) : Fin (2 * 2 ^ n) → ℝ :=
  fun idx => ∑ r : Fin (rtSteps n) with r.val < j, stepW n (S r) idx

/-- Final walk position after all `t = rtSteps n` steps. -/
@[expose] noncomputable def finalPos (n : ℕ)
    (S : Fin (rtSteps n) → (BitString n → Bool)) : Fin (2 * 2 ^ n) → ℝ :=
  walkPos n (rtSteps n) S

/-- Clamped vector `truncVec z i = trunc1 (z i)`. -/
@[expose] noncomputable def truncVec {M : ℕ} (z : Fin M → ℝ) : Fin M → ℝ :=
  fun i => trunc1 (z i)

/-- Exact finite probability mass of `x : BitString (2 * 2 ^ n)` under the discrete Raz–Tal
distribution. -/
@[expose] noncomputable def discreteRTProb (n : ℕ) (x : BitString (2 * 2 ^ n)) : ℝ :=
  𝔼 S : Fin (rtSteps n) → (BitString n → Bool),
    ∏ i : Fin (2 * 2 ^ n), bitProb (trunc1 (finalPos n S i)) (x i)

theorem discreteRTProb_nonneg (n : ℕ) (x : BitString (2 * 2 ^ n)) : 0 ≤ discreteRTProb n x :=
  expect_nonneg fun _ _ => prod_nonneg fun i _ => bitProb_nonneg (abs_trunc1_le_one _) (x i)

theorem sum_discreteRTProb (n : ℕ) : ∑ x : BitString (2 * 2 ^ n), discreteRTProb n x = 1 := by
  simp only [discreteRTProb]; rw [← expect_sum_comm]
  simp_rw [show ∀ S, ∑ x : BitString (2 * 2 ^ n),
    ∏ i, bitProb (trunc1 (finalPos n S i)) (x i) = 1 from fun S => sum_prod_bitProb (truncVec _)]
  exact expect_const univ_nonempty 1

/-- The discrete Raz–Tal distribution as a `PMF` over pairs `(f, g)` of `n`-bit Boolean
functions. -/
@[expose] noncomputable def discreteRT (n : ℕ) :
    PMF ((BitString n → Bool) × (BitString n → Bool)) :=
  PMF.ofFintype (fun fg => ENNReal.ofReal (discreteRTProb n (encodePair fg.1 fg.2))) <| by
    have heq : ∑ fg : (BitString n → Bool) × (BitString n → Bool),
        discreteRTProb n (encodePair fg.1 fg.2) = ∑ x, discreteRTProb n x :=
      Fintype.sum_equiv (pairEquivBitString n) _ _ (fun _ => rfl)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun fg _ => discreteRTProb_nonneg n _), heq,
      sum_discreteRTProb, ENNReal.ofReal_one]

/-- Expectation of any real functional `h : BitString (2 * 2 ^ n) → ℝ` under `discreteRTProb n`
equals the expectation over walk trajectories of `multilinearExt h (truncVec (finalPos n S))`. -/
theorem sum_discreteRTProb_mul (n : ℕ) (h : BitString (2 * 2 ^ n) → ℝ) :
    ∑ x : BitString (2 * 2 ^ n), discreteRTProb n x * h x =
      𝔼 S : Fin (rtSteps n) → (BitString n → Bool),
        multilinearExt h (truncVec (finalPos n S)) := by
  simp only [discreteRTProb, expect_mul]; rw [← expect_sum_comm]
  exact expect_congr rfl fun S _ => sum_prod_bitProb_mul h (truncVec (finalPos n S))

/-! #### Elementary analytic bounds for `rtEps` and Hoeffding's lemma -/

theorem rtEps_pos {n : ℕ} (hn : 1 ≤ n) : 0 < rtEps n := by
  have hlog : 0 < Real.log ((2 : ℝ) ^ n) := by
    rw [Real.log_pow]; exact mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))
  rw [rtEps]; positivity

theorem rtEps_lt_one_div_56 {n : ℕ} (hn : 1 ≤ n) : rtEps n < 1 / 56 := by
  have hlog : (1 / 2 : ℝ) < Real.log ((2 : ℝ) ^ n) := by
    rw [Real.log_pow]
    nlinarith [Real.log_two_gt_d9, show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  rw [rtEps, inv_lt_comm₀ (by linarith) (by norm_num)]; linarith

theorem exp_neg_inv_eight_rtEps {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(1 / (8 * rtEps n))) = (((2 : ℝ) ^ n) ^ 14)⁻¹ := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlog : Real.log ((2 : ℝ) ^ n) ≠ 0 := by
    rw [Real.log_pow]; exact (mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))).ne'
  have harg : -(1 / (8 * rtEps n)) = (-14 : ℝ) * Real.log ((2 : ℝ) ^ n) := by
    rw [rtEps]; field_simp; ring
  rw [harg, mul_comm, ← Real.rpow_def_of_pos hN, show (-14 : ℝ) = ((-14 : ℤ) : ℝ) by norm_num,
    Real.rpow_intCast, zpow_neg, show (14 : ℤ) = (14 : ℕ) by rfl, zpow_natCast]

/-- **Hoeffding's hyperbolic cosine inequality**: `(exp x + exp (-x)) / 2 ≤ exp (x ^ 2 / 2)` for
all `x : ℝ`. -/
theorem cosh_le_exp_sq_div_two (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
    intro t ht
    have hdh : ∀ u : ℝ, HasDerivAt (fun s => Real.sinh s - s * Real.cosh s) (-u * Real.sinh u) u :=
      fun u => ((Real.hasDerivAt_sinh u).sub
        ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u))).congr_deriv (by dsimp only [id_eq]; ring)
    have hh : ∀ u : ℝ, 0 ≤ u → Real.sinh u - u * Real.cosh u ≤ 0 := fun u hu => by
      have hanti : AntitoneOn (fun s => Real.sinh s - s * Real.cosh s) (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun v _ => (hdh v).continuousAt.continuousWithinAt)
          (fun v _ => (hdh v).differentiableAt.differentiableWithinAt) fun v hv => by
            rw [(hdh v).deriv]
            have hv0 : 0 ≤ v := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hv)
            nlinarith [Real.sinh_nonneg_iff.2 hv0]
      simpa only [Real.sinh_zero, zero_mul, sub_self] using hanti (le_refl (0 : ℝ)) hu hu
    have hdp : ∀ u : ℝ, HasDerivAt (fun s => Real.exp (-(s ^ 2 / 2)) * Real.cosh s)
        (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := fun u => by
      have hsq : HasDerivAt (fun s => -(s ^ 2 / 2)) (-u) u := by
        convert ((hasDerivAt_pow 2 u).div_const 2).neg using 1; ring
      convert hsq.exp.mul (Real.hasDerivAt_cosh u) using 1; ring
    have hanti : AntitoneOn (fun s => Real.exp (-(s ^ 2 / 2)) * Real.cosh s) (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun v _ => (hdp v).continuousAt.continuousWithinAt)
        (fun v _ => (hdp v).differentiableAt.differentiableWithinAt) fun v hv => by
          rw [(hdp v).deriv]
          have hv0 : 0 ≤ v := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hv)
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hh v hv0)
    have hpsi : Real.exp (-(t ^ 2 / 2)) * Real.cosh t ≤ 1 := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero,
        Real.cosh_zero, mul_one] using hanti (le_refl (0 : ℝ)) ht ht
    rw [← Real.cosh_eq]
    calc Real.cosh t = Real.exp (t ^ 2 / 2) * (Real.exp (-(t ^ 2 / 2)) * Real.cosh t) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (t ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hpsi (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 / 2) := mul_one _
  rcases le_or_gt 0 x with hx | hx
  · exact hnonneg x hx
  · simpa only [neg_neg, neg_sq, add_comm] using hnonneg (-x) (by linarith)

/-- MGF factorization for a sum of coordinate functions over `ι → α`. -/
private theorem expect_exp_sum_pi {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (g : ι → α → ℝ) :
    𝔼 x : ι → α, Real.exp (∑ i : ι, g i (x i)) = ∏ i : ι, 𝔼 a : α, Real.exp (g i a) := by
  simp_rw [Real.exp_sum]
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Nat.cast_pow]
  rw [← Fintype.prod_sum (fun i a => Real.exp (g i a)), prod_div_distrib, prod_const, card_univ]

/-- Single-coordinate marginal expectation over a product space `ι → α`. -/
private theorem expect_coord {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (ψ : α → ℝ) (a : ι) :
    𝔼 M : ι → α, ψ (M a) = 𝔼 b : α, ψ b := by
  rw [← Fintype.expect_expect_update (fun M : ι → α => ψ (M a)) a]
  simp only [Function.update_self, expect_const univ_nonempty]

/-- Pairwise independent expectation over a product space `ι → α`. -/
private theorem expect_coord_pair {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (ψ₁ ψ₂ : α → ℝ) {a₁ a₂ : ι} (hne : a₁ ≠ a₂) :
    𝔼 M : ι → α, ψ₁ (M a₁) * ψ₂ (M a₂) = (𝔼 b : α, ψ₁ b) * (𝔼 b : α, ψ₂ b) := by
  rw [Fintype.expect_apply_pair (fun x y => ψ₁ x * ψ₂ y) hne]
  simp_rw [← mul_expect, ← expect_mul]

/-- Single-step MGF bound: for every coordinate `idx : Fin (2 * 2 ^ n)` and every `lam : ℝ`,
`𝔼 s, exp (lam * stepW n s idx) ≤ exp (lam ^ 2 * rtEps n / (2 * rtSteps n))`. -/
theorem expect_exp_stepW_le {n : ℕ} (hn : 1 ≤ n) (idx : Fin (2 * 2 ^ n)) (lam : ℝ) :
    𝔼 s : BitString n → Bool, Real.exp (lam * stepW n s idx) ≤
      Real.exp (lam ^ 2 * rtEps n / (2 * (rtSteps n : ℝ))) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have ht : (0 : ℝ) < (rtSteps n : ℝ) := by
    rw [rtSteps]
    positivity
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp only [stepW]
  cases (idxEquiv n).symm idx with
  | inl a =>
    simp only [Sum.elim_inl, stepU]
    rw [expect_coord (fun b => Real.exp (lam * (Real.sqrt (rtEps n / (rtSteps n : ℝ)) * signVal b)))
      a, expect_eq_sum_div_card, card_univ, Fintype.card_bool, Fintype.sum_bool]
    simp only [signVal_false, signVal_true, mul_one, mul_neg, Nat.cast_ofNat, add_comm]
    calc (Real.exp (lam * Real.sqrt (rtEps n / (rtSteps n : ℝ))) +
            Real.exp (-(lam * Real.sqrt (rtEps n / (rtSteps n : ℝ))))) / 2
        ≤ Real.exp ((lam * Real.sqrt (rtEps n / (rtSteps n : ℝ))) ^ 2 / 2) :=
          cosh_le_exp_sq_div_two _
      _ = Real.exp (lam ^ 2 * rtEps n / (2 * (rtSteps n : ℝ))) := by
          congr 1
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
  | inr b =>
    simp only [Sum.elim_inr, stepV]
    set c := Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n))
    have hsplit : ∀ s : BitString n → Bool,
        lam * (c * ∑ a, signVal (a ⬝ᵥ b) * signVal (s a)) =
        ∑ a, lam * c * signVal (a ⬝ᵥ b) * signVal (s a) := fun s => by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [hsplit]
    rw [expect_exp_sum_pi (g := fun a v => lam * c * signVal (a ⬝ᵥ b) * signVal v)]
    calc ∏ a : BitString n, 𝔼 v : Bool, Real.exp (lam * c * signVal (a ⬝ᵥ b) * signVal v)
        ≤ ∏ _a : BitString n, Real.exp ((lam * c) ^ 2 / 2) := by
          refine prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => (Real.exp_pos _).le)
            fun a _ => ?_
          rw [expect_eq_sum_div_card, card_univ, Fintype.card_bool, Fintype.sum_bool]
          simp only [signVal_false, signVal_true, mul_one, mul_neg, Nat.cast_ofNat, add_comm]
          refine (cosh_le_exp_sq_div_two _).trans_eq ?_
          congr 1
          rw [mul_pow, sq (signVal _), signVal_mul_self, mul_one]
      _ = Real.exp ((2 : ℝ) ^ n * ((lam * c) ^ 2 / 2)) := by
          rw [prod_const, card_univ, BitString.card, ← Real.exp_natCast_mul, Nat.cast_pow,
            Nat.cast_ofNat]
      _ = Real.exp (lam ^ 2 * rtEps n / (2 * (rtSteps n : ℝ))) := by
          congr 1
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          field_simp

/-- Prefix walk MGF bound: `𝔼 S, exp (lam * walkPos n j S idx) ≤ exp (lam ^ 2 * rtEps n / 2)`. -/
private theorem expect_exp_walkPos_le {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ rtSteps n)
    (idx : Fin (2 * 2 ^ n)) (lam : ℝ) :
    𝔼 S : Fin (rtSteps n) → (BitString n → Bool), Real.exp (lam * walkPos n j S idx) ≤
      Real.exp (lam ^ 2 * rtEps n / 2) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have ht : (0 : ℝ) < (rtSteps n : ℝ) := by
    rw [rtSteps]
    positivity
  have hsplit : ∀ S : Fin (rtSteps n) → (BitString n → Bool),
      lam * walkPos n j S idx =
      ∑ r : Fin (rtSteps n), if r.val < j then lam * stepW n (S r) idx else 0 := fun S => by
    simp only [walkPos, mul_sum, sum_filter]
    exact sum_congr rfl fun r _ => by split_ifs <;> ring
  simp_rw [hsplit]
  rw [expect_exp_sum_pi (g := fun (r : Fin (rtSteps n)) (s : BitString n → Bool) =>
    if r.val < j then lam * stepW n s idx else 0)]
  have hcard : #(univ.filter fun r : Fin (rtSteps n) => r.val < j) = j := by
    have heq : (univ.filter fun r : Fin (rtSteps n) => r.val < j) =
        (Finset.range j).attach.map ⟨fun x => ⟨x.val, (mem_range.1 x.property).trans_le hj⟩,
          fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists, mem_range]
      exact ⟨fun hr => ⟨r.val, hr, Fin.ext rfl⟩, fun ⟨_, hm, hmr⟩ => hmr ▸ hm⟩
    rw [heq, card_map, card_attach, card_range]
  calc (∏ r : Fin (rtSteps n),
          𝔼 s : BitString n → Bool,
            Real.exp (if r.val < j then lam * stepW n s idx else 0))
      ≤ ∏ r : Fin (rtSteps n),
          if r.val < j then Real.exp (lam ^ 2 * rtEps n / (2 * (rtSteps n : ℝ)))
          else (1 : ℝ) := by
        gcongr with r
        by_cases hr : r.val < j
        · simp only [hr, ↓reduceIte]
          exact expect_exp_stepW_le hn idx lam
        · simp only [hr, ↓reduceIte, Real.exp_zero, expect_const univ_nonempty, le_rfl]
    _ = Real.exp ((j : ℝ) * (lam ^ 2 * rtEps n / (2 * (rtSteps n : ℝ)))) := by
        rw [prod_ite, prod_const_one, mul_one, prod_const, hcard, ← Real.exp_natCast_mul]
    _ ≤ Real.exp (lam ^ 2 * rtEps n / 2) := Real.exp_le_exp.2 <| by
        have hjr : (j : ℝ) ≤ (rtSteps n : ℝ) := by exact_mod_cast hj
        calc (j : ℝ) * (lam ^ 2 * rtEps n / (2 * (rtSteps n : ℝ)))
            ≤ (rtSteps n : ℝ) * (lam ^ 2 * rtEps n / (2 * (rtSteps n : ℝ))) :=
              mul_le_mul_of_nonneg_right hjr (by positivity)
          _ = lam ^ 2 * rtEps n / 2 := by field_simp

/-- **Pure-finite Hoeffding tail bound**: for every `n ≥ 1`, every prefix length `j ≤ rtSteps n`,
and every coordinate `idx : Fin (2 * 2 ^ n)`,
`𝔼 S, (if |walkPos n j S idx| > 1/2 then 1 else 0) ≤ 2 * Real.exp (- 1 / (8 * rtEps n))`. -/
theorem hoeffding_walk_tail {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ rtSteps n)
    (idx : Fin (2 * 2 ^ n)) :
    (𝔼 S : Fin (rtSteps n) → (BitString n → Bool),
        if (1 / 2 : ℝ) < |walkPos n j S idx| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(1 / (8 * rtEps n))) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  set lam := (2 * rtEps n)⁻¹
  have hlam : 0 < lam := by positivity
  have hmarkov : ∀ S : Fin (rtSteps n) → (BitString n → Bool),
      (if (1 / 2 : ℝ) < |walkPos n j S idx| then (1 : ℝ) else 0) ≤
        Real.exp (-(lam / 2)) * (Real.exp (lam * walkPos n j S idx) +
          Real.exp ((-lam) * walkPos n j S idx)) := fun S => by
    by_cases hgt : (1 / 2 : ℝ) < |walkPos n j S idx|
    · simp only [hgt, ↓reduceIte]
      rcases lt_abs.1 hgt with hpos | hneg
      · have h1 : (1 : ℝ) ≤ Real.exp (-(lam / 2)) * Real.exp (lam * walkPos n j S idx) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        linarith [show 0 ≤ Real.exp (-(lam / 2)) *
          Real.exp ((-lam) * walkPos n j S idx) by positivity]
      · have h1 : (1 : ℝ) ≤ Real.exp (-(lam / 2)) * Real.exp ((-lam) * walkPos n j S idx) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        linarith [show 0 ≤ Real.exp (-(lam / 2)) * Real.exp (lam * walkPos n j S idx) by positivity]
    · simp only [hgt, ↓reduceIte]
      positivity
  have hexp_simp : Real.exp (-(lam / 2)) * Real.exp (lam ^ 2 * rtEps n / 2) =
      Real.exp (-(1 / (8 * rtEps n))) := by
    rw [← Real.exp_add]
    congr 1
    simp only [lam]
    field_simp
    ring
  calc (𝔼 S : Fin (rtSteps n) → (BitString n → Bool),
          if (1 / 2 : ℝ) < |walkPos n j S idx| then (1 : ℝ) else 0)
      ≤ 𝔼 S, Real.exp (-(lam / 2)) *
          (Real.exp (lam * walkPos n j S idx) + Real.exp ((-lam) * walkPos n j S idx)) :=
        expect_le_expect fun S _ => hmarkov S
    _ = Real.exp (-(lam / 2)) * ((𝔼 S, Real.exp (lam * walkPos n j S idx)) +
          (𝔼 S, Real.exp ((-lam) * walkPos n j S idx))) := by
        rw [← mul_expect, expect_add_distrib]
    _ ≤ Real.exp (-(lam / 2)) *
          (Real.exp (lam ^ 2 * rtEps n / 2) + Real.exp ((-lam) ^ 2 * rtEps n / 2)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (expect_exp_walkPos_le hn hj idx lam)
            (expect_exp_walkPos_le hn hj idx (-lam))) (by positivity)
    _ = 2 * Real.exp (-(1 / (8 * rtEps n))) := by
        rw [neg_sq]
        linarith [hexp_simp]

/-! ### Section 3: Single-step moments and unconditional `AC⁰` indistinguishability -/

/-- Pointwise deterministic bound on every single-step increment:
`|stepW n s idx| ≤ √(rtEps n * (2 ^ n) / rtSteps n)`. -/
theorem abs_stepW_le {n : ℕ} (hn : 1 ≤ n) (s : BitString n → Bool) (idx : Fin (2 * 2 ^ n)) :
    |stepW n s idx| ≤ Real.sqrt (rtEps n * (2 : ℝ) ^ n / (rtSteps n : ℝ)) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have ht : (0 : ℝ) < (rtSteps n : ℝ) := by rw [rtSteps]; positivity
  have hN1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn]
  simp only [stepW]
  cases (idxEquiv n).symm idx with
  | inl a =>
    simp only [Sum.elim_inl, stepU, abs_mul, abs_signVal, mul_one,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((div_le_div_iff_of_pos_right ht).2 (by nlinarith))
  | inr b =>
    simp only [Sum.elim_inr, stepV, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsum : |∑ a : BitString n, signVal (a ⬝ᵥ b) * signVal (s a)| ≤ (2 : ℝ) ^ n :=
      (abs_sum_le_sum_abs _ _).trans_eq <|
        (sum_congr rfl fun _ _ => by rw [abs_mul, abs_signVal, abs_signVal, mul_one]).trans (by
          rw [sum_const, card_univ, BitString.card, nsmul_eq_mul, mul_one, Nat.cast_pow,
            Nat.cast_ofNat])
    have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc _ ≤ Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n)) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
      _ = Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n)) *
            Real.sqrt (((2 : ℝ) ^ n) ^ 2) := by rw [Real.sqrt_sq hNpos.le]
      _ = Real.sqrt (rtEps n * (2 : ℝ) ^ n / (rtSteps n : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp

/-- Every single-step coordinate has mean zero: `𝔼 s, stepW n s idx = 0`. -/
theorem expect_stepW (n : ℕ) (idx : Fin (2 * 2 ^ n)) :
    𝔼 s : BitString n → Bool, stepW n s idx = 0 := by
  have hmean : ∀ a : BitString n, 𝔼 s : BitString n → Bool, signVal (s a) = 0 := fun a => by
    have h : (fun s : BitString n → Bool => signVal (s a)) = fun s => chi ℝ {a} s :=
      funext fun s => (chi_singleton a s).symm
    rw [h, expect_chi]
    simp only [(singleton_nonempty a).ne_empty, ↓reduceIte]
  simp only [stepW]
  cases (idxEquiv n).symm idx with
  | inl a => simp only [Sum.elim_inl, stepU, ← mul_expect, hmean, mul_zero]
  | inr b =>
    simp only [Sum.elim_inr, stepV, ← mul_expect, expect_sum_comm, hmean, mul_zero, sum_const_zero]

private theorem rtStepCov_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n)) := by
  have := rtEps_pos hn
  positivity

/-- Cross-block single-step covariance `𝔼 s, stepU n s a * stepV n s b`. -/
private theorem expect_stepU_mul_stepV {n : ℕ} (hn : 1 ≤ n) (a b : BitString n) :
    𝔼 s : BitString n → Bool, stepU n s a * stepV n s b =
      (rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) * signVal (a ⬝ᵥ b) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp only [stepU, stepV]
  set c₁ := Real.sqrt (rtEps n / (rtSteps n : ℝ))
  set c₂ := Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n))
  have hprod_c : c₁ * c₂ = rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n)) := by
    rw [← Real.sqrt_mul (by positivity),
      show rtEps n / (rtSteps n : ℝ) * (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n)) =
        (rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt hN.le]
        ring,
      Real.sqrt_sq (rtStepCov_nonneg hn)]
  have hrew : ∀ s : BitString n → Bool,
      c₁ * signVal (s a) * (c₂ * ∑ a', signVal (a' ⬝ᵥ b) * signVal (s a')) =
      (c₁ * c₂) * ∑ a', signVal (a' ⬝ᵥ b) * (signVal (s a) * signVal (s a')) := fun s => by
    calc _ = (c₁ * c₂) * (signVal (s a) * ∑ a', signVal (a' ⬝ᵥ b) * signVal (s a')) := by ring
      _ = (c₁ * c₂) * ∑ a', signVal (a' ⬝ᵥ b) * (signVal (s a) * signVal (s a')) := by
          rw [mul_sum]
          congr 1
          exact sum_congr rfl fun _ _ => by ring
  simp_rw [hrew]
  rw [← mul_expect, expect_sum_comm, hprod_c]
  congr 1
  have ht' : ∀ a', (𝔼 s : BitString n → Bool,
      signVal (a' ⬝ᵥ b) * (signVal (s a) * signVal (s a'))) =
      if a' = a then signVal (a ⬝ᵥ b) else 0 := fun a' => by
    rw [← mul_expect, expect_signVal_mul_apply]
    by_cases ha : a' = a
    · subst ha
      simp only [↓reduceIte, mul_one]
    · simp only [ha, Ne.symm ha, ↓reduceIte, mul_zero]
  simp_rw [ht']
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]

/-- Off-diagonal `V`-block covariance vanishes for `b₁ ≠ b₂`. -/
private theorem expect_stepV_mul_stepV_of_ne {n : ℕ} {b₁ b₂ : BitString n} (hb : b₁ ≠ b₂) :
    𝔼 s : BitString n → Bool, stepV n s b₁ * stepV n s b₂ = 0 := by
  simp only [stepV]
  set c₂ := Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n))
  have hrew : ∀ s : BitString n → Bool,
      c₂ * (∑ a₁, signVal (a₁ ⬝ᵥ b₁) * signVal (s a₁)) *
        (c₂ * ∑ a₂, signVal (a₂ ⬝ᵥ b₂) * signVal (s a₂)) =
      c₂ ^ 2 * ∑ a₁, ∑ a₂,
        (signVal (a₁ ⬝ᵥ b₁) * signVal (a₂ ⬝ᵥ b₂)) * (signVal (s a₁) * signVal (s a₂)) :=
    fun s => by
      rw [show c₂ * (∑ a₁, signVal (a₁ ⬝ᵥ b₁) * signVal (s a₁)) *
            (c₂ * ∑ a₂, signVal (a₂ ⬝ᵥ b₂) * signVal (s a₂)) =
          c₂ ^ 2 * ((∑ a₁, signVal (a₁ ⬝ᵥ b₁) * signVal (s a₁)) *
            ∑ a₂, signVal (a₂ ⬝ᵥ b₂) * signVal (s a₂)) by ring, sum_mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [hrew]
  rw [← mul_expect, expect_sum_comm]
  have hinner : ∀ a₁ : BitString n, (𝔼 s : BitString n → Bool, ∑ a₂,
      (signVal (a₁ ⬝ᵥ b₁) * signVal (a₂ ⬝ᵥ b₂)) * (signVal (s a₁) * signVal (s a₂))) =
      signVal ((b₁ + b₂) ⬝ᵥ a₁) := fun a₁ => by
    rw [expect_sum_comm]
    have ht' : ∀ a₂, (𝔼 s : BitString n → Bool,
        (signVal (a₁ ⬝ᵥ b₁) * signVal (a₂ ⬝ᵥ b₂)) * (signVal (s a₁) * signVal (s a₂))) =
        if a₂ = a₁ then signVal ((b₁ + b₂) ⬝ᵥ a₁) else 0 := fun a₂ => by
      rw [← mul_expect, expect_signVal_mul_apply]
      by_cases ha : a₂ = a₁
      · subst ha
        simp only [↓reduceIte, mul_one, add_dotProduct, Bool.add_eq_xor, signVal_xor,
          dotProduct_comm b₁ a₂, dotProduct_comm b₂ a₂]
      · simp only [ha, Ne.symm ha, ↓reduceIte, mul_zero]
    simp_rw [ht']
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  simp_rw [hinner]
  rw [sum_signVal_dotProduct]
  simp only [show b₁ + b₂ ≠ 0 from fun h => hb (bitString_add_eq_zero_iff.1 h), ↓reduceIte,
    mul_zero]

/-- Off-diagonal covariance bound: for distinct `i₁ ≠ i₂ : Fin (2 * 2 ^ n)`,
`|𝔼 s, stepW n s i₁ * stepW n s i₂| ≤ rtEps n / (rtSteps n * √(2 ^ n))`. -/
theorem abs_expect_stepW_mul_le {n : ℕ} (hn : 1 ≤ n) {i₁ i₂ : Fin (2 * 2 ^ n)} (hne : i₁ ≠ i₂) :
    |𝔼 s : BitString n → Bool, stepW n s i₁ * stepW n s i₂| ≤
      rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n)) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have hrhs := rtStepCov_nonneg hn
  simp only [stepW]
  have hne' : (idxEquiv n).symm i₁ ≠ (idxEquiv n).symm i₂ := fun h =>
    hne ((idxEquiv n).symm.injective h)
  cases h1 : (idxEquiv n).symm i₁ with
  | inl a₁ =>
    cases h2 : (idxEquiv n).symm i₂ with
    | inl a₂ =>
      have ha : a₁ ≠ a₂ := fun h => hne' (by rw [h1, h2, h])
      simp only [Sum.elim_inl, stepU]
      have hmul : ∀ s : BitString n → Bool, Real.sqrt (rtEps n / (rtSteps n : ℝ)) * signVal (s a₁) *
          (Real.sqrt (rtEps n / (rtSteps n : ℝ)) * signVal (s a₂)) =
          (rtEps n / (rtSteps n : ℝ)) * (signVal (s a₁) * signVal (s a₂)) := fun s => by
        linear_combination (signVal (s a₁) * signVal (s a₂)) *
          Real.mul_self_sqrt (show 0 ≤ rtEps n / (rtSteps n : ℝ) by positivity)
      simp_rw [hmul]
      rw [← mul_expect, expect_signVal_mul_apply]
      simp only [ha, ↓reduceIte, mul_zero, abs_zero]
      exact hrhs
    | inr b =>
      simp only [Sum.elim_inl, Sum.elim_inr, expect_stepU_mul_stepV hn, abs_mul, abs_signVal,
        mul_one, abs_of_nonneg hrhs, le_rfl]
  | inr b₁ =>
    cases h2 : (idxEquiv n).symm i₂ with
    | inl a =>
      simp only [Sum.elim_inr, Sum.elim_inl]
      simp_rw [mul_comm (stepV n _ b₁)]
      simp only [expect_stepU_mul_stepV hn, abs_mul, abs_signVal, mul_one, abs_of_nonneg hrhs,
        le_rfl]
    | inr b₂ =>
      have hb : b₁ ≠ b₂ := fun h => hne' (by rw [h1, h2, h])
      simp only [Sum.elim_inr, expect_stepV_mul_stepV_of_ne hb, abs_zero]
      exact hrhs

/-- Stopped walk: freezes once any coordinate leaves `[-1/2, 1/2]`. -/
private noncomputable def stoppedWalk (n : ℕ) :
    ℕ → (Fin (rtSteps n) → (BitString n → Bool)) → (Fin (2 * 2 ^ n) → ℝ)
  | 0, _ => 0
  | j + 1, S =>
    let prev := stoppedWalk n j S
    if hj : j < rtSteps n then if ∀ i, |prev i| ≤ 1 / 2 then prev + stepW n (S ⟨j, hj⟩) else prev
    else prev

private theorem stoppedWalk_eq_of_eq_lt {n j : ℕ}
    {S₁ S₂ : Fin (rtSteps n) → (BitString n → Bool)}
    (h : ∀ r : Fin (rtSteps n), r.val < j → S₁ r = S₂ r) :
    stoppedWalk n j S₁ = stoppedWalk n j S₂ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [stoppedWalk, ih fun r hr => h r (Nat.lt_succ_of_lt hr)]
    split_ifs with hj _
    · rw [h ⟨j, hj⟩ (Nat.lt_succ_self j)]
    all_goals rfl

private theorem stoppedWalk_eq_walkPos_of_inBox {n j : ℕ}
    (S : Fin (rtSteps n) → (BitString n → Bool)) (hj : j ≤ rtSteps n)
    (hbox : ∀ r ≤ j, ∀ i, |walkPos n r S i| ≤ 1 / 2) : stoppedWalk n j S = walkPos n j S := by
  induction j with
  | zero => funext i; simp only [stoppedWalk, walkPos, Pi.zero_apply, Nat.not_lt_zero,
      filter_false, sum_empty]
  | succ j ih =>
    have hprev := ih (Nat.le_of_succ_le hj) (fun r hr => hbox r (Nat.le_succ_of_le hr))
    have hlt : j < rtSteps n := hj
    have hbox_j : ∀ i, |stoppedWalk n j S i| ≤ 1 / 2 := by rw [hprev]; exact hbox j (Nat.le_succ j)
    have hstep : stoppedWalk n (j + 1) S = stoppedWalk n j S + stepW n (S ⟨j, hlt⟩) := by
      simp only [stoppedWalk, hlt, ↓reduceDIte]; exact ite_eq_left_iff.2 fun h => absurd hbox_j h
    rw [hstep, hprev]; funext i; simp only [Pi.add_apply, walkPos]
    have hfilt : (univ.filter fun r : Fin (rtSteps n) => r.val < j + 1) =
        insert ⟨j, hlt⟩ (univ.filter fun r : Fin (rtSteps n) => r.val < j) := by
      ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [hfilt, sum_insert (by simp only [mem_filter, mem_univ, true_and, lt_self_iff_false,
      not_false_eq_true]), add_comm]

private theorem abs_stoppedWalk_le_one {n : ℕ} (hn : 1 ≤ n) :
    ∀ (j : ℕ) (S : Fin (rtSteps n) → (BitString n → Bool)) (i : Fin (2 * 2 ^ n)),
      |stoppedWalk n j S i| ≤ 1 := by
  have hstep_le : ∀ s i, |stepW n s i| ≤ 1 / 2 := fun s i => by
    have hN : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    have hsq : rtEps n * (2 : ℝ) ^ n / (rtSteps n : ℝ) ≤ (1 / 2) ^ 2 := by
      rw [show (rtSteps n : ℝ) = ((2 : ℝ) ^ n) ^ 11 by simp only [rtSteps, Nat.cast_pow,
        Nat.cast_ofNat], div_le_iff₀ (by positivity)]
      nlinarith [rtEps_lt_one_div_56 hn, le_self_pow₀ (by linarith : (1 : ℝ) ≤ (2 : ℝ) ^ n)
        (by norm_num : 11 ≠ 0)]
    exact (abs_stepW_le hn s i).trans
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num)))
  intro j; induction j with
  | zero => intro S i; simp only [stoppedWalk, Pi.zero_apply, abs_zero, zero_le_one]
  | succ j ih =>
    intro S i; simp only [stoppedWalk]
    split_ifs with hj hbox
    · simp only [Pi.add_apply]; linarith [abs_add_le (stoppedWalk n j S i) (stepW n (S ⟨j, hj⟩) i),
        hbox i, hstep_le (S ⟨j, hj⟩) i]
    all_goals exact ih S i

/-- Cubic-and-higher tail bound for a single step `w` with `|w i| ≤ δ` inside `[-1/2, 1/2]^M`. -/
private theorem sum_ge_three_shiftedCoeff_le {M : ℕ} {f : BitString M → ℝ}
    (hf : ∀ x, |f x| ≤ 1) {z w : Fin M → ℝ} (hz : ∀ i, |z i| ≤ 1 / 2)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hw : ∀ i, |w i| ≤ δ) (hsmall : 2 * (M : ℝ) * δ ≤ 1 / 2) :
    |∑ T : Finset (Fin M) with 3 ≤ #T, shiftedCoeff f z T * ∏ i ∈ T, w i| ≤
      2 * (2 * (M : ℝ) * δ) ^ 3 := by
  have hstep1 : |∑ T : Finset (Fin M) with 3 ≤ #T, shiftedCoeff f z T * ∏ i ∈ T, w i| ≤
      ∑ k ∈ Ico 3 (M + 1), (2 * (M : ℝ) * δ) ^ k := by
    calc |∑ T : Finset (Fin M) with 3 ≤ #T, shiftedCoeff f z T * ∏ i ∈ T, w i|
        ≤ ∑ T : Finset (Fin M) with 3 ≤ #T, |shiftedCoeff f z T * ∏ i ∈ T, w i| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ T : Finset (Fin M) with 3 ≤ #T, (2 * δ) ^ #T := sum_le_sum fun T _ => by
          rw [abs_mul, abs_prod, mul_pow]
          have hprod : ∏ i ∈ T, |w i| ≤ δ ^ #T :=
            (show ∏ i ∈ T, |w i| ≤ ∏ _i ∈ T, δ by gcongr with i; exact hw i).trans_eq (prod_const δ)
          exact mul_le_mul (abs_shiftedCoeff_le_two_pow hf hz T) hprod
            (by positivity) (by positivity)
      _ = ∑ k ∈ Ico 3 (M + 1), ∑ _T ∈ (univ.filter fun T : Finset (Fin M) => #T = k),
            (2 * δ) ^ k := by
          rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Ico 3 (M + 1)) (fun T hT =>
            mem_Ico.2 ⟨(mem_filter.1 hT).2, Nat.lt_succ_of_le (by
              simpa only [card_univ, Fintype.card_fin] using card_le_univ T)⟩)]
          refine sum_congr rfl fun k hk => ?_
          have hf' : (univ.filter fun T : Finset (Fin M) => 3 ≤ #T).filter (fun T => #T = k) =
              univ.filter fun T : Finset (Fin M) => #T = k := by
            ext T; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_Ico.1 hk).1, h⟩⟩
          rw [hf']; exact sum_congr rfl fun T hT => by rw [(mem_filter.1 hT).2]
      _ ≤ ∑ k ∈ Ico 3 (M + 1), (2 * (M : ℝ) * δ) ^ k := sum_le_sum fun k _ => by
          rw [sum_const, nsmul_eq_mul]
          have hc : #(univ.filter fun T : Finset (Fin M) => #T = k) = M.choose k := by
            rw [show (univ.filter fun T : Finset (Fin M) => #T = k) =
                (univ : Finset (Fin M)).powersetCard k by
              ext T; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ],
              card_powersetCard, card_univ, Fintype.card_fin]
          have hch : (M.choose k : ℝ) ≤ (M : ℝ) ^ k :=
            (Nat.choose_le_pow_div (α := ℝ) k M).trans
              (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k))
          rw [hc]
          calc (M.choose k : ℝ) * (2 * δ) ^ k ≤ (M : ℝ) ^ k * (2 * δ) ^ k :=
                mul_le_mul_of_nonneg_right hch (by positivity)
            _ = (2 * (M : ℝ) * δ) ^ k := by rw [← mul_pow]; ring_nf
  set r := 2 * (M : ℝ) * δ
  have hr0 : 0 ≤ r := by positivity
  have hsum_nn : 0 ≤ ∑ k ∈ Ico 3 (M + 1), r ^ k := sum_nonneg fun _ _ => pow_nonneg hr0 _
  have hmul : (1 - r) * ∑ k ∈ Ico 3 (M + 1), r ^ k ≤ r ^ 3 := by
    by_cases hM3 : 3 ≤ M + 1
    · linarith [geom_sum_Ico_mul (x := r) hM3, pow_nonneg hr0 (M + 1)]
    · rw [Ico_eq_empty_of_le (by omega), sum_empty, mul_zero]; exact pow_nonneg hr0 3
  nlinarith

/-- Split a sum over all subsets of `Fin M` into cardinality `0`, `1`, `2`, and `≥ 3`. -/
private theorem sum_card_split_three {M : ℕ} (φ : Finset (Fin M) → ℝ) :
    ∑ T : Finset (Fin M), φ T =
      φ ∅ + (∑ T with #T = 1, φ T) + (∑ T with #T = 2, φ T) + (∑ T with 3 ≤ #T, φ T) := by
  have h1 := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin M)))
    (fun T => #T = 0) φ
  have h2 := sum_filter_add_sum_filter_not (univ.filter fun T : Finset (Fin M) => ¬ #T = 0)
    (fun T => #T = 1) φ
  have h3 := sum_filter_add_sum_filter_not ((univ.filter fun T : Finset (Fin M) =>
    ¬ #T = 0).filter fun T => ¬ #T = 1) (fun T => #T = 2) φ
  rw [show (univ.filter fun T : Finset (Fin M) => #T = 0) = {∅} by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero], sum_singleton] at h1
  have hf : ∀ (P : Finset (Fin M) → Prop) [DecidablePred P] (Q : Finset (Fin M) → Prop)
      [DecidablePred Q], (∀ T, P T ↔ Q T) → univ.filter P = univ.filter Q :=
    fun _ _ _ _ h => by
      ext T
      simp only [mem_filter, mem_univ, true_and, h]
  simp only [filter_filter] at h2 h3
  rw [hf (fun T => (¬ #T = 0 ∧ ¬ #T = 1) ∧ #T = 2) (fun T => #T = 2) (fun T => by omega),
    hf (fun T => (¬ #T = 0 ∧ ¬ #T = 1) ∧ ¬ #T = 2) (fun T => 3 ≤ #T) (fun T => by omega)] at h3
  rw [hf (fun T => ¬ #T = 0 ∧ #T = 1) (fun T => #T = 1) (fun T => by omega)] at h2
  linarith

/-- Truncation vs stopped-walk coupling bound for any bounded `g : BitString (2 * 2 ^ n) → ℝ`. -/
private theorem discreteRT_trunc_sub_stopped_le {n : ℕ} (hn : 1 ≤ n)
    {g : BitString (2 * 2 ^ n) → ℝ} (hg_le : ∀ x, |g x| ≤ 1) :
    |𝔼 traj : Fin (rtSteps n) → (BitString n → Bool),
      (multilinearExt g (truncVec (finalPos n traj)) -
        multilinearExt g (stoppedWalk n (rtSteps n) traj))| ≤
      8 * ((rtSteps n : ℝ) + 1) * (2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ 14 := by
  let M := 2 * 2 ^ n
  have hpt : ∀ traj : Fin (rtSteps n) → (BitString n → Bool),
      |multilinearExt g (truncVec (finalPos n traj)) -
        multilinearExt g (stoppedWalk n (rtSteps n) traj)| ≤
        2 * ∑ r ∈ range (rtSteps n + 1), ∑ i : Fin M,
          if (1 / 2 : ℝ) < |walkPos n r traj i| then (1 : ℝ) else 0 := fun traj => by
    by_cases hall : ∀ r ≤ rtSteps n, ∀ i : Fin M, |walkPos n r traj i| ≤ 1 / 2
    · rw [stoppedWalk_eq_walkPos_of_inBox traj le_rfl hall,
        show truncVec (finalPos n traj) = walkPos n (rtSteps n) traj from
          funext fun i => trunc1_eq_of_abs_le_one ((hall _ le_rfl i).trans (by norm_num)),
        sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        split_ifs <;> norm_num)
    · push Not at hall
      obtain ⟨r₀, hr₀, i₀, hi₀⟩ := hall
      have h1 : |multilinearExt g (truncVec (finalPos n traj))| ≤ 1 :=
        abs_multilinearExt_le_one hg_le (fun i => abs_trunc1_le_one (finalPos n traj i))
      have h2 : |multilinearExt g (stoppedWalk n (rtSteps n) traj)| ≤ 1 :=
        abs_multilinearExt_le_one hg_le (abs_stoppedWalk_le_one hn (rtSteps n) traj)
      have hge_in : (1 : ℝ) ≤ ∑ i : Fin M,
          if (1 / 2 : ℝ) < |walkPos n r₀ traj i| then (1 : ℝ) else 0 := by
        simpa only [hi₀, ↓reduceIte] using single_le_sum
          (f := fun i : Fin M => if (1 / 2 : ℝ) < |walkPos n r₀ traj i| then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (mem_univ i₀)
      have hge : (1 : ℝ) ≤ ∑ r ∈ range (rtSteps n + 1), ∑ i : Fin M,
          if (1 / 2 : ℝ) < |walkPos n r traj i| then (1 : ℝ) else 0 :=
        hge_in.trans (single_le_sum
          (f := fun r => ∑ i : Fin M, if (1 / 2 : ℝ) < |walkPos n r traj i| then (1 : ℝ) else 0)
          (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          (mem_range.2 (Nat.lt_succ_of_le hr₀)))
      linarith [abs_sub (multilinearExt g (truncVec (finalPos n traj)))
        (multilinearExt g (stoppedWalk n (rtSteps n) traj))]
  calc _ ≤ 𝔼 traj, |multilinearExt g (truncVec (finalPos n traj)) -
          multilinearExt g (stoppedWalk n (rtSteps n) traj)| := abs_expect_le _ _
    _ ≤ 𝔼 traj, 2 * ∑ r ∈ range (rtSteps n + 1), ∑ i : Fin M,
          if (1 / 2 : ℝ) < |walkPos n r traj i| then (1 : ℝ) else 0 :=
        expect_le_expect fun traj _ => hpt traj
    _ = 2 * ∑ r ∈ range (rtSteps n + 1), ∑ i : Fin M,
          𝔼 traj, (if (1 / 2 : ℝ) < |walkPos n r traj i| then (1 : ℝ) else 0) := by
        rw [← mul_expect, expect_sum_comm]
        congr 1
        exact sum_congr rfl fun r _ => expect_sum_comm _ _ _
    _ ≤ 2 * ∑ _r ∈ range (rtSteps n + 1), ∑ _i : Fin M, 2 * Real.exp (-(1 / (8 * rtEps n))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => sum_le_sum fun i _ =>
          hoeffding_walk_tail hn (Nat.lt_succ_iff.1 (mem_range.1 hr)) i) (by norm_num)
    _ = 8 * ((rtSteps n : ℝ) + 1) * (2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ 14 := by
        rw [exp_neg_inv_eight_rtEps hn]
        simp only [sum_const, card_univ, Fintype.card_fin, card_range, nsmul_eq_mul, M,
          Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- Single-step expected cubic-and-higher Taylor tail bound for `stepW n` inside `[-1/2, 1/2]^M`. -/
private theorem expect_stepW_cubic_tail_le {n : ℕ} (hn : 1 ≤ n)
    {g : BitString (2 * 2 ^ n) → ℝ} (hg_le : ∀ x, |g x| ≤ 1)
    {z : Fin (2 * 2 ^ n) → ℝ} (hbox : ∀ i, |z i| ≤ 1 / 2) :
    |𝔼 a : BitString n → Bool,
      ∑ T : Finset (Fin (2 * 2 ^ n)) with 3 ≤ #T,
        shiftedCoeff g z T * ∏ i ∈ T, stepW n a i| ≤
      128 / ((rtSteps n : ℝ) * (2 : ℝ) ^ n) := by
  let M := 2 * 2 ^ n
  set δ := Real.sqrt (rtEps n * (2 : ℝ) ^ n / (rtSteps n : ℝ))
  have hN2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have ht_eq : (rtSteps n : ℝ) = ((2 : ℝ) ^ n) ^ 11 := by
    simp only [rtSteps, Nat.cast_pow, Nat.cast_ofNat]
  have hδ_le : δ ≤ 1 / ((2 : ℝ) ^ n) ^ 5 := by
    have heps_le1 : rtEps n ≤ 1 := by linarith [rtEps_lt_one_div_56 hn]
    have hsq : rtEps n * (2 : ℝ) ^ n / (rtSteps n : ℝ) ≤ (1 / ((2 : ℝ) ^ n) ^ 5) ^ 2 := by
      rw [ht_eq, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 11 by positivity]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have h2Mδ : 2 * (M : ℝ) * δ ≤ 4 / ((2 : ℝ) ^ n) ^ 4 := by
    rw [show (M : ℝ) = 2 * (2 : ℝ) ^ n by
      simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]]
    refine (mul_le_mul_of_nonneg_left hδ_le (by positivity)).trans_eq ?_
    field_simp
    ring
  have hsmall : 2 * (M : ℝ) * δ ≤ 1 / 2 :=
    h2Mδ.trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      ((show (16 : ℝ) = 2 ^ 4 by norm_num).trans_le
        (pow_le_pow_left₀ (by norm_num) hN2 4))).trans (by norm_num))
  calc _ ≤ 𝔼 a : BitString n → Bool,
          |∑ T : Finset (Fin M) with 3 ≤ #T, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i| :=
        abs_expect_le _ _
    _ ≤ 𝔼 _a : BitString n → Bool, 2 * (2 * (M : ℝ) * δ) ^ 3 := expect_le_expect fun a _ =>
        sum_ge_three_shiftedCoeff_le hg_le hbox (Real.sqrt_nonneg _)
          (abs_stepW_le hn a) hsmall
    _ = 2 * (2 * (M : ℝ) * δ) ^ 3 := expect_const univ_nonempty _
    _ ≤ 2 * (4 / ((2 : ℝ) ^ n) ^ 4) ^ 3 := by gcongr
    _ = 128 / ((rtSteps n : ℝ) * (2 : ℝ) ^ n) := by
        rw [ht_eq]
        field_simp
        ring

/-- Single hybrid-step bound for `stoppedWalk` against an unbounded fan-in circuit `C`. -/
private theorem stoppedWalk_step_ac0_le {n d S s : ℕ} (hn : 1 ≤ n)
    (C : Circuit Unbounded.signature (2 * 2 ^ n) 1)
    (hd : C.depth ≤ d) (hS : C.size ≤ S) (hs : 2 ≤ s)
    (hℓ2 : 2 ≤ (2 * 2 ^ n) / (16 * s + 1) ^ (d + 1)) (j : Fin (rtSteps n)) :
    let f : BooleanFunction (2 * 2 ^ n) := fun x => C.eval Unbounded.interpretation x 0
    let g : BitString (2 * 2 ^ n) → ℝ := fun x => signVal (f x)
    |𝔼 traj : Fin (rtSteps n) → (BitString n → Bool),
      (multilinearExt g (stoppedWalk n (j.val + 1) traj) -
        multilinearExt g (stoppedWalk n j.val traj))| ≤
      (4 * rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
        Unbounded.ac0L1TwoBound (2 * 2 ^ n) (d + 1) (S + 2) s +
        128 / ((rtSteps n : ℝ) * (2 : ℝ) ^ n) := by
  intro f g
  let M := 2 * 2 ^ n
  have hC : C.Computes Unbounded.interpretation (single f) := fun x => funext fun k => by
    rw [Subsingleton.elim k 0]
    rfl
  have hg_le : ∀ x, |g x| ≤ 1 := fun x => (abs_signVal (f x)).le
  rw [← Fintype.expect_expect_update _ j]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun traj _ => ?_)
  set z := stoppedWalk n j.val traj
  have hign : ∀ a, stoppedWalk n j.val (Function.update traj j a) = z := fun a =>
    stoppedWalk_eq_of_eq_lt fun r hr =>
      Function.update_of_ne (fun h => by subst h; exact lt_irrefl _ hr) a traj
  have hnext : ∀ a, stoppedWalk n (j.val + 1) (Function.update traj j a) =
      if ∀ i, |z i| ≤ 1 / 2 then z + stepW n a else z := fun a => by
    simp only [stoppedWalk, j.isLt, ↓reduceDIte, hign a]
    split_ifs
    · rw [show (⟨j.val, j.isLt⟩ : Fin (rtSteps n)) = j from Fin.eta j j.isLt, Function.update_self]
    · rfl
  by_cases hbox : ∀ i, |z i| ≤ 1 / 2
  · have hinc : ∀ a, multilinearExt g (stoppedWalk n (j.val + 1) (Function.update traj j a)) -
        multilinearExt g (stoppedWalk n j.val (Function.update traj j a)) =
      (∑ T : Finset (Fin M) with #T = 1, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i) +
      (∑ T : Finset (Fin M) with #T = 2, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i) +
      (∑ T : Finset (Fin M) with 3 ≤ #T, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i) := fun a => by
      rw [hnext a, hign a, ite_eq_left_iff.2 (fun h => absurd hbox h), multilinearExt_add,
        sum_card_split_three]
      rw [prod_empty, mul_one, shiftedCoeff_empty]
      ring
    simp_rw [hinc]
    rw [expect_add_distrib, expect_add_distrib]
    have hdeg1 : (𝔼 a : BitString n → Bool,
        ∑ T : Finset (Fin M) with #T = 1, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i) = 0 := by
      rw [expect_sum_comm]
      exact sum_eq_zero fun T hT => by
        obtain ⟨i, rfl⟩ := card_eq_one.1 (mem_filter.1 hT).2
        simp only [prod_singleton, ← mul_expect, expect_stepW, mul_zero]
    have hdeg2 : |𝔼 a : BitString n → Bool,
        ∑ T : Finset (Fin M) with #T = 2, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i| ≤
        (4 * rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
          Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s := by
      rw [expect_sum_comm]
      calc _ ≤ ∑ T : Finset (Fin M) with #T = 2,
              |𝔼 a : BitString n → Bool, shiftedCoeff g z T * ∏ i ∈ T, stepW n a i| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ T : Finset (Fin M) with #T = 2,
              (rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) * |shiftedCoeff g z T| :=
            sum_le_sum fun T hT => by
              obtain ⟨i₁, i₂, hne, rfl⟩ := card_eq_two.1 (mem_filter.1 hT).2
              rw [← mul_expect, abs_mul, mul_comm |shiftedCoeff g z {i₁, i₂}|]
              simp_rw [prod_pair hne]
              exact mul_le_mul_of_nonneg_right (abs_expect_stepW_mul_le hn hne) (abs_nonneg _)
        _ = (rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
              ∑ T : Finset (Fin M) with #T = 2, |shiftedCoeff g z T| := (mul_sum _ _ _).symm
        _ ≤ (rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
              (4 * Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s) := mul_le_mul_of_nonneg_left
              (Unbounded.sum_abs_shiftedCoeff_two_le_of_computes hC hd hS hs hℓ2 hbox)
              (rtStepCov_nonneg hn)
        _ = (4 * rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
              Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s := by ring
    rw [hdeg1, zero_add]
    exact (abs_add_le _ _).trans (add_le_add hdeg2 (expect_stepW_cubic_tail_le hn hg_le hbox))
  · have hzero : ∀ a, multilinearExt g (stoppedWalk n (j.val + 1) (Function.update traj j a)) -
        multilinearExt g (stoppedWalk n j.val (Function.update traj j a)) = 0 := fun a => by
      rw [hnext a, hign a]
      simp only [hbox, ↓reduceIte, sub_self]
    simp_rw [hzero]
    rw [expect_const univ_nonempty, abs_zero]
    have hbn : 0 ≤ Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s := by
      rw [Unbounded.ac0L1TwoBound]
      positivity
    have := rtEps_pos hn
    positivity

/-- Explicit `AC⁰` indistinguishability upper bound for `discreteRT n` vs uniform on `2 * 2 ^ n`
bits at depth `d`, size `S`, and switching parameter `s`. -/
@[expose] noncomputable def rtAC0Bound (n d S s : ℕ) : ℝ :=
  (4 * rtEps n / Real.sqrt ((2 : ℝ) ^ n)) *
      Unbounded.ac0L1TwoBound (2 * 2 ^ n) (d + 1) (S + 2) s +
    128 / (2 : ℝ) ^ n +
    8 * ((rtSteps n : ℝ) + 1) * (2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ 14

/-- **Unconditional `AC⁰` indistinguishability theorem for the discrete Raz–Tal distribution**
(step after [RazTal2022]): for every `n ≥ 1`, every unbounded fan-in circuit
`C : Circuit Unbounded.signature (2 * 2 ^ n) 1` of depth `≤ d` and size `≤ S`, and every switching
parameter `s ≥ 2` with `2 ≤ (2 * 2 ^ n) / (16 * s + 1) ^ (d + 1)`, the acceptance probability
difference between `discreteRT n` and the uniform distribution is at most
`rtAC0Bound n d S s / 2`. -/
theorem discreteRT_ac0_indistinguishable {n d S s : ℕ} (hn : 1 ≤ n)
    (C : Circuit Unbounded.signature (2 * 2 ^ n) 1)
    (hd : C.depth ≤ d) (hS : C.size ≤ S) (hs : 2 ≤ s)
    (hℓ2 : 2 ≤ (2 * 2 ^ n) / (16 * s + 1) ^ (d + 1)) :
    |(∑ x : BitString (2 * 2 ^ n),
        discreteRTProb n x * bitVal ℝ (C.eval Unbounded.interpretation x 0)) -
      (𝔼 x : BitString (2 * 2 ^ n), bitVal ℝ (C.eval Unbounded.interpretation x 0))| ≤
      rtAC0Bound n d S s / 2 := by
  let M := 2 * 2 ^ n
  let f : BooleanFunction M := fun x => C.eval Unbounded.interpretation x 0
  let g : BitString M → ℝ := fun x => signVal (f x)
  have hg_le : ∀ x, |g x| ≤ 1 := fun x => (abs_signVal (f x)).le
  have hbit_diff :
      (∑ x : BitString M, discreteRTProb n x * bitVal ℝ (f x)) -
        (𝔼 x : BitString M, bitVal ℝ (f x)) =
        -((∑ x : BitString M, discreteRTProb n x * g x) - (𝔼 x : BitString M, g x)) / 2 := by
    have hbv : ∀ b : Bool, bitVal ℝ b = (1 - signVal b) / 2 := fun b => by
      linarith [signVal_eq_one_sub_two_mul_bitVal b]
    have h1 : ∑ x : BitString M, discreteRTProb n x * bitVal ℝ (f x) =
        (1 - ∑ x : BitString M, discreteRTProb n x * g x) / 2 := by
      have ht : ∀ x : BitString M, discreteRTProb n x * bitVal ℝ (f x) =
          (discreteRTProb n x - discreteRTProb n x * g x) / 2 := fun x => by
        rw [hbv (f x)]
        ring
      simp_rw [ht]
      rw [← sum_div, sum_sub_distrib, sum_discreteRTProb]
    have h2 : 𝔼 x : BitString M, bitVal ℝ (f x) = (1 - 𝔼 x : BitString M, g x) / 2 := by
      have ht : ∀ x : BitString M, bitVal ℝ (f x) = (1 - g x) / 2 := fun x => hbv (f x)
      simp_rw [ht]
      rw [← expect_div, expect_sub_distrib, expect_const univ_nonempty]
    rw [h1, h2]
    ring
  change |(∑ x : BitString M, discreteRTProb n x * bitVal ℝ (f x)) -
    (𝔼 x : BitString M, bitVal ℝ (f x))| ≤ rtAC0Bound n d S s / 2
  rw [hbit_diff, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [sum_discreteRTProb_mul, ← multilinearExt_zero g]
  have htri : |(𝔼 traj, multilinearExt g (truncVec (finalPos n traj))) - multilinearExt g 0| ≤
      |𝔼 traj, (multilinearExt g (truncVec (finalPos n traj)) -
          multilinearExt g (stoppedWalk n (rtSteps n) traj))| +
        |(𝔼 traj, multilinearExt g (stoppedWalk n (rtSteps n) traj)) - multilinearExt g 0| := by
    rw [show (𝔼 traj, multilinearExt g (truncVec (finalPos n traj))) - multilinearExt g 0 =
        (𝔼 traj, (multilinearExt g (truncVec (finalPos n traj)) -
            multilinearExt g (stoppedWalk n (rtSteps n) traj))) +
          ((𝔼 traj, multilinearExt g (stoppedWalk n (rtSteps n) traj)) - multilinearExt g 0) by
      rw [expect_sub_distrib]
      ring]
    exact abs_add_le _ _
  have hpartA := discreteRT_trunc_sub_stopped_le hn hg_le
  have hpartB : |(𝔼 traj : Fin (rtSteps n) → (BitString n → Bool),
      multilinearExt g (stoppedWalk n (rtSteps n) traj)) - multilinearExt g 0| ≤
      (4 * rtEps n / Real.sqrt ((2 : ℝ) ^ n)) *
        Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s + 128 / (2 : ℝ) ^ n := by
    have hdiff_eq : (𝔼 traj : Fin (rtSteps n) → (BitString n → Bool),
          multilinearExt g (stoppedWalk n (rtSteps n) traj)) - multilinearExt g 0 =
        ∑ j : Fin (rtSteps n), 𝔼 traj : Fin (rtSteps n) → (BitString n → Bool),
          (multilinearExt g (stoppedWalk n (j.val + 1) traj) -
            multilinearExt g (stoppedWalk n j.val traj)) := by
      rw [← expect_sum_comm, ← expect_const
        (s := (univ : Finset (Fin (rtSteps n) → BitString n → Bool)))
        univ_nonempty (multilinearExt g 0), ← expect_sub_distrib]
      refine expect_congr rfl fun traj _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        multilinearExt g (stoppedWalk n (j + 1) traj) - multilinearExt g (stoppedWalk n j traj)),
        sum_range_sub (fun j => multilinearExt g (stoppedWalk n j traj))]
      rfl
    rw [hdiff_eq]
    calc _ ≤ ∑ j : Fin (rtSteps n),
            |𝔼 traj : Fin (rtSteps n) → (BitString n → Bool),
              (multilinearExt g (stoppedWalk n (j.val + 1) traj) -
                multilinearExt g (stoppedWalk n j.val traj))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (rtSteps n), ((4 * rtEps n / ((rtSteps n : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
            Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s +
            128 / ((rtSteps n : ℝ) * (2 : ℝ) ^ n)) :=
          sum_le_sum fun j _ => stoppedWalk_step_ac0_le hn C hd hS hs hℓ2 j
      _ = (4 * rtEps n / Real.sqrt ((2 : ℝ) ^ n)) *
            Unbounded.ac0L1TwoBound M (d + 1) (S + 2) s + 128 / (2 : ℝ) ^ n := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : (0 : ℝ) < (rtSteps n : ℝ) := by
            rw [rtSteps]
            positivity
          field_simp
  rw [rtAC0Bound]
  linarith [htri, hpartA, hpartB]

/-! ### Section 4: Concentration of `goodYesSet` and `goodNoSet`, and TV conditioning bound -/

/-- Binary linear map `A v` over `ZMod 2` acting on bit strings via `toZModSpace`. -/
@[expose] def matVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (v : BitString m) : BitString n :=
  (toZModSpace (Fin n)).symm (A.mulVec (toZModSpace (Fin m) v))

/-- Bilinear real-valued shifted Forrelation `N⁻¹ * N⁻¹/² * ∑_{x,y} (-1)^((x+x')·y) u_x v_y`. -/
@[expose] noncomputable def shiftedForrReal {n : ℕ} (u v : BitString n → ℝ)
    (x' : BitString n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
    ∑ x : BitString n, ∑ y : BitString n, signVal ((x + x') ⬝ᵥ y) * u x * v y

/-- On `±1`-valued sign functions, `shiftedForrReal` coincides with `shiftedForrelation`. -/
theorem shiftedForrReal_signVal {n : ℕ} (f g : BitString n → Bool) (x' : BitString n) :
    shiftedForrReal (fun x => signVal (f x)) (fun y => signVal (g y)) x' =
      shiftedForrelation f g x' := by
  rw [shiftedForrReal, shiftedForrelation]
  simp only [walshHat]
  rw [sum_comm]
  have hterm : ∀ y : BitString n,
      signVal (x' ⬝ᵥ y) * signVal (g y) *
          (((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, signVal (x ⬝ᵥ y) * signVal (f x)) =
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ x : BitString n, signVal ((x + x') ⬝ᵥ y) * signVal (f x) * signVal (g y) := by
    intro y
    rw [mul_left_comm (signVal (x' ⬝ᵥ y) * signVal (g y)), mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [add_dotProduct, Bool.add_eq_xor, signVal_xor]
    ring
  simp_rw [hterm, ← mul_sum]
  ring

/-- Boundedness of `shiftedForrReal`: if `|u x| ≤ 1` and `|v y| ≤ 1`, then
`|shiftedForrReal u v x'| ≤ 1`. -/
theorem abs_shiftedForrReal_le_one {n : ℕ} {u v : BitString n → ℝ}
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ y, |v y| ≤ 1) (x' : BitString n) :
    |shiftedForrReal u v x'| ≤ 1 := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set Hv : BitString n → ℝ := fun x =>
    (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ y : BitString n, signVal ((x + x') ⬝ᵥ y) * v y
  have hrew : shiftedForrReal u v x' = ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, u x * Hv x := by
    rw [shiftedForrReal, mul_assoc]; congr 1; rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [Hv]; rw [mul_left_comm (u x)]; congr 1; rw [mul_sum]
    refine sum_congr rfl fun _ _ => by ring
  have hcard : ∀ w : BitString n → ℝ, (∀ z, |w z| ≤ 1) → ∑ z, w z ^ 2 ≤ (2 : ℝ) ^ n := fun w hw =>
    (sum_le_sum fun z _ => (sq_le_one_iff_abs_le_one _).2 (hw z)).trans_eq (by
      rw [sum_const, card_univ, BitString.card, nsmul_eq_mul, mul_one, Nat.cast_pow,
        Nat.cast_ofNat])
  rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
  have hsum : |∑ x : BitString n, u x * Hv x| ≤ (2 : ℝ) ^ n := by
    calc _ ≤ ∑ x : BitString n, |u x * Hv x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : BitString n, (u x ^ 2 + Hv x ^ 2) / 2 := sum_le_sum fun x _ => by
          rw [abs_mul]; nlinarith [sq_nonneg (|u x| - |Hv x|), sq_abs (u x), sq_abs (Hv x)]
      _ = (∑ x, u x ^ 2 + ∑ x, Hv x ^ 2) / 2 := by rw [← sum_div, sum_add_distrib]
      _ ≤ ((2 : ℝ) ^ n + (2 : ℝ) ^ n) / 2 := by
          linarith [hcard u hu, (sum_shiftedWalsh_sq v x').trans_le (hcard v hv)]
      _ = (2 : ℝ) ^ n := by ring
  calc _ ≤ ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hN.ne'

/-- Zero-mean and covariance of centered Bernoulli rounding noise `signVal (f x) - u x`. -/
private theorem sum_prod_bitProb_centered {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (x₀ : ι) :
    ∑ f : ι → Bool, (∏ x : ι, bitProb (u x) (f x)) * (signVal (f x₀) - u x₀) = 0 := by
  have hs : ∀ f : ι → Bool, (∏ x : ι, bitProb (u x) (f x)) * (signVal (f x₀) - u x₀) =
      ∏ x : ι, bitProb (u x) (f x) * if x = x₀ then signVal (f x) - u x else 1 := fun f => by
    rw [prod_mul_distrib, prod_ite_eq' univ x₀]; simp only [mem_univ, ↓reduceIte]
  simp_rw [hs]
  rw [(Fintype.prod_sum fun x b => bitProb (u x) b * if x = x₀ then signVal b - u x else 1).symm]
  refine prod_eq_zero (mem_univ x₀) ?_
  simp only [↓reduceIte, mul_sub, sum_sub_distrib, sum_bitProb_mul_signVal, ← sum_mul, sum_bitProb,
    one_mul, sub_self]

private theorem sum_prod_bitProb_centered_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (x₁ x₂ : ι) :
    ∑ f : ι → Bool, (∏ x : ι, bitProb (u x) (f x)) *
        ((signVal (f x₁) - u x₁) * (signVal (f x₂) - u x₂)) =
      if x₁ = x₂ then 1 - u x₁ ^ 2 else 0 := by
  by_cases hx : x₁ = x₂
  · subst hx; simp only [↓reduceIte]
    have hs : ∀ f : ι → Bool,
        (∏ x : ι, bitProb (u x) (f x)) * ((signVal (f x₁) - u x₁) * (signVal (f x₁) - u x₁)) =
        ∏ x : ι, bitProb (u x) (f x) *
          if x = x₁ then (signVal (f x) - u x) * (signVal (f x) - u x) else 1 := fun f => by
      rw [prod_mul_distrib, prod_ite_eq' univ x₁]; simp only [mem_univ, ↓reduceIte]
    simp_rw [hs]
    rw [(Fintype.prod_sum fun x b => bitProb (u x) b *
      if x = x₁ then (signVal b - u x) * (signVal b - u x) else 1).symm, prod_eq_single x₁]
    · simp only [↓reduceIte, Fintype.sum_bool, bitProb, signVal_false, signVal_true]; ring
    · intro x _ hne; simp only [hne, ↓reduceIte, mul_one, sum_bitProb]
    · intro h; exact absurd (mem_univ x₁) h
  · simp only [hx, ↓reduceIte]
    have hs : ∀ f : ι → Bool,
        (∏ x : ι, bitProb (u x) (f x)) * ((signVal (f x₁) - u x₁) * (signVal (f x₂) - u x₂)) =
        ∏ x : ι, bitProb (u x) (f x) * (if x = x₁ then signVal (f x) - u x else 1) *
          (if x = x₂ then signVal (f x) - u x else 1) := fun f => by
      simp_rw [mul_assoc, prod_mul_distrib]
      rw [prod_ite_eq' univ x₁, prod_ite_eq' univ x₂]; simp only [mem_univ, ↓reduceIte]
    simp_rw [hs]
    rw [(Fintype.prod_sum fun x b => bitProb (u x) b * (if x = x₁ then signVal b - u x else 1) *
      (if x = x₂ then signVal b - u x else 1)).symm]
    refine prod_eq_zero (mem_univ x₁) ?_
    simp only [↓reduceIte, hx, mul_one, mul_sub, sum_sub_distrib, sum_bitProb_mul_signVal,
      ← sum_mul, sum_bitProb, one_mul, sub_self]

/-- Zero mean and exact variance of any centered Bernoulli linear form. -/
private theorem sum_prod_bitProb_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (u c : ι → ℝ) :
    ∑ f : ι → Bool, (∏ x : ι, bitProb (u x) (f x)) * ∑ x : ι, c x * (signVal (f x) - u x) = 0 := by
  simp_rw [mul_sum]; rw [sum_comm]; refine sum_eq_zero fun x _ => ?_
  simp_rw [show ∀ f : ι → Bool, (∏ a : ι, bitProb (u a) (f a)) * (c x * (signVal (f x) - u x)) =
    c x * ((∏ a : ι, bitProb (u a) (f a)) * (signVal (f x) - u x)) from fun _ => by ring]
  rw [← mul_sum, sum_prod_bitProb_centered, mul_zero]

private theorem sum_prod_bitProb_linear_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (u c : ι → ℝ) :
    ∑ f : ι → Bool, (∏ x : ι, bitProb (u x) (f x)) *
        (∑ x : ι, c x * (signVal (f x) - u x)) ^ 2 = ∑ x : ι, c x ^ 2 * (1 - u x ^ 2) := by
  have hr : ∀ f : ι → Bool,
      (∏ a : ι, bitProb (u a) (f a)) * (∑ x : ι, c x * (signVal (f x) - u x)) ^ 2 =
      ∑ x₁ : ι, ∑ x₂ : ι, (c x₁ * c x₂) * ((∏ a : ι, bitProb (u a) (f a)) *
        ((signVal (f x₁) - u x₁) * (signVal (f x₂) - u x₂))) := fun f => by
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun x₁ _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp_rw [hr]; rw [sum_comm]; refine sum_congr rfl fun x₁ _ => ?_; rw [sum_comm]
  have ht : ∀ x₂ : ι, (∑ f : ι → Bool, (c x₁ * c x₂) * ((∏ a : ι, bitProb (u a) (f a)) *
      ((signVal (f x₁) - u x₁) * (signVal (f x₂) - u x₂)))) =
      if x₂ = x₁ then c x₁ ^ 2 * (1 - u x₁ ^ 2) else 0 := fun x₂ => by
    rw [← mul_sum, sum_prod_bitProb_centered_mul]
    by_cases hx : x₂ = x₁
    · subst hx; simp only [↓reduceIte]; ring
    · simp only [hx, Ne.symm hx, ↓reduceIte, mul_zero]
  simp_rw [ht]; simp only [sum_ite_eq', mem_univ, ↓reduceIte]

/-- Algebraic bilinear decomposition of `shiftedForrelation f g x' - shiftedForrReal u v x'` into
two linear terms and one bilinear remainder. -/
private theorem shiftedForrelation_sub_real_eq {n : ℕ} (u v : BitString n → ℝ)
    (f g : BitString n → Bool) (x' : BitString n) :
    let Hv : BitString n → ℝ := fun x =>
      (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ y, signVal ((x + x') ⬝ᵥ y) * v y
    let Hu : BitString n → ℝ := fun y =>
      (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ x, signVal ((x + x') ⬝ᵥ y) * u x
    shiftedForrelation f g x' - shiftedForrReal u v x' =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x, Hv x * (signVal (f x) - u x) +
      ((2 : ℝ) ^ n)⁻¹ * ∑ y, Hu y * (signVal (g y) - v y) +
      ((2 : ℝ) ^ n)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
        ∑ x, ∑ y, signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x) * (signVal (g y) - v y) := by
  intro Hv Hu
  rw [← shiftedForrReal_signVal, shiftedForrReal, shiftedForrReal]
  have h1 : ∀ x, Hv x * (signVal (f x) - u x) = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
      ∑ y, signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x) * v y := fun x => by
    simp only [Hv]
    rw [mul_assoc, sum_mul]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have h2 : ∀ y, Hu y * (signVal (g y) - v y) = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
      ∑ x, signVal ((x + x') ⬝ᵥ y) * u x * (signVal (g y) - v y) := fun _ => by
    simp only [Hu]
    rw [mul_assoc, sum_mul]
  simp_rw [h1, h2, ← mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun y x =>
    signVal ((x + x') ⬝ᵥ y) * u x * (signVal (g y) - v y)), ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib,
    show ∀ x y, signVal ((x + x') ⬝ᵥ y) * signVal (f x) * signVal (g y) -
        signVal ((x + x') ⬝ᵥ y) * u x * v y =
      signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x) * v y +
        signVal ((x + x') ⬝ᵥ y) * u x * (signVal (g y) - v y) +
        signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x) * (signVal (g y) - v y) from
      fun _ _ => by ring, sum_add_distrib]
  ring

/-- Second-moment bound for the bilinear rounding remainder `R₃` in
`rounding_shiftedForrelation_moments`. -/
private theorem rounding_bilinear_sq_le {n : ℕ} {u v : BitString n → ℝ}
    (hu : ∀ x, |u x| ≤ 1) (x' : BitString n) :
    ∑ f : BitString n → Bool, ∑ g : BitString n → Bool,
        (∏ x, bitProb (u x) (f x)) * (∏ y, bitProb (v y) (g y)) *
          (((2 : ℝ) ^ n)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
            ∑ x, ∑ y, signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x) *
              (signVal (g y) - v y)) ^ 2 ≤
      1 / (2 : ℝ) ^ n := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set Pf : (BitString n → Bool) → ℝ := fun f => ∏ x, bitProb (u x) (f x)
  set Pg : (BitString n → Bool) → ℝ := fun g => ∏ y, bitProb (v y) (g y)
  have hc : (((2 : ℝ) ^ n)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹) ^ 2 = (((2 : ℝ) ^ n)⁻¹) ^ 3 := by
    rw [mul_pow, inv_pow (Real.sqrt _), Real.sq_sqrt hN.le]
    ring
  have hinner : ∀ f, ∑ g, Pf f * Pg g * (((2 : ℝ) ^ n)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
        ∑ x, ∑ y, signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x) * (signVal (g y) - v y)) ^ 2 =
      (((2 : ℝ) ^ n)⁻¹) ^ 3 * ∑ y, (1 - v y ^ 2) *
      (Pf f * (∑ x, signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x)) ^ 2) := fun f => by
    simp_rw [show ∀ g, Pf f * Pg g * (((2 : ℝ) ^ n)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
        ∑ x, ∑ y, signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x) * (signVal (g y) - v y)) ^ 2 =
      (((2 : ℝ) ^ n)⁻¹) ^ 3 * Pf f *
      (Pg g * (∑ y, (∑ x, signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x)) *
        (signVal (g y) - v y)) ^ 2) from fun g => by
          rw [mul_pow, hc]
          rw [show ∑ x, ∑ y, signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x) *
              (signVal (g y) - v y) = ∑ y, (∑ x, signVal ((x + x') ⬝ᵥ y) *
              (signVal (f x) - u x)) * (signVal (g y) - v y) by
            rw [sum_comm]
            exact sum_congr rfl fun _ _ => by rw [sum_mul]]
          ring]
    rw [← mul_sum, sum_prod_bitProb_linear_sq, mul_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  change ∑ f, ∑ g, Pf f * Pg g * _ ≤ _
  simp_rw [hinner]
  rw [← mul_sum, sum_comm]
  simp_rw [show ∀ y : BitString n, ∑ f, (1 - v y ^ 2) *
      (Pf f * (∑ x, signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x)) ^ 2) =
      (1 - v y ^ 2) * ∑ x, (1 - u x ^ 2) from fun y => by
        rw [← mul_sum, sum_prod_bitProb_linear_sq]
        congr 1
        exact sum_congr rfl fun _ _ => by rw [sq (signVal _), signVal_mul_self, one_mul]]
  have hsum : ∑ y : BitString n, (1 - v y ^ 2) * ∑ x : BitString n, (1 - u x ^ 2) ≤
      ((2 : ℝ) ^ n) ^ 2 :=
    (sum_le_sum fun y _ => mul_le_mul (show 1 - v y ^ 2 ≤ 1 by linarith [sq_nonneg (v y)])
      (sum_le_sum fun x _ => show 1 - u x ^ 2 ≤ 1 by linarith [sq_nonneg (u x)])
      (sum_nonneg fun x _ => by linarith [(sq_le_one_iff_abs_le_one _).2 (hu x)])
      zero_le_one).trans_eq (by
        simp only [sum_const, card_univ, BitString.card, nsmul_eq_mul, mul_one, one_mul,
          Nat.cast_pow, Nat.cast_ofNat, sq])
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)

/-- Second-moment bound for the linear rounding terms in `rounding_shiftedForrelation_moments`. -/
private theorem rounding_linear_sq_le {n : ℕ} {u v : BitString n → ℝ}
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ y, |v y| ≤ 1) (x' : BitString n) :
    let Hv : BitString n → ℝ := fun x =>
      (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ y, signVal ((x + x') ⬝ᵥ y) * v y
    let Hu : BitString n → ℝ := fun y =>
      (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ x, signVal ((x + x') ⬝ᵥ y) * u x
    (((2 : ℝ) ^ n)⁻¹) ^ 2 *
        (∑ f : BitString n → Bool, (∏ x, bitProb (u x) (f x)) *
          (∑ x, Hv x * (signVal (f x) - u x)) ^ 2) ≤ 1 / (2 : ℝ) ^ n ∧
    (((2 : ℝ) ^ n)⁻¹) ^ 2 *
        (∑ g : BitString n → Bool, (∏ y, bitProb (v y) (g y)) *
          (∑ y, Hu y * (signVal (g y) - v y)) ^ 2) ≤ 1 / (2 : ℝ) ^ n := by
  intro Hv Hu
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcard : ∀ w : BitString n → ℝ, (∀ z, |w z| ≤ 1) → ∑ z, w z ^ 2 ≤ (2 : ℝ) ^ n :=
    fun w hw => (sum_le_sum fun z _ => (sq_le_one_iff_abs_le_one _).2 (hw z)).trans_eq (by
      rw [sum_const, card_univ, BitString.card, nsmul_eq_mul, mul_one, Nat.cast_pow,
        Nat.cast_ofNat])
  refine ⟨?_, ?_⟩
  · rw [sum_prod_bitProb_linear_sq]
    exact (mul_le_mul_of_nonneg_left
      ((sum_le_sum fun x _ => by nlinarith [sq_nonneg (Hv x), sq_nonneg (u x)]).trans
        ((sum_shiftedWalsh_sq v x').trans_le (hcard v hv))) (by positivity)).trans_eq
      (by field_simp)
  · rw [sum_prod_bitProb_linear_sq]
    have hHu : ∑ y, Hu y ^ 2 = ∑ x, u x ^ 2 := by
      simp_rw [show ∀ y, Hu y ^ 2 =
        ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ x, signVal ((y + 0) ⬝ᵥ x) * u x) ^ 2 from fun y => by
          have heq : Hu y = signVal (x' ⬝ᵥ y) *
              ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ x, signVal ((y + 0) ⬝ᵥ x) * u x) := by
            simp only [Hu, add_zero]
            rw [mul_left_comm]
            congr 1
            rw [mul_sum]
            exact sum_congr rfl fun x _ => by
              rw [add_dotProduct, Bool.add_eq_xor, signVal_xor, dotProduct_comm y x]
              ring
          rw [heq, mul_pow, sq (signVal _), signVal_mul_self, one_mul]]
      exact sum_shiftedWalsh_sq u 0
    exact (mul_le_mul_of_nonneg_left
      ((sum_le_sum fun y _ => by nlinarith [sq_nonneg (Hu y), sq_nonneg (v y)]).trans
        (hHu.trans_le (hcard u hu))) (by positivity)).trans_eq (by field_simp)

/-- Conditional Bernoulli rounding variance bound: for any `u, v : BitString n → ℝ` with
`|u x| ≤ 1` and `|v y| ≤ 1`,
`𝔼_{(f,g) ~ Bern(u,v)} [(Φ_{f,g}(x') - Φ_{u,v}(x')) ^ 2] ≤ 3 / 2 ^ n`, and the mean difference
is `0`. -/
theorem rounding_shiftedForrelation_moments {n : ℕ} {u v : BitString n → ℝ}
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ y, |v y| ≤ 1) (x' : BitString n) :
    (∑ f : BitString n → Bool, ∑ g : BitString n → Bool,
        (∏ x, bitProb (u x) (f x)) * (∏ y, bitProb (v y) (g y)) *
          (shiftedForrelation f g x' - shiftedForrReal u v x') = 0) ∧
    (∑ f : BitString n → Bool, ∑ g : BitString n → Bool,
        (∏ x, bitProb (u x) (f x)) * (∏ y, bitProb (v y) (g y)) *
          (shiftedForrelation f g x' - shiftedForrReal u v x') ^ 2 ≤ 3 / (2 : ℝ) ^ n) := by
  set Pf : (BitString n → Bool) → ℝ := fun f => ∏ x, bitProb (u x) (f x)
  set Pg : (BitString n → Bool) → ℝ := fun g => ∏ y, bitProb (v y) (g y)
  have hPf : ∑ f, Pf f = 1 := sum_prod_bitProb u
  have hPg : ∑ g, Pg g = 1 := sum_prod_bitProb v
  set Hv : BitString n → ℝ := fun x =>
    (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ y, signVal ((x + x') ⬝ᵥ y) * v y
  set Hu : BitString n → ℝ := fun y =>
    (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ x, signVal ((x + x') ⬝ᵥ y) * u x
  set R₁ : (BitString n → Bool) → ℝ := fun f => ((2 : ℝ) ^ n)⁻¹ * ∑ x, Hv x * (signVal (f x) - u x)
  set R₂ : (BitString n → Bool) → ℝ := fun g => ((2 : ℝ) ^ n)⁻¹ * ∑ y, Hu y * (signVal (g y) - v y)
  set R₃ : (BitString n → Bool) → (BitString n → Bool) → ℝ := fun f g =>
    ((2 : ℝ) ^ n)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
      ∑ x, ∑ y, signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x) * (signVal (g y) - v y)
  have hdecomp : ∀ f g, shiftedForrelation f g x' - shiftedForrReal u v x' =
      R₁ f + R₂ g + R₃ f g := fun f g => shiftedForrelation_sub_real_eq u v f g x'
  have hR₁0 : ∑ f, Pf f * R₁ f = 0 := by
    simp_rw [show ∀ f, Pf f * R₁ f = ((2 : ℝ) ^ n)⁻¹ * (Pf f * ∑ x, Hv x * (signVal (f x) - u x))
      from fun _ => by simp only [R₁]; ring]
    rw [← mul_sum, sum_prod_bitProb_linear, mul_zero]
  have hR₂0 : ∑ g, Pg g * R₂ g = 0 := by
    simp_rw [show ∀ g, Pg g * R₂ g = ((2 : ℝ) ^ n)⁻¹ * (Pg g * ∑ y, Hu y * (signVal (g y) - v y))
      from fun _ => by simp only [R₂]; ring]
    rw [← mul_sum, sum_prod_bitProb_linear, mul_zero]
  have hR₃f : ∀ g, ∑ f, Pf f * R₃ f g = 0 := fun g => by
    simp_rw [show ∀ f, Pf f * R₃ f g = ((2 : ℝ) ^ n)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
        (Pf f * ∑ x, (∑ y, signVal ((x + x') ⬝ᵥ y) * (signVal (g y) - v y)) *
          (signVal (f x) - u x)) from fun f => by
      simp only [R₃]
      rw [mul_left_comm (Pf f)]
      congr 2
      exact sum_congr rfl fun _ _ => by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring]
    rw [← mul_sum, sum_prod_bitProb_linear, mul_zero]
  have hR₃g : ∀ f, ∑ g, Pg g * R₃ f g = 0 := fun f => by
    simp_rw [show ∀ g, Pg g * R₃ f g = ((2 : ℝ) ^ n)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
        (Pg g * ∑ y, (∑ x, signVal ((x + x') ⬝ᵥ y) * (signVal (f x) - u x)) *
          (signVal (g y) - v y)) from fun g => by
      simp only [R₃]
      rw [mul_left_comm (Pg g)]
      congr 2
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => by rw [sum_mul]]
    rw [← mul_sum, sum_prod_bitProb_linear, mul_zero]
  constructor
  · change ∑ f, ∑ g, Pf f * Pg g * (shiftedForrelation f g x' - shiftedForrReal u v x') = 0
    simp_rw [hdecomp, show ∀ f g, Pf f * Pg g * (R₁ f + R₂ g + R₃ f g) =
      (Pf f * R₁ f) * Pg g + Pf f * (Pg g * R₂ g) + Pf f * (Pg g * R₃ f g) from fun _ _ => by ring,
      sum_add_distrib, ← mul_sum, ← sum_mul, hR₃g, hR₂0, hPg, hR₁0, mul_zero, sum_const_zero,
      add_zero, mul_one]
  · change ∑ f, ∑ g, Pf f * Pg g * (shiftedForrelation f g x' - shiftedForrReal u v x') ^ 2 ≤
      3 / (2 : ℝ) ^ n
    simp_rw [hdecomp, show ∀ f g, Pf f * Pg g * (R₁ f + R₂ g + R₃ f g) ^ 2 =
      (Pf f * R₁ f ^ 2) * Pg g + Pf f * (Pg g * R₂ g ^ 2) + Pf f * Pg g * R₃ f g ^ 2 +
        2 * (Pf f * R₁ f) * (Pg g * R₂ g) + 2 * (Pf f * R₁ f) * (Pg g * R₃ f g) +
        2 * (Pg g * R₂ g) * (Pf f * R₃ f g) from fun _ _ => by ring, sum_add_distrib]
    have hc1 : ∑ f, ∑ g, 2 * (Pf f * R₁ f) * (Pg g * R₂ g) = 0 := by
      simp_rw [← mul_sum, hR₂0, mul_zero, sum_const_zero]
    have hc2 : ∑ f, ∑ g, 2 * (Pf f * R₁ f) * (Pg g * R₃ f g) = 0 := by
      simp_rw [← mul_sum, hR₃g, mul_zero, sum_const_zero]
    have hc3 : ∑ f, ∑ g, 2 * (Pg g * R₂ g) * (Pf f * R₃ f g) = 0 := by
      rw [sum_comm]
      simp_rw [← mul_sum, hR₃f, mul_zero, sum_const_zero]
    rw [hc1, hc2, hc3, add_zero, add_zero, add_zero]
    obtain ⟨hlin1, hlin2⟩ := rounding_linear_sq_le hu hv x'
    have ht1 : ∑ f, ∑ g, (Pf f * R₁ f ^ 2) * Pg g ≤ 1 / (2 : ℝ) ^ n := by
      simp_rw [show ∀ f, ∑ g, (Pf f * R₁ f ^ 2) * Pg g =
        (((2 : ℝ) ^ n)⁻¹) ^ 2 * (Pf f * (∑ x, Hv x * (signVal (f x) - u x)) ^ 2) from fun f => by
          rw [← mul_sum, hPg, mul_one]
          simp only [R₁, mul_pow]
          ring]
      rw [← mul_sum]
      exact hlin1
    have ht2 : ∑ f, ∑ g, Pf f * (Pg g * R₂ g ^ 2) ≤ 1 / (2 : ℝ) ^ n := by
      rw [show ∑ f, ∑ g, Pf f * (Pg g * R₂ g ^ 2) =
        (((2 : ℝ) ^ n)⁻¹) ^ 2 * ∑ g, Pg g * (∑ y, Hu y * (signVal (g y) - v y)) ^ 2 by
          simp_rw [← mul_sum, ← sum_mul, hPf, one_mul]
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by
            simp only [R₂, mul_pow]
            ring]
      exact hlin2
    have ht3 : ∑ f, ∑ g, Pf f * Pg g * R₃ f g ^ 2 ≤ 1 / (2 : ℝ) ^ n :=
      rounding_bilinear_sq_le hu x'
    have hsum3 : 1 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n = 3 / (2 : ℝ) ^ n := by ring
    linarith

/-- The `X`-block of `finalPos n S`. -/
private noncomputable def walkX (n : ℕ) (S : Fin (rtSteps n) → (BitString n → Bool))
    (a : BitString n) : ℝ :=
  finalPos n S (idxEquiv n (.inl a))

/-- The `Y`-block of `finalPos n S`. -/
private noncomputable def walkY (n : ℕ) (S : Fin (rtSteps n) → (BitString n → Bool))
    (b : BitString n) : ℝ :=
  finalPos n S (idxEquiv n (.inr b))

/-- Exact Walsh–Hadamard relation `walkY n S = H_N (walkX n S)`. -/
private theorem walkY_eq_walsh_walkX {n : ℕ} (hn : 1 ≤ n)
    (S : Fin (rtSteps n) → (BitString n → Bool)) (b : BitString n) :
    walkY n S b = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
      ∑ a : BitString n, signVal (a ⬝ᵥ b) * walkX n S a := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have ht : (0 : ℝ) < (rtSteps n : ℝ) := by rw [rtSteps]; positivity
  simp only [walkY, walkX, finalPos, walkPos, stepW, Equiv.symm_apply_apply, Sum.elim_inr,
    Sum.elim_inl, stepU, stepV]
  rw [filter_true_of_mem fun r _ => r.isLt, mul_sum]; simp_rw [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [show Real.sqrt (rtEps n / ((rtSteps n : ℝ) * (2 : ℝ) ^ n)) =
    (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * Real.sqrt (rtEps n / (rtSteps n : ℝ)) by
    rw [div_mul_eq_div_div, Real.sqrt_div (by positivity), div_eq_inv_mul]]
  ring

/-- Exact quadratic representation of the un-truncated walk Forrelation:
`shiftedForrReal (walkX n S) (walkY n S) x' = N⁻¹ * ∑ x, X_x * X_{x+x'}`. -/
private theorem shiftedForrReal_walkX_walkY {n : ℕ} (hn : 1 ≤ n)
    (S : Fin (rtSteps n) → (BitString n → Bool)) (x' : BitString n) :
    shiftedForrReal (walkX n S) (walkY n S) x' =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, walkX n S x * walkX n S (x + x') := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [shiftedForrReal]
  simp_rw [walkY_eq_walsh_walkX hn]
  have hinner : ∀ x : BitString n,
      (∑ y, signVal ((x + x') ⬝ᵥ y) * walkX n S x *
        ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ a, signVal (a ⬝ᵥ y) * walkX n S a)) =
      (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
        ((2 : ℝ) ^ n * (walkX n S x * walkX n S (x + x'))) := fun x => by
    have hrew : ∀ y, signVal ((x + x') ⬝ᵥ y) * walkX n S x *
        ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ a, signVal (a ⬝ᵥ y) * walkX n S a) =
        (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ a, (walkX n S x * walkX n S a) *
          signVal ((x + x' + a) ⬝ᵥ y) := fun y => by
      rw [mul_left_comm (signVal ((x + x') ⬝ᵥ y) * walkX n S x), mul_sum]
      congr 1
      refine sum_congr rfl fun a _ => by
        rw [add_dotProduct (x + x') a y, Bool.add_eq_xor, signVal_xor]
        ring
    simp_rw [hrew, ← mul_sum]
    congr 1
    rw [sum_comm]
    have ht : ∀ a, (∑ y, (walkX n S x * walkX n S a) * signVal ((x + x' + a) ⬝ᵥ y)) =
        if a = x + x' then (2 : ℝ) ^ n * (walkX n S x * walkX n S (x + x')) else 0 := fun a => by
      rw [← mul_sum, sum_signVal_dotProduct]
      by_cases ha : a = x + x'
      · subst ha
        simp only [bitString_add_self, ↓reduceIte]
        ring
      · simp only [ha, show x + x' + a ≠ 0 from fun h => ha (bitString_add_eq_zero_iff.1 h).symm,
          ↓reduceIte, mul_zero]
    simp_rw [ht]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  simp_rw [hinner, ← mul_sum]
  have hsq : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt hN.le]
  calc _ = ((2 : ℝ) ^ n)⁻¹ * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹) *
        (2 : ℝ) ^ n * ∑ x, walkX n S x * walkX n S (x + x') := by ring
    _ = ((2 : ℝ) ^ n)⁻¹ * ∑ x, walkX n S x * walkX n S (x + x') := by
        rw [hsq]
        field_simp

/-- Inductive moments of an unweighted Rademacher sum `∑ r : Fin t, signVal (b r)`. -/
private theorem rademacher_sum_moments (t : ℕ) :
    (𝔼 b : Fin t → Bool, (∑ r : Fin t, signVal (b r)) = 0) ∧
    (𝔼 b : Fin t → Bool, (∑ r : Fin t, signVal (b r)) ^ 2 = (t : ℝ)) ∧
    (𝔼 b : Fin t → Bool, (∑ r : Fin t, signVal (b r)) ^ 4 ≤ 3 * (t : ℝ) ^ 2) := by
  induction t with
  | zero =>
    simp only [Finset.univ_eq_empty, sum_empty, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), Nat.cast_zero, mul_zero, expect_const univ_nonempty,
      le_rfl, and_self]
  | succ t ih =>
    obtain ⟨ih1, ih2, ih4⟩ := ih
    have hsc : ∀ (a : Bool) (rest : Fin t → Bool),
        ∑ r : Fin (t + 1), signVal (Fin.cons (α := fun _ => Bool) a rest r) =
          signVal a + ∑ r : Fin t, signVal (rest r) := fun _ _ => by
      rw [Fin.sum_univ_succ]
      rfl
    have hs0 : 𝔼 a : Bool, signVal a = 0 := by
      rw [Fintype.expect_bool, signVal_false, signVal_true]
      norm_num
    have hs2 : ∀ a : Bool, signVal a ^ 2 = 1 := fun a => by rw [sq, signVal_mul_self]
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.expect_univ_cons]
      simp_rw [hsc, expect_add_distrib, expect_const univ_nonempty, ih1, add_zero, hs0]
    · rw [Fin.expect_univ_cons]
      simp_rw [hsc]
      have h2 : ∀ (a : Bool) (rest : Fin t → Bool),
          (signVal a + ∑ r : Fin t, signVal (rest r)) ^ 2 =
            1 + 2 * signVal a * (∑ r : Fin t, signVal (rest r)) +
              (∑ r : Fin t, signVal (rest r)) ^ 2 := fun a _ => by linear_combination hs2 a
      simp only [h2, expect_add_distrib, expect_const univ_nonempty, ← mul_expect, ih1, ih2,
        mul_zero, add_zero]
      push_cast
      ring
    · rw [Fin.expect_univ_cons]
      simp_rw [hsc]
      have h4 : ∀ (a : Bool) (rest : Fin t → Bool),
          (signVal a + ∑ r : Fin t, signVal (rest r)) ^ 4 =
            1 + 4 * signVal a * (∑ r : Fin t, signVal (rest r)) +
              6 * (∑ r : Fin t, signVal (rest r)) ^ 2 +
              4 * signVal a * (∑ r : Fin t, signVal (rest r)) ^ 3 +
              (∑ r : Fin t, signVal (rest r)) ^ 4 := fun a rest => by
        have h3 : signVal a ^ 3 = signVal a := by rw [pow_succ, hs2 a, one_mul]
        have h4a : signVal a ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2 a, one_pow]
        linear_combination h4a + 4 * (∑ r, signVal (rest r)) * h3 +
          6 * (∑ r, signVal (rest r)) ^ 2 * hs2 a
      simp only [h4, expect_add_distrib, expect_const univ_nonempty, ← mul_expect, ih1, ih2,
        mul_zero, add_zero]
      rw [← expect_mul, ← mul_expect, hs0, mul_zero, zero_mul, add_zero]
      cast_nlinarith

/-- Single-column Rademacher moments: `𝔼[Y] = 0`, `𝔼[Y^2] = ε`, and `𝔼[Y^4] ≤ 3 * ε^2`. -/
private theorem rademacher_col_moments {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 ≤ ε) :
    let Y : (Fin t → Bool) → ℝ := fun b => Real.sqrt (ε / (t : ℝ)) * ∑ r : Fin t, signVal (b r)
    (𝔼 b : Fin t → Bool, Y b = 0) ∧ (𝔼 b : Fin t → Bool, Y b ^ 2 = ε) ∧
    (𝔼 b : Fin t → Bool, Y b ^ 4 ≤ 3 * ε ^ 2) := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  obtain ⟨h1, h2, h4⟩ := rademacher_sum_moments t
  have hc2 : Real.sqrt (ε / (t : ℝ)) ^ 2 = ε / (t : ℝ) := Real.sq_sqrt (by positivity)
  have hc4 : Real.sqrt (ε / (t : ℝ)) ^ 4 = ε ^ 2 / (t : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2, div_pow]
  refine ⟨by dsimp only; rw [← mul_expect, h1, mul_zero],
    by dsimp only; simp_rw [mul_pow, ← mul_expect, h2, hc2]; field_simp,
    by dsimp only; simp_rw [mul_pow, ← mul_expect, hc4]
       exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by field_simp)⟩

/-- Abstract independent-column variance bound at `x' = 0`. -/
private theorem independent_quad_moment_zero {n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (Y : α → ℝ) (ε : ℝ) (hY2 : 𝔼 b : α, Y b ^ 2 = ε) (hY4 : 𝔼 b : α, Y b ^ 4 ≤ 3 * ε ^ 2) :
    𝔼 M : BitString n → α, (((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, Y (M x) ^ 2 - ε) ^ 2 ≤
      2 * ε ^ 2 / (2 : ℝ) ^ n := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrew : ∀ M : BitString n → α,
      (((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, Y (M x) ^ 2 - ε) ^ 2 =
      (((2 : ℝ) ^ n)⁻¹) ^ 2 * ∑ x₁, ∑ x₂, (Y (M x₁) ^ 2 - ε) * (Y (M x₂) ^ 2 - ε) := fun M => by
    have hsub : ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, Y (M x) ^ 2 - ε =
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, (Y (M x) ^ 2 - ε) := by
      rw [sum_sub_distrib, sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_sub]; field_simp
    rw [hsub, mul_pow, sq (∑ x, (Y (M x) ^ 2 - ε)), sum_mul_sum]
  simp_rw [hrew]; rw [← mul_expect, expect_sum_comm]
  have hinner : ∀ x₁ : BitString n,
      (𝔼 M : BitString n → α, ∑ x₂, (Y (M x₁) ^ 2 - ε) * (Y (M x₂) ^ 2 - ε)) ≤ 2 * ε ^ 2 :=
    fun x₁ => by
      rw [expect_sum_comm]
      calc ∑ x₂, 𝔼 M : BitString n → α, (Y (M x₁) ^ 2 - ε) * (Y (M x₂) ^ 2 - ε)
          ≤ ∑ x₂, if x₂ = x₁ then 2 * ε ^ 2 else 0 := sum_le_sum fun x₂ _ => by
            by_cases hx : x₂ = x₁
            · subst hx; simp only [↓reduceIte]
              rw [expect_coord (fun b => (Y b ^ 2 - ε) * (Y b ^ 2 - ε)) x₂]
              have he : ∀ b : α, (Y b ^ 2 - ε) * (Y b ^ 2 - ε) =
                  Y b ^ 4 - 2 * ε * Y b ^ 2 + ε ^ 2 := fun _ => by ring
              simp_rw [he]
              rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_const univ_nonempty,
                hY2]
              linarith [hY4]
            · simp only [hx, ↓reduceIte]
              rw [expect_coord_pair (fun b => Y b ^ 2 - ε) (fun b => Y b ^ 2 - ε) (Ne.symm hx),
                expect_sub_distrib, expect_const univ_nonempty, hY2, sub_self, mul_zero]
        _ = 2 * ε ^ 2 := by simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  calc (((2 : ℝ) ^ n)⁻¹) ^ 2 *
          ∑ x₁, 𝔼 M : BitString n → α, ∑ x₂, (Y (M x₁) ^ 2 - ε) * (Y (M x₂) ^ 2 - ε)
      ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 * ∑ _x₁ : BitString n, (2 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x₁ _ => hinner x₁) (by positivity)
    _ = 2 * ε ^ 2 / (2 : ℝ) ^ n := by
        rw [sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp

/-- If a coordinate `x₁` differs from `y₁, y₂, y₃` and `𝔼[Y] = 0`, then the four-fold product
expectation vanishes. -/
private theorem expect_quad_zero_of_ne {n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (Y : α → ℝ) (hY1 : 𝔼 b : α, Y b = 0) {x₁ y₁ y₂ y₃ : BitString n}
    (hne1 : x₁ ≠ y₁) (hne2 : x₁ ≠ y₂) (hne3 : x₁ ≠ y₃) :
    𝔼 M : BitString n → α, Y (M x₁) * Y (M y₁) * (Y (M y₂) * Y (M y₃)) = 0 := by
  rw [← Fintype.expect_expect_update _ x₁]
  refine expect_eq_zero fun M _ => ?_
  simp only [Function.update_self, Function.update_of_ne hne1.symm, Function.update_of_ne hne2.symm,
    Function.update_of_ne hne3.symm, mul_assoc, ← expect_mul, hY1, zero_mul]

/-- Abstract independent-column second moment at `x' ≠ 0`. -/
private theorem independent_quad_moment_ne_zero {n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (Y : α → ℝ) (ε : ℝ) (hY1 : 𝔼 b : α, Y b = 0) (hY2 : 𝔼 b : α, Y b ^ 2 = ε)
    {x' : BitString n} (hx' : x' ≠ 0) :
    𝔼 M : BitString n → α, (((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, Y (M x) * Y (M (x + x'))) ^ 2 =
      2 * ε ^ 2 / (2 : ℝ) ^ n := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrew : ∀ M : BitString n → α,
      (((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, Y (M x) * Y (M (x + x'))) ^ 2 =
      (((2 : ℝ) ^ n)⁻¹) ^ 2 *
        ∑ x₁, ∑ x₂, Y (M x₁) * Y (M (x₁ + x')) * (Y (M x₂) * Y (M (x₂ + x'))) := fun M => by
    rw [mul_pow, sq (∑ x, Y (M x) * Y (M (x + x'))), sum_mul_sum]
  simp_rw [hrew]
  rw [← mul_expect, expect_sum_comm]
  have hne_shift : ∀ x : BitString n, x ≠ x + x' := fun x h => hx' (by
    have := congrArg (x + ·) h
    simpa only [bitString_add_self, ← add_assoc, zero_add] using this.symm)
  have hinner : ∀ x₁ : BitString n,
      (𝔼 M : BitString n → α, ∑ x₂,
        Y (M x₁) * Y (M (x₁ + x')) * (Y (M x₂) * Y (M (x₂ + x')))) = 2 * ε ^ 2 := fun x₁ => by
    rw [expect_sum_comm]
    have hterm : ∀ x₂ : BitString n,
        (𝔼 M : BitString n → α, Y (M x₁) * Y (M (x₁ + x')) * (Y (M x₂) * Y (M (x₂ + x')))) =
        (if x₂ = x₁ then ε ^ 2 else 0) + (if x₂ = x₁ + x' then ε ^ 2 else 0) := fun x₂ => by
      by_cases h1 : x₂ = x₁
      · subst h1
        simp only [↓reduceIte, hne_shift x₂, add_zero]
        have hsq : ∀ M : BitString n → α,
            Y (M x₂) * Y (M (x₂ + x')) * (Y (M x₂) * Y (M (x₂ + x'))) =
            Y (M x₂) ^ 2 * Y (M (x₂ + x')) ^ 2 := fun _ => by ring
        simp_rw [hsq]
        rw [expect_coord_pair (fun b => Y b ^ 2) (fun b => Y b ^ 2) (hne_shift x₂), hY2, sq]
      · by_cases h2 : x₂ = x₁ + x'
        · subst h2
          simp only [h1, ↓reduceIte, zero_add, add_assoc, bitString_add_self, add_zero]
          have hsq : ∀ M : BitString n → α,
              Y (M x₁) * Y (M (x₁ + x')) * (Y (M (x₁ + x')) * Y (M x₁)) =
              Y (M x₁) ^ 2 * Y (M (x₁ + x')) ^ 2 := fun _ => by ring
          simp_rw [hsq]
          rw [expect_coord_pair (fun b => Y b ^ 2) (fun b => Y b ^ 2) (hne_shift x₁), hY2, sq]
        · simp only [h1, h2, ↓reduceIte, add_zero]
          have hne3 : x₁ ≠ x₂ + x' := fun h => h2 (by
            have := congrArg (· + x') h
            simpa only [add_assoc, bitString_add_self, add_zero] using this.symm)
          exact expect_quad_zero_of_ne Y hY1 (hne_shift x₁) (Ne.symm h1) hne3
    simp_rw [hterm]
    rw [sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  simp_rw [hinner]
  rw [sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- Single column of the walk `X`-block, as a function of the `t` Rademacher bits at one index. -/
private noncomputable def walkCol (n : ℕ) (b : Fin (rtSteps n) → Bool) : ℝ :=
  Real.sqrt (rtEps n / (rtSteps n : ℝ)) * ∑ r : Fin (rtSteps n), signVal (b r)

private theorem walkX_eq_walkCol (n : ℕ) (S : Fin (rtSteps n) → (BitString n → Bool))
    (a : BitString n) :
    walkX n S a = walkCol n (Equiv.piComm (fun _ _ => Bool) S a) := by
  simp only [walkX, finalPos, walkPos, stepW, Equiv.symm_apply_apply, Sum.elim_inl, stepU,
    walkCol, Equiv.piComm_apply]
  rw [filter_true_of_mem fun r _ => r.isLt, mul_sum]

/-- Variance bound at `x' = 0` and second moment at `x' ≠ 0` for the un-truncated walk. -/
private theorem walk_quad_moment_zero {n : ℕ} (hn : 1 ≤ n) :
    𝔼 S : Fin (rtSteps n) → (BitString n → Bool),
      (shiftedForrReal (walkX n S) (walkY n S) 0 - rtEps n) ^ 2 ≤
        2 * rtEps n ^ 2 / (2 : ℝ) ^ n := by
  have ht1 : 1 ≤ rtSteps n := by
    rw [rtSteps]; exact Nat.one_le_pow 11 (2 ^ n) (Nat.one_le_pow n 2 (by norm_num))
  obtain ⟨_, hY2, hY4⟩ := rademacher_col_moments ht1 (rtEps_pos hn).le
  rw [Fintype.expect_equiv (Equiv.piComm fun _ _ => Bool) _
    (fun M => (((2 : ℝ) ^ n)⁻¹ * ∑ x, walkCol n (M x) ^ 2 - rtEps n) ^ 2)
    (fun S => by rw [shiftedForrReal_walkX_walkY hn]; simp_rw [add_zero, walkX_eq_walkCol, ← sq])]
  exact independent_quad_moment_zero (walkCol n) (rtEps n) hY2 hY4

private theorem walk_quad_moment_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {x' : BitString n} (hx' : x' ≠ 0) :
    𝔼 S : Fin (rtSteps n) → (BitString n → Bool),
      shiftedForrReal (walkX n S) (walkY n S) x' ^ 2 = 2 * rtEps n ^ 2 / (2 : ℝ) ^ n := by
  have ht1 : 1 ≤ rtSteps n := by
    rw [rtSteps]; exact Nat.one_le_pow 11 (2 ^ n) (Nat.one_le_pow n 2 (by norm_num))
  obtain ⟨hY1, hY2, _⟩ := rademacher_col_moments ht1 (rtEps_pos hn).le
  rw [Fintype.expect_equiv (Equiv.piComm fun _ _ => Bool) _
    (fun M => (((2 : ℝ) ^ n)⁻¹ * ∑ x, walkCol n (M x) * walkCol n (M (x + x'))) ^ 2)
    (fun S => by rw [shiftedForrReal_walkX_walkY hn]; simp_rw [walkX_eq_walkCol])]
  exact independent_quad_moment_ne_zero (walkCol n) (rtEps n) hY1 hY2 hx'

/-- Product-Bernoulli disintegration of any `discreteRTProb n` expectation on pairs `(f, g)`. -/
private theorem sum_discreteRTProb_eq_expect_prod (n : ℕ)
    (Φ : (BitString n → Bool) → (BitString n → Bool) → ℝ) :
    (∑ x : BitString (2 * 2 ^ n),
        discreteRTProb n x * Φ (decodePair x).1 (decodePair x).2) =
      𝔼 S : Fin (rtSteps n) → (BitString n → Bool),
        ∑ f : BitString n → Bool, ∑ g : BitString n → Bool,
          (∏ a, bitProb (trunc1 (walkX n S a)) (f a)) *
          (∏ b, bitProb (trunc1 (walkY n S b)) (g b)) * Φ f g := by
  simp_rw [discreteRTProb, expect_mul]; rw [← expect_sum_comm]
  refine expect_congr rfl fun S _ => ?_
  rw [← Fintype.sum_equiv (pairEquivBitString n)
    (fun fg => (∏ i, bitProb (trunc1 (finalPos n S i)) (encodePair fg.1 fg.2 i)) * Φ fg.1 fg.2) _
    (fun fg => by
      have hdec : decodePair (encodePair fg.1 fg.2) = fg := (pairEquivBitString n).left_inv fg
      simp only [pairEquivBitString, Equiv.coe_fn_mk, hdec]), Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_; congr 1
  rw [← Fintype.prod_equiv (idxEquiv n) _ _ (fun _ => rfl), Fintype.prod_sum_type]
  simp only [encodePair, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, walkX, walkY]

/-- Shared Hoeffding union-bound tail at `j = rtSteps n`:
`∑ i : Fin (2 * 2 ^ n), 𝔼 S, 1[|finalPos n S i| > 1/2] ≤ 1 / 2 ^ n`. -/
private theorem finalPos_tail_sum_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ i : Fin (2 * 2 ^ n),
        𝔼 S : Fin (rtSteps n) → (BitString n → Bool),
          if (1 / 2 : ℝ) < |finalPos n S i| then (1 : ℝ) else 0) ≤
      1 / (2 : ℝ) ^ n := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hN2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  calc (∑ i : Fin (2 * 2 ^ n),
          𝔼 S : Fin (rtSteps n) → (BitString n → Bool),
            if (1 / 2 : ℝ) < |finalPos n S i| then (1 : ℝ) else 0)
      ≤ ∑ _i : Fin (2 * 2 ^ n), 2 * Real.exp (-(1 / (8 * rtEps n))) :=
        sum_le_sum fun i _ => hoeffding_walk_tail hn le_rfl i
    _ = 4 * (2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ 14 := by
        rw [exp_neg_inv_eight_rtEps hn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
    _ ≤ 1 / (2 : ℝ) ^ n := by
        rw [div_le_div_iff₀ (by positivity) hN]
        have h12 : (4 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 12 :=
          (by norm_num : (4 : ℝ) ≤ 2 ^ 12).trans (pow_le_pow_left₀ (by norm_num) hN2 12)
        nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 by positivity]

/-- Whenever some coordinate of `finalPos n S` exceeds `1/2`, the exceedance indicator sum is
at least `1`. -/
private theorem one_le_sum_finalPos_exceed {n : ℕ}
    (S : Fin (rtSteps n) → (BitString n → Bool)) {i₀ : Fin (2 * 2 ^ n)}
    (hi₀ : (1 / 2 : ℝ) < |finalPos n S i₀|) :
    (1 : ℝ) ≤ ∑ i : Fin (2 * 2 ^ n), if (1 / 2 : ℝ) < |finalPos n S i| then (1 : ℝ) else 0 := by
  simpa only [hi₀, ↓reduceIte] using single_le_sum
    (f := fun i : Fin (2 * 2 ^ n) => if (1 / 2 : ℝ) < |finalPos n S i| then (1 : ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) (mem_univ i₀)

/-- Product-Bernoulli weights over `(f, g)` sum to `1`. -/
private theorem sum_bitProb_prod_eq_one {n : ℕ} (u v : BitString n → ℝ) :
    ∑ f : BitString n → Bool, ∑ g : BitString n → Bool,
      (∏ a, bitProb (u a) (f a)) * (∏ b, bitProb (v b) (g b)) = 1 := by
  simp_rw [← mul_sum, sum_prod_bitProb v, mul_one, sum_prod_bitProb u]

/-- Per-trajectory upper bound on the probability that `forrelation f g < rtEps n / 2`. -/
private theorem perS_forrelation_lt_half_le {n : ℕ} (hn : 1 ≤ n)
    (S : Fin (rtSteps n) → (BitString n → Bool)) :
    (∑ f : BitString n → Bool, ∑ g : BitString n → Bool,
        (∏ a, bitProb (trunc1 (walkX n S a)) (f a)) *
        (∏ b, bitProb (trunc1 (walkY n S b)) (g b)) *
        (if forrelation f g < rtEps n / 2 then (1 : ℝ) else 0)) ≤
      (∑ i : Fin (2 * 2 ^ n), if (1 / 2 : ℝ) < |finalPos n S i| then (1 : ℝ) else 0) +
        (shiftedForrReal (walkX n S) (walkY n S) 0 - rtEps n) ^ 2 / (rtEps n / 4) ^ 2 +
        48 / (rtEps n ^ 2 * (2 : ℝ) ^ n) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let u := fun a => trunc1 (walkX n S a)
  let v := fun b => trunc1 (walkY n S b)
  have hPnn : ∀ f g : BitString n → Bool,
      0 ≤ (∏ a, bitProb (u a) (f a)) * (∏ b, bitProb (v b) (g b)) := fun f g =>
    mul_nonneg (prod_nonneg fun a _ => bitProb_nonneg (abs_trunc1_le_one _) (f a))
      (prod_nonneg fun b _ => bitProb_nonneg (abs_trunc1_le_one _) (g b))
  have hsum1 := sum_bitProb_prod_eq_one u v
  by_cases hbox : ∀ i : Fin (2 * 2 ^ n), |finalPos n S i| ≤ 1 / 2
  · have hu_eq : u = walkX n S := funext fun a =>
      trunc1_eq_of_abs_le_one ((hbox (idxEquiv n (.inl a))).trans (by norm_num))
    have hv_eq : v = walkY n S := funext fun b =>
      trunc1_eq_of_abs_le_one ((hbox (idxEquiv n (.inr b))).trans (by norm_num))
    have hround := (rounding_shiftedForrelation_moments (u := u) (v := v)
      (fun _ => abs_trunc1_le_one _) (fun _ => abs_trunc1_le_one _) 0).2
    have hpt : ∀ f g : BitString n → Bool,
        (if forrelation f g < rtEps n / 2 then (1 : ℝ) else 0) ≤
          (shiftedForrReal u v 0 - rtEps n) ^ 2 / (rtEps n / 4) ^ 2 +
            (forrelation f g - shiftedForrReal u v 0) ^ 2 / (rtEps n / 4) ^ 2 := fun f g => by
      by_cases hlt : forrelation f g < rtEps n / 2
      · simp only [hlt, ↓reduceIte]
        rw [← add_div, one_le_div (by positivity)]
        nlinarith [sq_nonneg ((shiftedForrReal u v 0 - rtEps n) -
          (forrelation f g - shiftedForrReal u v 0))]
      · simp only [hlt, ↓reduceIte]
        positivity
    have hsum_le : (∑ f, ∑ g, (∏ a, bitProb (u a) (f a)) * (∏ b, bitProb (v b) (g b)) *
          (if forrelation f g < rtEps n / 2 then (1 : ℝ) else 0)) ≤
        (shiftedForrReal (walkX n S) (walkY n S) 0 - rtEps n) ^ 2 / (rtEps n / 4) ^ 2 +
          48 / (rtEps n ^ 2 * (2 : ℝ) ^ n) := by
      rw [← hu_eq, ← hv_eq]
      calc _ ≤ ∑ f, ∑ g, (∏ a, bitProb (u a) (f a)) * (∏ b, bitProb (v b) (g b)) *
              ((shiftedForrReal u v 0 - rtEps n) ^ 2 / (rtEps n / 4) ^ 2 +
                (forrelation f g - shiftedForrReal u v 0) ^ 2 / (rtEps n / 4) ^ 2) :=
            sum_le_sum fun f _ => sum_le_sum fun g _ =>
              mul_le_mul_of_nonneg_left (hpt f g) (hPnn f g)
        _ = (shiftedForrReal u v 0 - rtEps n) ^ 2 / (rtEps n / 4) ^ 2 +
              (∑ f, ∑ g, (∏ a, bitProb (u a) (f a)) * (∏ b, bitProb (v b) (g b)) *
                (shiftedForrelation f g 0 - shiftedForrReal u v 0) ^ 2) / (rtEps n / 4) ^ 2 := by
            simp_rw [mul_add, sum_add_distrib]
            congr 1
            · simp_rw [← sum_mul]
              rw [hsum1, one_mul]
            · simp_rw [mul_div_assoc', ← sum_div]
              rfl
        _ ≤ (shiftedForrReal u v 0 - rtEps n) ^ 2 / (rtEps n / 4) ^ 2 +
              (3 / (2 : ℝ) ^ n) / (rtEps n / 4) ^ 2 := by gcongr
        _ = (shiftedForrReal u v 0 - rtEps n) ^ 2 / (rtEps n / 4) ^ 2 +
              48 / (rtEps n ^ 2 * (2 : ℝ) ^ n) := by
            field_simp
            ring
    linarith [sum_nonneg (s := (univ : Finset (Fin (2 * 2 ^ n)))) fun i _ =>
      show (0 : ℝ) ≤ if (1 / 2 : ℝ) < |finalPos n S i| then 1 else 0 by split_ifs <;> norm_num]
  · push Not at hbox
    obtain ⟨i₀, hi₀⟩ := hbox
    have hsum_le1 : (∑ f, ∑ g, (∏ a, bitProb (u a) (f a)) * (∏ b, bitProb (v b) (g b)) *
          (if forrelation f g < rtEps n / 2 then (1 : ℝ) else 0)) ≤ 1 :=
      (sum_le_sum fun f _ => sum_le_sum fun g _ =>
        mul_le_of_le_one_right (hPnn f g) (by split_ifs <;> norm_num)).trans_eq hsum1
    have hind_ge1 := one_le_sum_finalPos_exceed S hi₀
    linarith [show (0 : ℝ) ≤ (shiftedForrReal (walkX n S) (walkY n S) 0 - rtEps n) ^ 2 /
        (rtEps n / 4) ^ 2 + 48 / (rtEps n ^ 2 * (2 : ℝ) ^ n) by positivity]

/-- Tail bound for the standard Forrelation under `discreteRT n`:
`Pr_{discreteRT n}[forrelation f g < rtEps n / 2] ≤ 84 / (rtEps n ^ 2 * 2 ^ n)`. -/
theorem prob_forrelation_lt_half_rtEps_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ x : BitString (2 * 2 ^ n),
        if forrelation (decodePair x).1 (decodePair x).2 < rtEps n / 2 then
          discreteRTProb n x
        else 0) ≤
      84 / (rtEps n ^ 2 * (2 : ℝ) ^ n) := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have heps_sq : rtEps n ^ 2 ≤ 1 := by nlinarith [rtEps_lt_one_div_56 hn]
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp_rw [show ∀ x : BitString (2 * 2 ^ n),
    (if forrelation (decodePair x).1 (decodePair x).2 < rtEps n / 2 then
      discreteRTProb n x else 0) = discreteRTProb n x *
        (if forrelation (decodePair x).1 (decodePair x).2 < rtEps n / 2 then (1 : ℝ) else 0) from
    fun _ => by split_ifs <;> ring]
  rw [sum_discreteRTProb_eq_expect_prod n
    (fun f g => if forrelation f g < rtEps n / 2 then (1 : ℝ) else 0)]
  calc _ ≤ 𝔼 S, ((∑ i : Fin (2 * 2 ^ n), if (1 / 2 : ℝ) < |finalPos n S i| then (1 : ℝ) else 0) +
          (shiftedForrReal (walkX n S) (walkY n S) 0 - rtEps n) ^ 2 / (rtEps n / 4) ^ 2 +
          48 / (rtEps n ^ 2 * (2 : ℝ) ^ n)) :=
        expect_le_expect fun S _ => perS_forrelation_lt_half_le hn S
    _ = (∑ i : Fin (2 * 2 ^ n), 𝔼 S, (if (1 / 2 : ℝ) < |finalPos n S i| then (1 : ℝ) else 0)) +
        (𝔼 S, (shiftedForrReal (walkX n S) (walkY n S) 0 - rtEps n) ^ 2) / (rtEps n / 4) ^ 2 +
        48 / (rtEps n ^ 2 * (2 : ℝ) ^ n) := by
        rw [expect_add_distrib, expect_add_distrib, expect_sum_comm, ← expect_div,
          expect_const univ_nonempty]
    _ ≤ 1 / (2 : ℝ) ^ n + (2 * rtEps n ^ 2 / (2 : ℝ) ^ n) / (rtEps n / 4) ^ 2 +
        48 / (rtEps n ^ 2 * (2 : ℝ) ^ n) := by
        gcongr
        · exact finalPos_tail_sum_le hn
        · exact walk_quad_moment_zero hn
    _ ≤ 84 / (rtEps n ^ 2 * (2 : ℝ) ^ n) := by
        rw [show (2 * rtEps n ^ 2 / (2 : ℝ) ^ n) / (rtEps n / 4) ^ 2 = 32 / (2 : ℝ) ^ n by
          field_simp
          ring]
        have h33 : 1 / (2 : ℝ) ^ n + 32 / (2 : ℝ) ^ n ≤ 36 / (rtEps n ^ 2 * (2 : ℝ) ^ n) := by
          rw [← add_div, div_le_div_iff₀ hN (by positivity)]
          nlinarith
        have h84 : 36 / (rtEps n ^ 2 * (2 : ℝ) ^ n) + 48 / (rtEps n ^ 2 * (2 : ℝ) ^ n) =
            84 / (rtEps n ^ 2 * (2 : ℝ) ^ n) := by ring
        linarith

/-- Second-moment bound for nonzero shifted Forrelation under `discreteRT n`:
for every `x' ≠ 0`, `𝔼_{discreteRT n}[shiftedForrelation f g x' ^ 2] ≤ 6 / 2 ^ n`. -/
theorem expect_discreteRT_shiftedForrelation_sq_le {n : ℕ} (hn : 1 ≤ n)
    {x' : BitString n} (hx' : x' ≠ 0) :
    (∑ x : BitString (2 * 2 ^ n),
        discreteRTProb n x * shiftedForrelation (decodePair x).1 (decodePair x).2 x' ^ 2) ≤
      6 / (2 : ℝ) ^ n := by
  have heps : 0 < rtEps n := rtEps_pos hn
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [sum_discreteRTProb_eq_expect_prod n (fun f g => shiftedForrelation f g x' ^ 2)]
  have hperS : ∀ S : Fin (rtSteps n) → (BitString n → Bool),
      (∑ f : BitString n → Bool, ∑ g : BitString n → Bool,
          (∏ a, bitProb (trunc1 (walkX n S a)) (f a)) *
          (∏ b, bitProb (trunc1 (walkY n S b)) (g b)) * shiftedForrelation f g x' ^ 2) ≤
        shiftedForrReal (walkX n S) (walkY n S) x' ^ 2 +
          (∑ i : Fin (2 * 2 ^ n), if (1 / 2 : ℝ) < |finalPos n S i| then (1 : ℝ) else 0) +
          3 / (2 : ℝ) ^ n := fun S => by
    let u : BitString n → ℝ := fun a => trunc1 (walkX n S a)
    let v : BitString n → ℝ := fun b => trunc1 (walkY n S b)
    obtain ⟨hmean0, hvar⟩ := rounding_shiftedForrelation_moments (u := u) (v := v)
      (fun _ => abs_trunc1_le_one _) (fun _ => abs_trunc1_le_one _) x'
    have hsum1 := sum_bitProb_prod_eq_one u v
    have hpyth : (∑ f, ∑ g, (∏ a, bitProb (u a) (f a)) * (∏ b, bitProb (v b) (g b)) *
          shiftedForrelation f g x' ^ 2) = shiftedForrReal u v x' ^ 2 +
        ∑ f, ∑ g, (∏ a, bitProb (u a) (f a)) * (∏ b, bitProb (v b) (g b)) *
          (shiftedForrelation f g x' - shiftedForrReal u v x') ^ 2 := by
      simp_rw [show ∀ f g : BitString n → Bool,
        (∏ a, bitProb (u a) (f a)) * (∏ b, bitProb (v b) (g b)) * shiftedForrelation f g x' ^ 2 =
        (∏ a, bitProb (u a) (f a)) * (∏ b, bitProb (v b) (g b)) * shiftedForrReal u v x' ^ 2 +
          2 * shiftedForrReal u v x' * ((∏ a, bitProb (u a) (f a)) * (∏ b, bitProb (v b) (g b)) *
            (shiftedForrelation f g x' - shiftedForrReal u v x')) +
          (∏ a, bitProb (u a) (f a)) * (∏ b, bitProb (v b) (g b)) *
            (shiftedForrelation f g x' - shiftedForrReal u v x') ^ 2 from fun _ _ => by ring,
        sum_add_distrib, ← mul_sum, hmean0, mul_zero, add_zero]
      congr 1
      simp_rw [← sum_mul]
      rw [hsum1, one_mul]
    rw [hpyth]
    have htrunc_le : shiftedForrReal u v x' ^ 2 ≤ shiftedForrReal (walkX n S) (walkY n S) x' ^ 2 +
        ∑ i : Fin (2 * 2 ^ n), if (1 / 2 : ℝ) < |finalPos n S i| then (1 : ℝ) else 0 := by
      by_cases hbox : ∀ i : Fin (2 * 2 ^ n), |finalPos n S i| ≤ 1 / 2
      · rw [show u = walkX n S from funext fun a =>
            trunc1_eq_of_abs_le_one ((hbox (idxEquiv n (.inl a))).trans (by norm_num)),
          show v = walkY n S from funext fun b =>
            trunc1_eq_of_abs_le_one ((hbox (idxEquiv n (.inr b))).trans (by norm_num))]
        linarith [sum_nonneg (s := (univ : Finset (Fin (2 * 2 ^ n)))) fun i _ =>
          show (0 : ℝ) ≤ if (1 / 2 : ℝ) < |finalPos n S i| then 1 else 0 by split_ifs <;> norm_num]
      · push Not at hbox
        obtain ⟨i₀, hi₀⟩ := hbox
        have h1 : shiftedForrReal u v x' ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2
          (abs_shiftedForrReal_le_one (fun _ => abs_trunc1_le_one _)
            (fun _ => abs_trunc1_le_one _) x')
        have hind := one_le_sum_finalPos_exceed S hi₀
        nlinarith [sq_nonneg (shiftedForrReal (walkX n S) (walkY n S) x')]
    linarith
  calc _ ≤ 𝔼 S, (shiftedForrReal (walkX n S) (walkY n S) x' ^ 2 +
          (∑ i : Fin (2 * 2 ^ n), if (1 / 2 : ℝ) < |finalPos n S i| then (1 : ℝ) else 0) +
          3 / (2 : ℝ) ^ n) := expect_le_expect fun S _ => hperS S
    _ = (𝔼 S, shiftedForrReal (walkX n S) (walkY n S) x' ^ 2) +
        (∑ i : Fin (2 * 2 ^ n), 𝔼 S, (if (1 / 2 : ℝ) < |finalPos n S i| then (1 : ℝ) else 0)) +
        3 / (2 : ℝ) ^ n := by
        rw [expect_add_distrib, expect_add_distrib, expect_sum_comm, expect_const univ_nonempty]
    _ ≤ 2 * rtEps n ^ 2 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n + 3 / (2 : ℝ) ^ n := by
        rw [walk_quad_moment_ne_zero hn hx']
        gcongr
        exact finalPos_tail_sum_le hn
    _ ≤ 6 / (2 : ℝ) ^ n := by
        have h1 : 2 * rtEps n ^ 2 / (2 : ℝ) ^ n ≤ 2 / (2 : ℝ) ^ n :=
          (div_le_div_iff_of_pos_right hN).2 (by nlinarith [rtEps_lt_one_div_56 hn])
        have h6 : 2 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n + 3 / (2 : ℝ) ^ n = 6 / (2 : ℝ) ^ n := by ring
        linarith

/-- The good YES set `G_YES(ε)` for a dual-good parity-check matrix `A`, radius `r₂`, and
correlation threshold `eps`. -/
@[expose] noncomputable def goodYesSet {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (r₂ : ℕ) (eps : ℝ) : Set ((BitString n → Bool) × (BitString n → Bool)) :=
  { fg | eps / 2 ≤ forrelation fg.1 fg.2 ∧
    ∑ w : BitString m with 0 < weight w ∧ weight w ≤ 2 * r₂,
      shiftedForrelation fg.1 fg.2 (matVec A w) ^ 2 ≤ (2 : ℝ) ^ (-(m : ℝ) / 10) }

/-- The good NO set `G_NO` for a dual-good parity-check matrix `A` and radius `r₂`. -/
@[expose] noncomputable def goodNoSet {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (r₂ : ℕ) : Set ((BitString n → Bool) × (BitString n → Bool)) :=
  { fg | ∑ w : BitString m with weight w ≤ 2 * r₂,
      shiftedForrelation fg.1 fg.2 (matVec A w) ^ 2 ≤ (2 : ℝ) ^ (-(m : ℝ) / 10) }

open Classical in
/-- **Concentration of `goodYesSet` under `discreteRT n`**:
for any dual-good matrix `A` with dual distance `> 2 * r₂`, Hamming ball volume
`Vol_m(2 * r₂) < 2 ^ (3 * m / 10)`, and rate `n > 8 * m / 15`,
`Pr_{discreteRT n}[∉ goodYesSet A r₂ (rtEps n)] ≤
  84 / (rtEps n ^ 2 * 2 ^ n) + 6 * 2 ^ (-(m : ℝ) / 10)`. -/
theorem prob_not_goodYesSet_le {n m r₂ : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (hdual : ∀ w : BitString m, 0 < weight w → weight w ≤ 2 * r₂ → matVec A w ≠ 0)
    (hvol : (#(univ.filter fun w : BitString m => weight w ≤ 2 * r₂) : ℝ) <
      (2 : ℝ) ^ ((3 : ℝ) * m / 10))
    (hrate : (8 : ℝ) * m / 15 < (n : ℝ)) :
    (∑ x : BitString (2 * 2 ^ n),
        if decodePair x ∈ goodYesSet A r₂ (rtEps n) then (0 : ℝ) else discreteRTProb n x) ≤
      84 / (rtEps n ^ 2 * (2 : ℝ) ^ n) + 6 * (2 : ℝ) ^ (-(m : ℝ) / 10) := by
  classical
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ) / 10) := Real.rpow_pos_of_pos (by norm_num) _
  set S_ball : Finset (BitString m) := univ.filter fun w => 0 < weight w ∧ weight w ≤ 2 * r₂
  have hpt : ∀ x : BitString (2 * 2 ^ n),
      (if decodePair x ∈ goodYesSet A r₂ (rtEps n) then (0 : ℝ) else discreteRTProb n x) ≤
        (if forrelation (decodePair x).1 (decodePair x).2 < rtEps n / 2 then
          discreteRTProb n x else 0) +
        discreteRTProb n x *
          ((∑ w ∈ S_ball, shiftedForrelation (decodePair x).1 (decodePair x).2 (matVec A w) ^ 2) /
            (2 : ℝ) ^ (-(m : ℝ) / 10)) := fun x => by
    have hp := discreteRTProb_nonneg n x
    have hsnn : 0 ≤ ∑ w ∈ S_ball,
        shiftedForrelation (decodePair x).1 (decodePair x).2 (matVec A w) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have h1nn : 0 ≤ if forrelation (decodePair x).1 (decodePair x).2 < rtEps n / 2 then
        discreteRTProb n x else 0 := by split_ifs <;> linarith
    have h2nn : 0 ≤ discreteRTProb n x * ((∑ w ∈ S_ball,
        shiftedForrelation (decodePair x).1 (decodePair x).2 (matVec A w) ^ 2) /
          (2 : ℝ) ^ (-(m : ℝ) / 10)) := by positivity
    by_cases hmem : decodePair x ∈ goodYesSet A r₂ (rtEps n)
    · simp only [hmem, ↓reduceIte]; linarith
    · simp only [hmem, ↓reduceIte]
      simp only [goodYesSet, Set.mem_ofPred_eq, not_and_or, not_le] at hmem
      rcases hmem with h1 | h2
      · simp only [h1, ↓reduceIte]; linarith
      · nlinarith [(one_le_div h2pos).2 h2.le]
  have hmarkov : (∑ x : BitString (2 * 2 ^ n), discreteRTProb n x *
      ((∑ w ∈ S_ball, shiftedForrelation (decodePair x).1 (decodePair x).2 (matVec A w) ^ 2) /
        (2 : ℝ) ^ (-(m : ℝ) / 10))) ≤ 6 * (2 : ℝ) ^ (-(m : ℝ) / 10) := by
    have hrew : (∑ x : BitString (2 * 2 ^ n), discreteRTProb n x *
        ((∑ w ∈ S_ball, shiftedForrelation (decodePair x).1 (decodePair x).2 (matVec A w) ^ 2) /
          (2 : ℝ) ^ (-(m : ℝ) / 10))) =
        (∑ w ∈ S_ball, ∑ x : BitString (2 * 2 ^ n), discreteRTProb n x *
          shiftedForrelation (decodePair x).1 (decodePair x).2 (matVec A w) ^ 2) /
        (2 : ℝ) ^ (-(m : ℝ) / 10) := by simp_rw [mul_div_assoc', ← sum_div, mul_sum]; rw [sum_comm]
    rw [hrew]
    have hsum_le : (∑ w ∈ S_ball, ∑ x : BitString (2 * 2 ^ n), discreteRTProb n x *
        shiftedForrelation (decodePair x).1 (decodePair x).2 (matVec A w) ^ 2) ≤
        (#S_ball : ℝ) * (6 / (2 : ℝ) ^ n) :=
      (sum_le_sum fun w hw => expect_discreteRT_shiftedForrelation_sq_le hn
        (hdual w (mem_filter.1 hw).2.1 (mem_filter.1 hw).2.2)).trans_eq (by
          rw [sum_const, nsmul_eq_mul])
    have hcard_le : (#S_ball : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) * m / 10) :=
      (by exact_mod_cast card_le_card (s := S_ball) fun w hw =>
        mem_filter.2 ⟨mem_univ w, (mem_filter.1 hw).2.2⟩ :
        (#S_ball : ℝ) ≤ (#(univ.filter fun w : BitString m => weight w ≤ 2 * r₂) : ℝ)).trans hvol.le
    have hN_ge : (2 : ℝ) ^ ((8 : ℝ) * m / 15) ≤ (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hrate.le
    have hexp_le : (2 : ℝ) ^ ((3 : ℝ) * m / 10) / (2 : ℝ) ^ ((8 : ℝ) * m / 15) /
        (2 : ℝ) ^ (-(m : ℝ) / 10) ≤ (2 : ℝ) ^ (-(m : ℝ) / 10) := by
      rw [← Real.rpow_sub (by norm_num), ← Real.rpow_sub (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) m])
    calc _ ≤ ((#S_ball : ℝ) * (6 / (2 : ℝ) ^ n)) / (2 : ℝ) ^ (-(m : ℝ) / 10) :=
          div_le_div_of_nonneg_right hsum_le h2pos.le
      _ ≤ ((2 : ℝ) ^ ((3 : ℝ) * m / 10) * (6 / (2 : ℝ) ^ ((8 : ℝ) * m / 15))) /
            (2 : ℝ) ^ (-(m : ℝ) / 10) := by gcongr
      _ = 6 * ((2 : ℝ) ^ ((3 : ℝ) * m / 10) / (2 : ℝ) ^ ((8 : ℝ) * m / 15) /
            (2 : ℝ) ^ (-(m : ℝ) / 10)) := by ring
      _ ≤ 6 * (2 : ℝ) ^ (-(m : ℝ) / 10) := by gcongr
  calc _ ≤ (∑ x, if forrelation (decodePair x).1 (decodePair x).2 < rtEps n / 2 then
          discreteRTProb n x else 0) +
        (∑ x, discreteRTProb n x * ((∑ w ∈ S_ball,
          shiftedForrelation (decodePair x).1 (decodePair x).2 (matVec A w) ^ 2) /
          (2 : ℝ) ^ (-(m : ℝ) / 10))) := by
        rw [← sum_add_distrib]; exact sum_le_sum fun x _ => hpt x
    _ ≤ 84 / (rtEps n ^ 2 * (2 : ℝ) ^ n) + 6 * (2 : ℝ) ^ (-(m : ℝ) / 10) :=
        add_le_add (prob_forrelation_lt_half_rtEps_le hn) hmarkov

open Classical in
/-- **Concentration of `goodNoSet` under the uniform distribution**:
for any matrix `A` with Hamming ball volume `Vol_m(2 * r₂) < 2 ^ (3 * m / 10)` and
`n > 8 * m / 15`,
`Pr_{uniform}[∉ goodNoSet A r₂] ≤ 2 ^ (-(m : ℝ) / 10)`. -/
theorem prob_not_goodNoSet_le {n m r₂ : ℕ}
    (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (hvol : (#(univ.filter fun w : BitString m => weight w ≤ 2 * r₂) : ℝ) <
      (2 : ℝ) ^ ((3 : ℝ) * m / 10))
    (hrate : (8 : ℝ) * m / 15 < (n : ℝ)) :
    (𝔼 fg : (BitString n → Bool) × (BitString n → Bool),
        if fg ∈ goodNoSet A r₂ then (0 : ℝ) else (1 : ℝ)) ≤
      (2 : ℝ) ^ (-(m : ℝ) / 10) := by
  classical
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ) / 10) := Real.rpow_pos_of_pos (by norm_num) _
  set B_ball : Finset (BitString m) := univ.filter fun w => weight w ≤ 2 * r₂
  have hN_ge : (2 : ℝ) ^ ((8 : ℝ) * m / 15) ≤ (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hrate.le
  calc (𝔼 fg : (BitString n → Bool) × (BitString n → Bool),
          if fg ∈ goodNoSet A r₂ then (0 : ℝ) else (1 : ℝ))
      ≤ 𝔼 fg : (BitString n → Bool) × (BitString n → Bool),
          (∑ w ∈ B_ball, shiftedForrelation fg.1 fg.2 (matVec A w) ^ 2) /
            (2 : ℝ) ^ (-(m : ℝ) / 10) := expect_le_expect fun fg _ => by
        by_cases hmem : fg ∈ goodNoSet A r₂
        · simp only [hmem, ↓reduceIte]
          exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) h2pos.le
        · simp only [hmem, ↓reduceIte]
          simp only [goodNoSet, Set.mem_ofPred_eq, not_le] at hmem
          exact (one_le_div h2pos).2 hmem.le
    _ = ((#B_ball : ℝ) * ((2 : ℝ) ^ n)⁻¹) / (2 : ℝ) ^ (-(m : ℝ) / 10) := by
        rw [← expect_div, expect_sum_comm]
        simp_rw [expect_uniform_shiftedForrelation_sq, sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ ((3 : ℝ) * m / 10) * ((2 : ℝ) ^ ((8 : ℝ) * m / 15))⁻¹) /
          (2 : ℝ) ^ (-(m : ℝ) / 10) := by gcongr
    _ = (2 : ℝ) ^ ((3 : ℝ) * m / 10 - (8 : ℝ) * m / 15 - (-(m : ℝ) / 10)) := by
        rw [← div_eq_mul_inv, ← Real.rpow_sub (by norm_num), ← Real.rpow_sub (by norm_num)]
    _ ≤ (2 : ℝ) ^ (-(m : ℝ) / 10) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- **Conditioning TV-distance bound**: conditioning two finite distributions `p, q` on events
`G₁, G₂` shifts the expectation of any `[0, 1]`-valued function `h` by at most
`Pr_p[¬G₁] + Pr_q[¬G₂]`. -/
theorem abs_expect_cond_sub_le {α : Type*} [Fintype α]
    {p q h : α → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (G₁ G₂ : α → Prop) [DecidablePred G₁] [DecidablePred G₂]
    (hP₁ : 0 < ∑ x with G₁ x, p x) (hP₂ : 0 < ∑ x with G₂ x, q x) :
    |(∑ x with G₁ x, p x * h x) / (∑ x with G₁ x, p x) -
      (∑ x with G₂ x, q x * h x) / (∑ x with G₂ x, q x)| ≤
      |(∑ x, p x * h x) - (∑ x, q x * h x)| +
        (∑ x with ¬ G₁ x, p x) + (∑ x with ¬ G₂ x, q x) := by
  have hsingle : ∀ (w : α → ℝ) (_ : ∀ x, 0 ≤ w x) (_ : ∑ x, w x = 1)
      (G : α → Prop) [DecidablePred G] (_ : 0 < ∑ x with G x, w x),
      |(∑ x with G x, w x * h x) / (∑ x with G x, w x) - ∑ x, w x * h x| ≤
        ∑ x with ¬ G x, w x := fun w hw0 hw1 G _ hP => by
    set P := ∑ x with G x, w x; set Q := ∑ x with ¬ G x, w x
    set E_in := ∑ x with G x, w x * h x; set E_out := ∑ x with ¬ G x, w x * h x
    have hPQ : 1 - P = Q := by linarith [sum_filter_add_sum_filter_not (univ : Finset α) G w]
    have hE := sum_filter_add_sum_filter_not (univ : Finset α) G (fun x => w x * h x)
    have hEin0 : 0 ≤ E_in := sum_nonneg fun x _ => mul_nonneg (hw0 x) (hh x).1
    have hEin_le : E_in ≤ P := sum_le_sum fun x _ => mul_le_of_le_one_right (hw0 x) (hh x).2
    have hEout0 : 0 ≤ E_out := sum_nonneg fun x _ => mul_nonneg (hw0 x) (hh x).1
    have hEout_le : E_out ≤ Q := sum_le_sum fun x _ => mul_le_of_le_one_right (hw0 x) (hh x).2
    have hQ0 : 0 ≤ Q := sum_nonneg fun x _ => hw0 x
    have hdiff : E_in / P - ∑ x, w x * h x = (E_in / P) * Q - E_out := by
      rw [← hE, ← hPQ]; field_simp [hP.ne']; ring
    rw [hdiff, abs_le]
    constructor <;> nlinarith [div_nonneg hEin0 hP.le, (div_le_one hP).2 hEin_le]
  have h1 := hsingle p hp0 hp1 G₁ hP₁; have h2 := hsingle q hq0 hq1 G₂ hP₂
  set A := (∑ x with G₁ x, p x * h x) / (∑ x with G₁ x, p x) - ∑ x, p x * h x
  set B := (∑ x, p x * h x) - (∑ x, q x * h x)
  set C := (∑ x with G₂ x, q x * h x) / (∑ x with G₂ x, q x) - ∑ x, q x * h x
  rw [show (∑ x with G₁ x, p x * h x) / (∑ x with G₁ x, p x) -
      (∑ x with G₂ x, q x * h x) / (∑ x with G₂ x, q x) = A + B - C by ring]
  linarith [abs_sub (A + B) C, abs_add_le A B]

/-! ### Section 5: Strictly 1-local oracle lift and `AC⁰` preservation -/

/-- Strictly 1-local lifted oracle slice `L(A, decPrimal, f, g) : BitString (2 * m) → Bool`:
splits `z = (s_sel, v)` into two `m`-bit halves; if `weight s_sel < m / 2` returns
`f (matVec A v)`, otherwise decodes `v` via `decPrimal` and returns `g y` (or `false` on `none`). -/
@[expose] def liftedSlice {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (decPrimal : BitString m → Option (BitString n))
    (f g : BitString n → Bool) (z : BitString (2 * m)) : Bool :=
  let s_sel : BitString m := fun i => z ⟨i.val, by omega⟩
  let v : BitString m := fun i => z ⟨m + i.val, by omega⟩
  if weight s_sel < m / 2 then f (matVec A v) else (decPrimal v).elim false g

/-- The 1-local wire substitution realizing `MCSP.truthTable (2 * m) (liftedSlice A decPrimal f g)`
from `encodePair f g`. -/
@[expose] def liftSubst {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (decPrimal : BitString m → Option (BitString n)) :
    Fin (2 ^ (2 * m)) → Fin (2 * 2 ^ n) ⊕ Bool := fun idx =>
  let z : BitString (2 * m) := (BitString.equivFin (2 * m)).symm idx
  let s_sel : BitString m := fun i => z ⟨i.val, by omega⟩
  let v : BitString m := fun i => z ⟨m + i.val, by omega⟩
  if weight s_sel < m / 2 then .inl (idxEquiv n (.inl (matVec A v)))
  else match decPrimal v with | none => .inr false | some y => .inl (idxEquiv n (.inr y))

theorem substitute_liftSubst {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (decPrimal : BitString m → Option (BitString n))
    (f g : BitString n → Bool) :
    substitute (liftSubst A decPrimal) (encodePair f g) =
      MCSP.truthTable (2 * m) (liftedSlice A decPrimal f g) := funext fun idx => by
  simp only [substitute, liftSubst, MCSP.truthTable_apply, liftedSlice]
  set z := (BitString.equivFin (2 * m)).symm idx
  by_cases hwt : weight (fun i : Fin m => z ⟨i.val, by omega⟩) < m / 2
  · simp only [hwt, ↓reduceIte, Sum.elim_inl, encodePair, Equiv.symm_apply_apply]
  · simp only [hwt, ↓reduceIte]
    cases decPrimal (fun i : Fin m => z ⟨m + i.val, by omega⟩) with
    | none => simp only [Sum.elim_inr, id_eq, Option.elim_none]
    | some y => simp only [Sum.elim_inl, encodePair, Equiv.symm_apply_apply, Sum.elim_inr,
        Option.elim_some]

/-- **Exact 1-local `AC⁰` preservation**: for any unbounded fan-in circuit `C` on `2 ^ (2 * m)`
inputs, there is an unbounded fan-in circuit `C'` on `2 * 2 ^ n` inputs of depth at most
`C.depth + 1` and size at most `C.size + 2` that computes `C` composed with
`MCSP.truthTable (2 * m) (liftedSlice A decPrimal f g)`. -/
theorem liftedSlice_ac0_preserve {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (decPrimal : BitString m → Option (BitString n))
    (C : Circuit Unbounded.signature (2 ^ (2 * m)) 1) :
    ∃ C' : Circuit Unbounded.signature (2 * 2 ^ n) 1,
      (∀ f g : BitString n → Bool,
        C'.eval Unbounded.interpretation (encodePair f g) 0 =
          C.eval Unbounded.interpretation
            (MCSP.truthTable (2 * m) (liftedSlice A decPrimal f g)) 0) ∧
      C'.depth ≤ C.depth + 1 ∧ C'.size ≤ C.size + 2 := by
  let subC : Circuit Unbounded.signature (2 * 2 ^ n) (2 ^ (2 * m)) :=
    (substituteCircuit (liftSubst A decPrimal)).mapOp Unbounded.deMorganToUnbounded
  let C' : Circuit Unbounded.signature (2 * 2 ^ n) 1 := C.comp subC
  refine ⟨C', fun f g => by simp only [C', subC, Circuit.eval_comp,
      Circuit.eval_mapOp (I := Boolean.interpretation), eval_substituteCircuit,
      substitute_liftSubst],
    (Circuit.depth_comp_le C subC).trans
      (Nat.add_le_add_left (by simp only [subC]; circuit_bound) _), ?_⟩
  have h : C'.size = subC.size + C.size := by simp only [C', circuit_simps]
  have hs : subC.size = 2 := by simp only [subC, Circuit.size_mapOp, size_substituteCircuit]
  omega

end Cslib.Circuits.Boolean.Forrelation
