/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.GoldreichTal.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Fooling, Binary Fourier Analysis, and Directional-Difference Degree Reduction

Foundational primitives supporting Viola's sum-of-small-bias fooling framework ([Viola2009]) and
code-masked degree-`d` polynomial-PRG matrix rigidity barriers ([GoldreichTal2018]):
polynomial expectations and `FoolsDegMat`, binary Fourier inversion, Parseval and autocorrelation
identities on `Fin N → ZMod 2`, and `MvPolynomial` directional-difference degree reduction over
`ZMod 2`. This module establishes the Fourier and polynomial-difference foundations; it does not
itself prove Viola's full fooling theorem or a rigidity barrier.

## Main definitions

* `Cslib.GoldreichTalRigidity.vecPolyExpect`, `Cslib.GoldreichTalRigidity.vecUniformBias`:
  expectation and uniform bias `𝔼[(-1)^{P(x)}]` of a multivariate `𝔽₂`-polynomial on `𝔽₂^N`.
* `Cslib.GoldreichTalRigidity.matPolyExpect`, `Cslib.GoldreichTalRigidity.matUniformBias`,
  `Cslib.GoldreichTalRigidity.FoolsDegMat`: matrix polynomial expectation, uniform bias, and
  degree-`d` fooling predicate on `𝔽₂^{n × n}`.
* `Cslib.GoldreichTalRigidity.funcFourier`: real-valued binary Fourier transform on `𝔽₂^N`.
* `Cslib.GoldreichTalRigidity.shiftPoly`, `Cslib.GoldreichTalRigidity.diffPoly`: shifted
  polynomial `P(y + u)` and directional difference `P(y + u) + P(y + v)` over `𝔽₂`.

## Main results

* `Cslib.GoldreichTalRigidity.fourier_inversion`,
  `Cslib.GoldreichTalRigidity.expect_eq_sum_fourier`,
  `Cslib.GoldreichTalRigidity.parseval_funcFourier`,
  `Cslib.GoldreichTalRigidity.autocorr_eq_fourier`: Fourier inversion, Plancherel/Parseval, and
  autocorrelation identities on `Fin N → ZMod 2`.
* `Cslib.GoldreichTalRigidity.eval_eq_vecInner_add_const_of_totalDegree_le_one`: affine
  representation of degree-`≤ 1` multivariate polynomials over `𝔽₂`.
* `Cslib.GoldreichTalRigidity.totalDegree_shiftPoly_add_self`,
  `Cslib.GoldreichTalRigidity.totalDegree_diffPoly`: directional differences strictly reduce
  `MvPolynomial.totalDegree` over `𝔽₂`.

## References

* [O. Goldreich, A. Tal, *Matrix rigidity of random Toeplitz matrices*][GoldreichTal2018]
* [E. Viola, *The sum of `D` small-bias generators fools polynomials of degree `D`*][Viola2009]
-/

public section

namespace Cslib.GoldreichTalRigidity

open Finset Matrix
open scoped BigOperators

/-! ### Polynomial Fooling Definitions -/

/-- Expectation `𝔼_{x ∼ μ}[(-1)^{P(x)}]` of a multivariate `𝔽₂`-polynomial on `𝔽₂^N`. -/
@[expose] noncomputable def vecPolyExpect {N : ℕ} (μ : (Fin N → ZMod 2) → ℝ)
    (P : MvPolynomial (Fin N) (ZMod 2)) : ℝ :=
  ∑ x : Fin N → ZMod 2, μ x * signBit (MvPolynomial.eval x P)

/-- Uniform bias `𝔼_{U ∼ Unif(𝔽₂^N)}[(-1)^{P(U)}]` of a multivariate `𝔽₂`-polynomial. -/
@[expose] noncomputable def vecUniformBias {N : ℕ} (P : MvPolynomial (Fin N) (ZMod 2)) : ℝ :=
  ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin N → ZMod 2, signBit (MvPolynomial.eval x P)

/-- Expectation `𝔼_{A ∼ μ}[(-1)^{P(A)}]` of an `𝔽₂`-polynomial on `n × n` matrices. -/
@[expose] noncomputable def matPolyExpect {n : ℕ} (μ : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ)
    (P : MvPolynomial (Fin n × Fin n) (ZMod 2)) : ℝ :=
  ∑ A : Matrix (Fin n) (Fin n) (ZMod 2),
    μ A * signBit (MvPolynomial.eval (fun p : Fin n × Fin n => A p.1 p.2) P)

/-- Uniform bias `𝔼_{U ∼ Unif(𝔽₂^{n × n})}[(-1)^{P(U)}]` of a matrix `𝔽₂`-polynomial. -/
@[expose] noncomputable def matUniformBias {n : ℕ}
    (P : MvPolynomial (Fin n × Fin n) (ZMod 2)) : ℝ :=
  ((2 : ℝ) ^ (n * n))⁻¹ *
    ∑ A : Matrix (Fin n) (Fin n) (ZMod 2),
      signBit (MvPolynomial.eval (fun p : Fin n × Fin n => A p.1 p.2) P)

/-- Predicate that `μ` `ε`-fools every degree-`≤ d` `𝔽₂`-polynomial on `𝔽₂^{n × n}`. -/
@[expose] def FoolsDegMat {n : ℕ} (μ : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ)
    (d : ℕ) (ε : ℝ) : Prop :=
  ∀ P : MvPolynomial (Fin n × Fin n) (ZMod 2), P.totalDegree ≤ d →
    |matPolyExpect μ P - matUniformBias P| ≤ ε

/-- Real-valued Fourier coefficient `F̂(α) = 2^{-N} ∑_x F(x) (-1)^{⟨α, x⟩}` on `𝔽₂^N`. -/
@[expose] noncomputable def funcFourier {N : ℕ} (F : (Fin N → ZMod 2) → ℝ)
    (α : Fin N → ZMod 2) : ℝ :=
  ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin N → ZMod 2, F x * signBit (vecInner α x)

/-- Shifted multivariate polynomial `y ↦ P(y + u)` over `𝔽₂`. -/
@[expose] noncomputable def shiftPoly {N : ℕ} (P : MvPolynomial (Fin N) (ZMod 2))
    (u : Fin N → ZMod 2) : MvPolynomial (Fin N) (ZMod 2) :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (u i)) P

/-- Directional-difference polynomial `y ↦ P(y + u) + P(y + v)` over `𝔽₂`. -/
@[expose] noncomputable def diffPoly {N : ℕ} (P : MvPolynomial (Fin N) (ZMod 2))
    (u v : Fin N → ZMod 2) : MvPolynomial (Fin N) (ZMod 2) :=
  shiftPoly P u + shiftPoly P v

/-- Monotonicity of `FoolsDegMat` in the degree bound and error tolerance. -/
theorem foolsDegMat_mono {n d₁ d₂ : ℕ} {μ : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ} {ε₁ ε₂ : ℝ}
    (h : FoolsDegMat μ d₂ ε₁) (hd : d₁ ≤ d₂) (hε : ε₁ ≤ ε₂) : FoolsDegMat μ d₁ ε₂ :=
  fun P hP => (h P (hP.trans hd)).trans hε

/-! ### Binary Vector and Cardinality Helpers -/

private theorem vec_add_self {α : Type*} (x : α → ZMod 2) : x + x = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (x i)

private theorem vec_add_cancel_right {α : Type*} (x y : α → ZMod 2) : (x + y) + y = x := by
  rw [add_assoc, vec_add_self, add_zero]

theorem vecInner_smul_left {α : Type*} [Fintype α] (a : ZMod 2) (x y : α → ZMod 2) :
    vecInner (a • x) y = a * vecInner x y := by
  unfold vecInner
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem vecInner_smul_right {α : Type*} [Fintype α] (a : ZMod 2) (x y : α → ZMod 2) :
    vecInner x (a • y) = a * vecInner x y := by
  rw [vecInner_comm, vecInner_smul_left, vecInner_comm]

private theorem card_vec_zmod2 (N : ℕ) : (Fintype.card (Fin N → ZMod 2) : ℝ) = (2 : ℝ) ^ N := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

private theorem two_pow_pos (N : ℕ) : (0 : ℝ) < (2 : ℝ) ^ N := by
  positivity

private theorem two_pow_ne_zero (N : ℕ) : ((2 : ℝ) ^ N) ≠ 0 :=
  ne_of_gt (two_pow_pos N)

/-! ### Distribution, Convolution, and Expectation Helpers -/

/-- Integrating a test function against a group convolution `xorConv μ ν`. -/
theorem sum_xorConv {G : Type*} [Fintype G] [AddCommGroup G] (μ ν : G → ℝ) (F : G → ℝ) :
    ∑ z : G, xorConv μ ν z * F z = ∑ x : G, μ x * ∑ y : G, ν y * F (x + y) := by
  unfold xorConv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft x).symm _ _ fun z => ?_
  simp only [Equiv.addLeft_symm_apply, add_neg_cancel_left, sub_eq_add_neg, add_comm z (-x)]

/-- Convolution multiplies small-bias bounds on binary vectors. -/
theorem isEpsBiasedVec_xorConv {α : Type*} [Fintype α] [DecidableEq α]
    {μ ν : (α → ZMod 2) → ℝ} {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hμ : IsEpsBiasedVec μ ε₁) (hν : IsEpsBiasedVec ν ε₂) :
    IsEpsBiasedVec (xorConv μ ν) (ε₁ * ε₂) := by
  intro γ hγ
  rw [vecFourier_xorConv, abs_mul]
  exact mul_le_mul (hμ γ hγ) (hν γ hγ) (abs_nonneg _) hε₁

/-- The expectation of a bounded function `|F| ≤ 1` under a probability distribution is in
`[-1, 1]`. -/
theorem abs_expect_le_one {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : IsProbDist μ)
    (F : α → ℝ) (hF : ∀ x, |F x| ≤ 1) :
    |∑ x : α, μ x * F x| ≤ 1 :=
  calc |∑ x : α, μ x * F x|
      ≤ ∑ x : α, |μ x * F x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, μ x * |F x| :=
          Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hμ.1 x)]
    _ ≤ ∑ x : α, μ x * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hF x) (hμ.1 x)
    _ = 1 := by simp only [mul_one]; exact hμ.2

theorem abs_vecPolyExpect_le_one {N : ℕ} {μ : (Fin N → ZMod 2) → ℝ} (hμ : IsProbDist μ)
    (P : MvPolynomial (Fin N) (ZMod 2)) :
    |vecPolyExpect μ P| ≤ 1 :=
  abs_expect_le_one hμ _ fun x => by rw [abs_signBit]

theorem abs_vecUniformBias_le_one {N : ℕ} (P : MvPolynomial (Fin N) (ZMod 2)) :
    |vecUniformBias P| ≤ 1 := by
  unfold vecUniformBias
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt (two_pow_pos N)))]
  calc ((2 : ℝ) ^ N)⁻¹ * |∑ x : Fin N → ZMod 2, signBit (MvPolynomial.eval x P)|
      ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin N → ZMod 2, |signBit (MvPolynomial.eval x P)| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N) := by
          simp only [abs_signBit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            card_vec_zmod2]
    _ = 1 := inv_mul_cancel₀ (two_pow_ne_zero N)

theorem abs_vecPolyExpect_sub_vecUniformBias_le_two {N : ℕ}
    {μ : (Fin N → ZMod 2) → ℝ} (hμ : IsProbDist μ)
    (P : MvPolynomial (Fin N) (ZMod 2)) :
    |vecPolyExpect μ P - vecUniformBias P| ≤ 2 :=
  calc |vecPolyExpect μ P - vecUniformBias P|
      ≤ |vecPolyExpect μ P| + |vecUniformBias P| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (abs_vecPolyExpect_le_one hμ P) (abs_vecUniformBias_le_one P)
    _ = 2 := by norm_num

/-- Cauchy–Schwarz / Jensen's inequality `(𝔼[g])² ≤ 𝔼[g²]` for a discrete probability
distribution. -/
theorem weighted_sq_le {α : Type*} [Fintype α] {ν : α → ℝ} (hν : IsProbDist ν) (g : α → ℝ) :
    (∑ y : α, ν y * g y) ^ 2 ≤ ∑ y : α, ν y * (g y) ^ 2 := by
  set c : ℝ := ∑ y : α, ν y * g y
  have hnn : 0 ≤ ∑ y : α, ν y * (g y - c) ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hν.1 y) (sq_nonneg _)
  have hexp : ∑ y : α, ν y * (g y - c) ^ 2 = (∑ y : α, ν y * (g y) ^ 2) - c ^ 2 := by
    have hterm : ∀ y : α, ν y * (g y - c) ^ 2 =
        ν y * (g y) ^ 2 - 2 * c * (ν y * g y) + c ^ 2 * ν y := fun y => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hν.2]
    ring
  linarith

/-! ### Fourier Analysis on `Fin N → ZMod 2` -/

/-- Fourier inversion `F(x) = ∑_α F̂(α) (-1)^{⟨α, x⟩}` on `𝔽₂^N`. -/
theorem fourier_inversion {N : ℕ} (F : (Fin N → ZMod 2) → ℝ) (x : Fin N → ZMod 2) :
    F x = ∑ α : Fin N → ZMod 2, funcFourier F α * signBit (vecInner α x) := by
  unfold funcFourier
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin N → ZMod 2,
      (∑ α : Fin N → ZMod 2, F y * signBit (vecInner α y) * signBit (vecInner α x)) =
        F y * (if y = x then (2 : ℝ) ^ N else 0) := by
    intro y
    have h1 : ∀ α : Fin N → ZMod 2,
        F y * signBit (vecInner α y) * signBit (vecInner α x) =
          F y * signBit (vecInner (y + x) α) := fun α => by
      rw [mul_assoc, ← signBit_add, ← vecInner_add_right, vecInner_comm]
    simp_rw [h1, ← Finset.mul_sum, sum_signBit_vecInner, Fintype.card_fin]
    have hiff : (y + x = 0) ↔ (y = x) := by
      refine ⟨fun h => ?_, fun h => h ▸ vec_add_self y⟩
      have := congrArg (· + x) h
      simpa only [vec_add_cancel_right, zero_add] using this
    simp only [hiff]
  simp_rw [hinner]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    rw [mul_comm (F x), inv_mul_cancel_left₀ (two_pow_ne_zero N)]
  · intro y _ hy
    simp only [hy, ↓reduceIte, mul_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Plancherel identity `∑_x μ(x) F(x) = ∑_α F̂(α) μ̂(α)` on `𝔽₂^N`. -/
theorem expect_eq_sum_fourier {N : ℕ} (μ : (Fin N → ZMod 2) → ℝ) (F : (Fin N → ZMod 2) → ℝ) :
    ∑ x : Fin N → ZMod 2, μ x * F x =
      ∑ α : Fin N → ZMod 2, funcFourier F α * vecFourier μ α := by
  conv_lhs =>
    arg 2
    ext x
    rw [fourier_inversion F x, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold vecFourier
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Deviation of `𝔼_{x ∼ μ}[F(x)]` from the uniform average as a sum over nonzero frequencies. -/
theorem expect_sub_unif_eq_sum_erase_zero {N : ℕ} {μ : (Fin N → ZMod 2) → ℝ} (hμ : IsProbDist μ)
    (F : (Fin N → ZMod 2) → ℝ) :
    (∑ x : Fin N → ZMod 2, μ x * F x) - ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin N → ZMod 2, F x =
      ∑ α ∈ Finset.univ.erase (0 : Fin N → ZMod 2), funcFourier F α * vecFourier μ α := by
  rw [expect_eq_sum_fourier, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N → ZMod 2)),
    vecFourier_zero hμ, mul_one]
  have hf0 : funcFourier F 0 = ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin N → ZMod 2, F x := by
    simp only [funcFourier, vecInner_zero_left, signBit_zero, mul_one]
  rw [hf0]
  ring

/-- Parseval's identity `∑_α F̂(α)² = 2^{-N} ∑_x F(x)²` on `𝔽₂^N`. -/
theorem parseval_funcFourier {N : ℕ} (F : (Fin N → ZMod 2) → ℝ) :
    ∑ α : Fin N → ZMod 2, (funcFourier F α) ^ 2 =
      ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin N → ZMod 2, (F x) ^ 2 := by
  have h := expect_eq_sum_fourier (fun x => ((2 : ℝ) ^ N)⁻¹ * F x) F
  have h1 : ∀ α : Fin N → ZMod 2,
      vecFourier (fun x => ((2 : ℝ) ^ N)⁻¹ * F x) α = funcFourier F α := fun α => by
    unfold vecFourier funcFourier
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp_rw [h1, ← sq] at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Parseval's identity for Boolean sign functions `x ↦ (-1)^{f(x)}`. -/
theorem parseval_sign_func {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) :
    ∑ α : Fin N → ZMod 2, (funcFourier (fun x => signBit (f x)) α) ^ 2 = 1 := by
  rw [parseval_funcFourier]
  simp only [signBit_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    card_vec_zmod2]
  exact inv_mul_cancel₀ (two_pow_ne_zero N)

/-- Autocorrelation Fourier identity `2^{-N} ∑_u F(u) F(u + z) = ∑_α F̂(α)² (-1)^{⟨α, z⟩}`. -/
theorem autocorr_eq_fourier {N : ℕ} (F : (Fin N → ZMod 2) → ℝ) (z : Fin N → ZMod 2) :
    ((2 : ℝ) ^ N)⁻¹ * ∑ u : Fin N → ZMod 2, F u * F (u + z) =
      ∑ α : Fin N → ZMod 2, (funcFourier F α) ^ 2 * signBit (vecInner α z) := by
  have h1 : ∀ u : Fin N → ZMod 2,
      F u * F (u + z) =
        ∑ α : Fin N → ZMod 2,
          funcFourier F α * signBit (vecInner α z) * (F u * signBit (vecInner α u)) := by
    intro u
    conv_lhs => rw [fourier_inversion F (u + z)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [vecInner_add_right, signBit_add]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.mul_sum]
  unfold funcFourier
  ring

/-! ### `MvPolynomial` Affine Representation and Directional-Difference Degree Reduction -/

private theorem finsupp_eq_zero_or_single_of_sum_le_one {N : ℕ} {m : Fin N →₀ ℕ}
    (hsum : m.sum (fun _ k => k) ≤ 1) :
    m = 0 ∨ ∃ i : Fin N, m = Finsupp.single i 1 := by
  by_cases hm0 : m = 0
  · exact Or.inl hm0
  · right
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hpos : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hle : m i ≤ m.sum (fun _ k => k) :=
      Finset.single_le_sum (f := fun k => m k) (fun _ _ => Nat.zero_le _) hi
    have hmi : m i = 1 := le_antisymm (le_trans hle hsum) hpos
    refine ⟨i, Finsupp.ext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji
      simp only [hmi, Finsupp.single_eq_same]
    · simp only [Finsupp.single_eq_of_ne hji]
      by_contra hmj
      have hjmem : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
      have hjpos : 1 ≤ m j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hmj)
      have hsub : ({i, j} : Finset (Fin N)) ⊆ m.support := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have hpair : m i + m j ≤ m.sum (fun _ k => k) := by
        have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => m k) hsub
          (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair (Ne.symm hji)] at hsum2
      omega

/-- Every multivariate polynomial of total degree at most `1` over `𝔽₂` evaluates as an affine
linear form `⟨α, x⟩ + c`. -/
theorem eval_eq_vecInner_add_const_of_totalDegree_le_one {N : ℕ}
    (P : MvPolynomial (Fin N) (ZMod 2)) (hdeg : P.totalDegree ≤ 1) :
    ∃ (α : Fin N → ZMod 2) (c : ZMod 2),
      ∀ x : Fin N → ZMod 2, MvPolynomial.eval x P = vecInner α x + c := by
  refine ⟨fun i => P.coeff (Finsupp.single i 1), P.coeff 0, fun x => ?_⟩
  rw [MvPolynomial.eval_eq']
  let S : Finset (Fin N →₀ ℕ) :=
    insert 0 (Finset.univ.image fun i : Fin N => Finsupp.single i 1)
  have hsub : P.support ⊆ S := by
    intro m hm
    rcases finsupp_eq_zero_or_single_of_sum_le_one
        (le_trans (MvPolynomial.le_totalDegree hm) hdeg) with rfl | ⟨i, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [Finset.sum_subset hsub]
  · have hnotmem : (0 : Fin N →₀ ℕ) ∉ Finset.univ.image (fun i : Fin N => Finsupp.single i 1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have h0 := congrArg (fun f : Fin N →₀ ℕ => f i) hi
      simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply, one_ne_zero] at h0
    rw [Finset.sum_insert hnotmem]
    have hinj : Function.Injective (fun i : Fin N => Finsupp.single i 1) :=
      Finsupp.single_left_injective one_ne_zero
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    have h0term : P.coeff 0 * ∏ i : Fin N, x i ^ (0 : Fin N →₀ ℕ) i = P.coeff 0 := by
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    have hiterms : ∀ i : Fin N,
        P.coeff (Finsupp.single i 1) * ∏ j : Fin N, x j ^ (Finsupp.single i 1) j =
          P.coeff (Finsupp.single i 1) * x i := by
      intro i
      congr 1
      rw [Finset.prod_eq_single i]
      · simp only [Finsupp.single_eq_same, pow_one]
      · intro j _ hj
        simp only [Finsupp.single_eq_of_ne hj, pow_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [h0term]
    simp_rw [hiterms]
    rw [add_comm]
    rfl
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

/-- Evaluation of the shifted polynomial `shiftPoly P u` at `y` equals `P(u + y)`. -/
theorem eval_shiftPoly {N : ℕ} (P : MvPolynomial (Fin N) (ZMod 2)) (u y : Fin N → ZMod 2) :
    MvPolynomial.eval y (shiftPoly P u) = MvPolynomial.eval (u + y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [shiftPoly, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C]
  | add p q hp hq =>
      have h1 : shiftPoly (p + q) u = shiftPoly p u + shiftPoly q u := map_add _ p q
      rw [h1, map_add, map_add, hp, hq]
  | mul_X p i hp =>
      have h1 : shiftPoly (p * MvPolynomial.X i) u =
          shiftPoly p u * (MvPolynomial.X i + MvPolynomial.C (u i)) := by
        simp only [shiftPoly, map_mul, MvPolynomial.aeval_X]
      rw [h1, map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, hp,
        map_mul, MvPolynomial.eval_X, Pi.add_apply, add_comm (y i)]

/-- Evaluation of the directional difference `diffPoly P u v` at `y` equals
`P(u + y) + P(v + y)`. -/
theorem eval_diffPoly {N : ℕ} (P : MvPolynomial (Fin N) (ZMod 2)) (u v y : Fin N → ZMod 2) :
    MvPolynomial.eval y (diffPoly P u v) =
      MvPolynomial.eval (u + y) P + MvPolynomial.eval (v + y) P := by
  unfold diffPoly
  rw [map_add, eval_shiftPoly, eval_shiftPoly]

private theorem totalDegree_X_add_C_le_one {N : ℕ} (i : Fin N) (a : ZMod 2) :
    (MvPolynomial.X i + MvPolynomial.C a : MvPolynomial (Fin N) (ZMod 2)).totalDegree ≤ 1 :=
  calc (MvPolynomial.X i + MvPolynomial.C a : MvPolynomial (Fin N) (ZMod 2)).totalDegree
      ≤ max (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)).totalDegree
            (MvPolynomial.C a : MvPolynomial (Fin N) (ZMod 2)).totalDegree :=
          MvPolynomial.totalDegree_add _ _
    _ ≤ max 1 0 :=
          max_le_max (le_of_eq (MvPolynomial.totalDegree_X i))
            (by rw [MvPolynomial.totalDegree_C])
    _ = 1 := by norm_num

private theorem exists_finsupp_sub_single_of_sum_eq_succ {N n : ℕ} {m : Fin N →₀ ℕ}
    (hm : m.sum (fun _ k => k) = n + 1) :
    ∃ (i : Fin N) (m' : Fin N →₀ ℕ),
      m' + Finsupp.single i 1 = m ∧ m'.sum (fun _ k => k) = n := by
  have hmne : m ≠ 0 := by
    intro h0
    subst h0
    simp only [Finsupp.sum_zero_index, Nat.zero_ne_add_one] at hm
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hmne
  have hmi_pos : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  let m' : Fin N →₀ ℕ := m - Finsupp.single i 1
  have hm_eq : m' + Finsupp.single i 1 = m := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji,
        Nat.sub_zero, add_zero]
  have hm'_sum : m'.sum (fun _ k => k) = n := by
    have hsum_add : (m' + Finsupp.single i 1).sum (fun _ k => k) =
        m'.sum (fun _ k => k) + (Finsupp.single i 1).sum (fun _ k => k) :=
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hm_eq, hm, Finsupp.sum_single_index rfl] at hsum_add
    omega
  exact ⟨i, m', hm_eq, hm'_sum⟩

private theorem totalDegree_shiftPoly_monomial_sub {N : ℕ} (u : Fin N → ZMod 2) :
    ∀ (n : ℕ) (m : Fin N →₀ ℕ), m.sum (fun _ k => k) = n → ∀ (c : ZMod 2),
      (n = 0 → shiftPoly (MvPolynomial.monomial m c) u - MvPolynomial.monomial m c = 0) ∧
      (shiftPoly (MvPolynomial.monomial m c) u - MvPolynomial.monomial m c).totalDegree ≤ n - 1
  | 0, m, hm, c => by
      have hm0 : m = 0 := by
        ext i
        by_contra hmi
        have hi : i ∈ m.support := Finsupp.mem_support_iff.mpr hmi
        have hpos : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hmi)
        have hle : m i ≤ m.sum (fun _ k => k) :=
          Finset.single_le_sum (f := fun k => m k) (fun _ _ => Nat.zero_le _) hi
        omega
      subst hm0
      have hsub0 : shiftPoly (MvPolynomial.monomial (0 : Fin N →₀ ℕ) c) u -
          MvPolynomial.monomial (0 : Fin N →₀ ℕ) c = 0 := by
        simp only [shiftPoly, MvPolynomial.monomial_zero', MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, sub_self]
      exact ⟨fun _ => hsub0, by rw [hsub0, MvPolynomial.totalDegree_zero]⟩
  | n + 1, m, hm, c => by
      refine ⟨fun h => absurd h (Nat.succ_ne_zero n), ?_⟩
      obtain ⟨i, m', hm_eq, hm'_sum⟩ := exists_finsupp_sub_single_of_sum_eq_succ hm
      have hmon : MvPolynomial.monomial m c = MvPolynomial.monomial m' c * MvPolynomial.X i := by
        rw [← hm_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      have hS_mul : shiftPoly (MvPolynomial.monomial m' c * MvPolynomial.X i) u =
          shiftPoly (MvPolynomial.monomial m' c) u * (MvPolynomial.X i + MvPolynomial.C (u i)) := by
        simp only [shiftPoly, map_mul, MvPolynomial.aeval_X]
      have hdecomp :
          shiftPoly (MvPolynomial.monomial m c) u - MvPolynomial.monomial m c =
            (shiftPoly (MvPolynomial.monomial m' c) u - MvPolynomial.monomial m' c) *
              (MvPolynomial.X i + MvPolynomial.C (u i)) +
            MvPolynomial.monomial m' c * MvPolynomial.C (u i) := by
        rw [hmon, hS_mul]
        ring
      rw [hdecomp, Nat.add_sub_cancel]
      have hih := totalDegree_shiftPoly_monomial_sub u n m' hm'_sum c
      have hterm1 :
          ((shiftPoly (MvPolynomial.monomial m' c) u - MvPolynomial.monomial m' c) *
            (MvPolynomial.X i + MvPolynomial.C (u i))).totalDegree ≤ n := by
        by_cases hn0 : n = 0
        · rw [hih.1 hn0, zero_mul, MvPolynomial.totalDegree_zero]
          exact Nat.zero_le _
        · calc ((shiftPoly (MvPolynomial.monomial m' c) u - MvPolynomial.monomial m' c) *
                  (MvPolynomial.X i + MvPolynomial.C (u i))).totalDegree
              ≤ (shiftPoly (MvPolynomial.monomial m' c) u - MvPolynomial.monomial m' c).totalDegree
                  + (MvPolynomial.X i + MvPolynomial.C (u i)).totalDegree :=
                  MvPolynomial.totalDegree_mul _ _
            _ ≤ (n - 1) + 1 := add_le_add hih.2 (totalDegree_X_add_C_le_one i (u i))
            _ = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
      have hterm2 : (MvPolynomial.monomial m' c * MvPolynomial.C (u i)).totalDegree ≤ n :=
        calc (MvPolynomial.monomial m' c * MvPolynomial.C (u i)).totalDegree
            ≤ (MvPolynomial.monomial m' c).totalDegree + (MvPolynomial.C (u i)).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
          _ ≤ m'.sum (fun _ k => k) + 0 :=
                add_le_add (MvPolynomial.totalDegree_monomial_le m' c)
                  (by rw [MvPolynomial.totalDegree_C])
          _ = n := by rw [hm'_sum, add_zero]
      exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hterm1 hterm2)

private theorem totalDegree_finset_sum_le {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) (ZMod 2)) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, MvPolynomial.totalDegree_zero, Nat.zero_le]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact hf a (Finset.mem_insert_self a s)
      · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private theorem mvPoly_add_self {N : ℕ} (P : MvPolynomial (Fin N) (ZMod 2)) : P + P = 0 := by
  ext m
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
    Finsupp.zero_apply, CharTwo.add_self_eq_zero]

/-- Shifting and adding `P` over `𝔽₂` reduces total degree by at least `1`. -/
theorem totalDegree_shiftPoly_add_self {N d : ℕ}
    (P : MvPolynomial (Fin N) (ZMod 2)) (hdeg : P.totalDegree ≤ d + 1)
    (u : Fin N → ZMod 2) :
    (shiftPoly P u + P).totalDegree ≤ d := by
  have hsub_eq : shiftPoly P u + P = shiftPoly P u - P := by
    rw [sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left (mvPoly_add_self P)]
  rw [hsub_eq]
  have hP : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := P.as_sum
  have hS : shiftPoly P u = ∑ m ∈ P.support, shiftPoly (MvPolynomial.monomial m (P.coeff m)) u := by
    conv_lhs => rw [hP]
    exact map_sum (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (u i))) _ _
  have hdiff : shiftPoly P u - P =
      ∑ m ∈ P.support, (shiftPoly (MvPolynomial.monomial m (P.coeff m)) u -
        MvPolynomial.monomial m (P.coeff m)) := by
    rw [Finset.sum_sub_distrib, ← hS, ← hP]
  rw [hdiff]
  refine totalDegree_finset_sum_le P.support _ d fun m hm => ?_
  have hmsum : m.sum (fun _ k => k) ≤ d + 1 := le_trans (MvPolynomial.le_totalDegree hm) hdeg
  have hdegm := (totalDegree_shiftPoly_monomial_sub u (m.sum (fun _ k => k)) m rfl (P.coeff m)).2
  omega

/-- The directional difference `diffPoly P u v` over `𝔽₂` reduces total degree by at least `1`. -/
theorem totalDegree_diffPoly {N d : ℕ}
    (P : MvPolynomial (Fin N) (ZMod 2)) (hdeg : P.totalDegree ≤ d + 1)
    (u v : Fin N → ZMod 2) :
    (diffPoly P u v).totalDegree ≤ d := by
  have hrewrite : diffPoly P u v = (shiftPoly P u + P) + (shiftPoly P v + P) := by
    unfold diffPoly
    calc shiftPoly P u + shiftPoly P v
        = shiftPoly P u + shiftPoly P v + 0 := (add_zero _).symm
      _ = shiftPoly P u + shiftPoly P v + (P + P) := by rw [mvPoly_add_self P]
      _ = (shiftPoly P u + P) + (shiftPoly P v + P) := by ring
  rw [hrewrite]
  exact le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le (totalDegree_shiftPoly_add_self P hdeg u) (totalDegree_shiftPoly_add_self P hdeg v))

end Cslib.GoldreichTalRigidity
