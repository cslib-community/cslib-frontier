/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.CoordinateOperators
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Holder
import CslibFrontier.Foundations.Data.Finset.Variance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Eldan–Gross sensitivity–influence inequality and Talagrand's sensitivity bounds

This module proves three sharp sensitivity–variance–influence inequalities on the discrete Boolean
hypercube `ι → Bool` for arbitrary finite decidable coordinate types `ι`, in terms of the existing
`Cslib.BitString` API (`signVal`, `derivative`, `influence`, `noiseOp`, `Finset.expect`):

1. **Pointwise quadratic noise-gradient tensorization** (`BitString.one_sub_noiseOp_sq_le`): for
   `-1 ≤ ρ ≤ 1` and `|f| ≤ 1`,
   `1 - (T_ρ f x)² ≤ T_ρ (√((1 - f²)² + 2 (1 - ρ²) ∑ᵢ (Dᵢ f)²)) x`.
   Averaging over the cube for `F x = signVal (f x)` gives the noise-semigroup variance-decay
   bound `Var[F] - Var[T_ρ F] ≤ √(2 (1 - ρ²)) 𝔼[√(sens_f)]`
   (`BitString.expect_sub_expect_sq_sub_noiseOp_le`), and at `ρ = 0` immediately yields
   **Talagrand's undirected sensitivity inequality** `Var[F] ≤ √2 𝔼[√(sens_f)]`
   (`BitString.expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity`)
   [Talagrand1993].
2. **Coordinate-exposure martingale hypercontractivity**
   (`BitString.expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow`): for `-1 ≤ ρ ≤ 1` and
   `F x = signVal (f x)`,
   `Var[T_ρ F] ≤ (∑ᵢ Infᵢ[F]²)^((1 - ρ²)/(1 + ρ²)) Var[F]^(2 ρ² / (1 + ρ²))`,
   proved by decomposing `F - 𝔼 F` into coordinate-exposure martingale differences and combining
   `(1 + ρ², 2)`-hypercontractivity (`BitString.lpNorm_two_noiseOp_le`) with `L¹`–`L²` log-convexity
   (`Fintype.expect_rpow_le_rpow_mul_rpow`) and finite Hölder's inequality.
3. **Talagrand's small-variance sensitivity inequality**
   (`BitString.talagrand_small_variance_sensitivity`) [Talagrand1993] and the **Eldan–Gross
   sensitivity–influence inequality** (`BitString.eldan_gross_sensitivity`) [EldanGross2022]: for
   every nonconstant Boolean function `f : (ι → Bool) → Bool` with sign version `F = (-1)^f`,
   - `(1 / (3 √3)) Var[F] √(log (e / Var[F])) ≤ 𝔼[√(sens_f)]`, and
   - `(1 / 16) Var[F] √(log (2 + e / ∑ᵢ Infᵢ[F]²)) ≤ 𝔼[√(sens_f)]`.

Note that `Var[F] = 4 Var_{0,1}(f)`, so the explicit constant `1 / 16` in the `±1`-valued form
corresponds to `1 / 4` in the `{0, 1}`-valued form. Unlike the continuous-time stochastic-calculus
proof of [EldanGross2022], the proof here is elementary and purely discrete, combining quadratic
noise-gradient tensorization with coordinate-exposure martingale hypercontractivity.

## Main results

* `Cslib.BitString.one_sub_noiseOp_sq_le`: pointwise quadratic noise-gradient inequality for
  bounded functions `|f| ≤ 1`.
* `Cslib.BitString.expect_sub_expect_sq_sub_noiseOp_le`: semigroup variance-decay bound in terms of
  expected square-root sensitivity.
* `Cslib.BitString.expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity`:
  Talagrand's undirected sensitivity inequality `Var[F] ≤ √2 𝔼[√(sens_f)]`.
* `Cslib.BitString.expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow`: coordinate-exposure
  martingale hypercontractivity for `Var[T_ρ F]`.
* `Cslib.BitString.talagrand_small_variance_sensitivity`: Talagrand's small-variance sensitivity
  bound.
* `Cslib.BitString.eldan_gross_sensitivity`: the Eldan–Gross sensitivity–influence inequality,
  resolving Talagrand's 1997 conjecture.

## References

* [R. Eldan and R. Gross, *Concentration on the Boolean hypercube via pathwise stochastic
  analysis*, Invent. Math. 230 (2022), 935–994; arXiv:1909.12067][EldanGross2022]
* [M. Talagrand, *Isoperimetry, logarithmic Sobolev inequalities on the discrete cube, and
  Margulis' graph connectivity theorem*][Talagrand1993]
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

/-! ### Pointwise quadratic noise-gradient tensorization and variance decay -/

section QuadraticTensorization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-point algebraic inequality underlying quadratic noise-gradient tensorization. -/
private theorem two_point_one_sub_sq_le {a b p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    1 - (p * a + q * b) ^ 2 ≤
      √((p * (1 - a ^ 2) + q * (1 - b ^ 2)) ^ 2 + 2 * p * q * (a - b) ^ 2) := by
  let μ : ℝ := p * a + q * b
  let v : ℝ := p * q * (a - b) ^ 2
  have hv : 0 ≤ v := mul_nonneg (mul_nonneg hp hq) (sq_nonneg _)
  have hid : p * (1 - a ^ 2) + q * (1 - b ^ 2) = (1 - μ ^ 2) - v := by
    have hq' : q = 1 - p := by linarith
    dsimp [μ, v]; rw [hq']; ring
  have hsq : (1 - μ ^ 2) ^ 2 ≤ ((1 - μ ^ 2) - v) ^ 2 + 2 * v := by
    nlinarith [sq_nonneg μ, sq_nonneg v, mul_nonneg (sq_nonneg μ) hv]
  rw [show 2 * p * q * (a - b) ^ 2 = 2 * v by dsimp [v]; ring, hid]
  exact (le_abs_self (1 - μ ^ 2)).trans
    ((Real.sqrt_sq_eq_abs (1 - μ ^ 2)).symm ▸ Real.sqrt_le_sqrt hsq)

/-- Monotonicity of `noiseOp ρ` for `|ρ| ≤ 1`. -/
private theorem noiseOp_mono {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) {f g : (ι → Bool) → ℝ}
    (hfg : ∀ x, f x ≤ g x) (x : ι → Bool) : noiseOp ρ f x ≤ noiseOp ρ g x :=
  bernoulliAverage_mono (by linarith) (by linarith) fun _ => hfg _

/-- Absolute value bound `|T_ρ f x| ≤ T_ρ |f| x` for `|ρ| ≤ 1`. -/
private theorem abs_noiseOp_le {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : |noiseOp ρ f x| ≤ noiseOp ρ (fun y => |f y|) x := by
  refine abs_le.mpr ⟨?_, noiseOp_mono hρ0 hρ1 (fun y => le_abs_self (f y)) x⟩
  have h := noiseOp_mono hρ0 hρ1 (fun y => neg_abs_le (f y)) x
  rw [show (fun y => -|f y|) = fun y => (-1 : ℝ) * |f y| by funext y; ring,
    noiseOp_const_mul] at h
  linarith

/-- Euclidean Minkowski inequality for the probability averaging operator `T_ρ` (`|ρ| ≤ 1`). -/
private theorem sqrt_sq_add_sq_noiseOp_le {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (u v : (ι → Bool) → ℝ) (x : ι → Bool) :
    √(noiseOp ρ u x ^ 2 + noiseOp ρ v x ^ 2) ≤ noiseOp ρ (fun y => √(u y ^ 2 + v y ^ 2)) x := by
  let w : (ι → Bool) → ℝ := bernoulliWeight ((1 - ρ) / 2)
  have hw : ∀ P, 0 ≤ w P := fun P =>
    prod_nonneg fun _ _ => by split_ifs <;> linarith
  let r : (ι → Bool) → ℝ := fun y => √(u y ^ 2 + v y ^ 2)
  have hr_nn : 0 ≤ ∑ P, w P * r (x + P) :=
    sum_nonneg fun P _ => mul_nonneg (hw P) (Real.sqrt_nonneg _)
  change √((∑ P, w P * u (x + P)) ^ 2 + (∑ P, w P * v (x + P)) ^ 2) ≤ ∑ P, w P * r (x + P)
  rw [← Real.sqrt_sq hr_nn]
  refine Real.sqrt_le_sqrt ?_
  have h1 : (∑ P, w P * u (x + P)) ^ 2 + (∑ P, w P * v (x + P)) ^ 2 =
      ∑ P, ∑ Q, (w P * w Q) * (u (x + P) * u (x + Q) + v (x + P) * v (x + Q)) := by
    simp_rw [sq, sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun P _ => sum_congr rfl fun Q _ => by ring
  have h2 : (∑ P, w P * r (x + P)) ^ 2 = ∑ P, ∑ Q, (w P * w Q) * (r (x + P) * r (x + Q)) := by
    simp_rw [sq, sum_mul, mul_sum]
    exact sum_congr rfl fun P _ => sum_congr rfl fun Q _ => by ring
  rw [h1, h2]
  refine sum_le_sum fun P _ => sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (hw P) (hw Q))
  have hsq : (u (x + P) * u (x + Q) + v (x + P) * v (x + Q)) ^ 2 ≤ (r (x + P) * r (x + Q)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (u (x + P) * v (x + Q) - v (x + P) * u (x + Q))]
  exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))

/-- Conditioning `noiseOp ρ` on the first coordinate of `Fin (n + 1)`. -/
private theorem noiseOp_cons {n : ℕ} (ρ : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) (b : Bool)
    (x : Fin n → Bool) :
    noiseOp ρ f (Fin.cons b x) =
      ((1 + ρ) / 2) * noiseOp ρ (fun y => f (Fin.cons b y)) x +
        ((1 - ρ) / 2) * noiseOp ρ (fun y => f (Fin.cons (!b) y)) x := by
  have hcons (c : Bool) (P : Fin n → Bool) :
      (Fin.cons b x : Fin (n + 1) → Bool) + (Fin.cons c P : Fin (n + 1) → Bool) =
        (Fin.cons (b + c) (x + P) : Fin (n + 1) → Bool) := by
    ext j; refine Fin.cases ?_ (fun k => ?_) j <;> simp
  unfold noiseOp
  rw [bernoulliAverage_cons]
  simp_rw [hcons, show (1 : ℝ) - (1 - ρ) / 2 = (1 + ρ) / 2 by ring]
  have hfalse : b + false = b := add_zero b
  have htrue : b + true = !b := by cases b <;> rfl
  simp only [hfalse, htrue]

/-- Derivative of a slice `y ↦ f (Fin.cons b y)` in coordinate `k` agrees with the derivative of
`f` in coordinate `k.succ`. -/
private theorem derivative_cons_succ {n : ℕ} (b : Bool) (f : (Fin (n + 1) → Bool) → ℝ) (k : Fin n)
    (y : Fin n → Bool) :
    derivative k (fun w => f (Fin.cons b w)) y = derivative k.succ f (Fin.cons b y) := by
  have hupd (c : Bool) : (Fin.cons b (Function.update y k c) : Fin (n + 1) → Bool) =
      Function.update (Fin.cons b y : Fin (n + 1) → Bool) k.succ c := by
    ext j
    refine Fin.cases ?_ (fun m => ?_) j
    · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
    · by_cases hmk : m = k
      · subst hmk; simp
      · simp [hmk, Fin.succ_inj]
  simp only [derivative, hupd]

/-- Absolute difference between the two head-bit slices is twice the head-bit derivative. -/
private theorem abs_sub_cons_not_eq_two_mul_abs_derivative {n : ℕ} (b c : Bool)
    (f : (Fin (n + 1) → Bool) → ℝ) (y : Fin n → Bool) :
    |f (Fin.cons b y) - f (Fin.cons (!b) y)| = 2 * |derivative 0 f (Fin.cons c y)| := by
  have hupd (d : Bool) :
      Function.update (Fin.cons c y : Fin (n + 1) → Bool) 0 d =
        (Fin.cons d y : Fin (n + 1) → Bool) := by
    ext j; refine Fin.cases ?_ (fun k => ?_) j <;> simp
  rw [derivative, hupd false, hupd true, abs_div, abs_two]
  cases b
  · simp only [Bool.not_false]; ring
  · simp only [Bool.not_true, abs_sub_comm]; ring

/-- Elementary square-root rescaling `√((1 - ρ²) / 2) * 2 = √(2 * (1 - ρ²))` for `|ρ| ≤ 1`. -/
private theorem sqrt_one_sub_sq_div_two_mul_two {ρ : ℝ} (h : 0 ≤ 1 - ρ ^ 2) :
    √((1 - ρ ^ 2) / 2) * 2 = √(2 * (1 - ρ ^ 2)) := by
  have hsq4 : (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
  conv_lhs => arg 2; rw [hsq4]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Pointwise quadratic noise-gradient inequality on `Fin n`, proved by induction on `n`. -/
private theorem one_sub_noiseOp_sq_le_fin {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, (∀ x, |f x| ≤ 1) → ∀ x : Fin n → Bool,
      1 - noiseOp ρ f x ^ 2 ≤
        noiseOp ρ (fun y => √((1 - f y ^ 2) ^ 2 +
          2 * (1 - ρ ^ 2) * ∑ i : Fin n, derivative i f y ^ 2)) x
  | 0, f, hf, x => by
    have hfx2 : f x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf x)
    simp only [noiseOp_of_isEmpty, Finset.univ_eq_empty, sum_empty, mul_zero, add_zero,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr hfx2), le_rfl]
  | n + 1, f, hf, x => by
    set b : Bool := x 0
    set x' : Fin n → Bool := fun k => x k.succ
    have hx_eq : x = Fin.cons b x' :=
      funext fun j => Fin.cases (by simp [b]) (fun k => by simp [x']) j
    let p : ℝ := (1 + ρ) / 2
    let q : ℝ := (1 - ρ) / 2
    have hp : 0 ≤ p := by dsimp [p]; linarith
    have hq : 0 ≤ q := by dsimp [q]; linarith
    set f₀ : (Fin n → Bool) → ℝ := fun y => f (Fin.cons b y)
    set f₁ : (Fin n → Bool) → ℝ := fun y => f (Fin.cons (!b) y)
    set a : ℝ := noiseOp ρ f₀ x'
    set c : ℝ := noiseOp ρ f₁ x'
    have hbd (d : Bool) : noiseOp ρ (fun y => f (Fin.cons d y)) x' ^ 2 ≤ 1 := by
      have habs : |noiseOp ρ (fun y => f (Fin.cons d y)) x'| ≤ 1 :=
        (abs_noiseOp_le hρ0 hρ1 _ x').trans
          ((noiseOp_mono hρ0 hρ1 (fun y => hf (Fin.cons d y)) x').trans_eq (noiseOp_const ρ 1 x'))
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) habs
    have hstep : 1 - noiseOp ρ f x ^ 2 ≤
        √((p * (1 - a ^ 2) + q * (1 - c ^ 2)) ^ 2 + 2 * p * q * (a - c) ^ 2) := by
      rw [hx_eq, noiseOp_cons]; exact two_point_one_sub_sq_le hp hq (by ring)
    set U : (Fin (n + 1) → Bool) → ℝ := fun y =>
      √((1 - f y ^ 2) ^ 2 + 2 * (1 - ρ ^ 2) * ∑ k : Fin n, derivative k.succ f y ^ 2)
    set V : (Fin (n + 1) → Bool) → ℝ := fun y => √(2 * (1 - ρ ^ 2)) * |derivative 0 f y|
    have hih (d : Bool) : 1 - noiseOp ρ (fun y => f (Fin.cons d y)) x' ^ 2 ≤
        noiseOp ρ (fun y => U (Fin.cons d y)) x' := by
      simpa only [U, derivative_cons_succ] using
        one_sub_noiseOp_sq_le_fin hρ0 hρ1 (fun y => hf (Fin.cons d y)) x'
    have hU_le : p * (1 - a ^ 2) + q * (1 - c ^ 2) ≤ noiseOp ρ U x := by
      rw [hx_eq, noiseOp_cons]
      exact add_le_add (mul_le_mul_of_nonneg_left (hih b) hp)
        (mul_le_mul_of_nonneg_left (hih (!b)) hq)
    have hac_le : |a - c| ≤ noiseOp ρ (fun y => 2 * |derivative 0 f y|) x := by
      rw [show a - c = noiseOp ρ (fun y => f₀ y - f₁ y) x' from (noiseOp_sub ρ f₀ f₁ x').symm]
      refine (abs_noiseOp_le hρ0 hρ1 _ x').trans ?_
      rw [hx_eq, noiseOp_cons]
      have hfl (d : Bool) :
          (fun y => 2 * |derivative 0 f (Fin.cons d y)|) = fun y => |f₀ y - f₁ y| :=
        funext fun y => (abs_sub_cons_not_eq_two_mul_abs_derivative b d f y).symm
      rw [hfl b, hfl (!b)]; linarith
    have h1mρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    have hV_sq : 2 * p * q * (a - c) ^ 2 ≤ noiseOp ρ V x ^ 2 := by
      have h2pq : 2 * p * q * (a - c) ^ 2 = (√((1 - ρ ^ 2) / 2) * |a - c|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring
      have hV_eq : noiseOp ρ V x =
          √((1 - ρ ^ 2) / 2) * noiseOp ρ (fun y => 2 * |derivative 0 f y|) x := by
        have hV_pt : V = fun y => √((1 - ρ ^ 2) / 2) * (2 * |derivative 0 f y|) :=
          funext fun y => by
            dsimp [V]
            rw [← sqrt_one_sub_sq_div_two_mul_two h1mρ2, mul_assoc]
        rw [hV_pt, noiseOp_const_mul]
      rw [h2pq, hV_eq]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hac_le (Real.sqrt_nonneg _)) 2
    have hcomb := Real.sqrt_le_sqrt
      (add_le_add (pow_le_pow_left₀ (by nlinarith [hbd b, hbd (!b)]) hU_le 2) hV_sq)
    refine (hstep.trans hcomb).trans ((sqrt_sq_add_sq_noiseOp_le hρ0 hρ1 U V x).trans_eq ?_)
    refine congrFun (congrArg (noiseOp ρ) (funext fun y => congrArg Real.sqrt ?_)) x
    have hU2 : U y ^ 2 =
        (1 - f y ^ 2) ^ 2 + 2 * (1 - ρ ^ 2) * ∑ k : Fin n, derivative k.succ f y ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _)
        (mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)))
    have hV2 : V y ^ 2 = 2 * (1 - ρ ^ 2) * derivative 0 f y ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), sq_abs]
    rw [hU2, hV2, Fin.sum_univ_succ]; ring

/-- **Pointwise quadratic noise-gradient inequality**: for every finite decidable coordinate type
`ι`, correlation `-1 ≤ ρ ≤ 1`, bounded function `|f| ≤ 1`, and input `x`,
`1 - (T_ρ f x)² ≤ T_ρ (√((1 - f²)² + 2 (1 - ρ²) ∑ᵢ (Dᵢ f)²)) x`. -/
theorem one_sub_noiseOp_sq_le {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (x : ι → Bool) :
    1 - noiseOp ρ f x ^ 2 ≤
      noiseOp ρ (fun y => √((1 - f y ^ 2) ^ 2 +
        2 * (1 - ρ ^ 2) * ∑ i : ι, derivative i f y ^ 2)) x := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let g : (Fin (Fintype.card ι) → Bool) → ℝ := fun z => f fun j => z (e.symm j)
  let x' : Fin (Fintype.card ι) → Bool := fun k => x (e k)
  have hx' : (fun j => x' (e.symm j)) = x := funext fun j => by simp [x']
  have hfin := one_sub_noiseOp_sq_le_fin hρ0 hρ1 (f := g) (fun _ => hf _) x'
  have hlhs : noiseOp ρ g x' = noiseOp ρ f x := by
    rw [noiseOp_comp_arrowCongr e, hx']
  have hsum : ∀ z : Fin (Fintype.card ι) → Bool,
      (∑ k : Fin (Fintype.card ι), derivative k g z ^ 2) =
        ∑ i : ι, derivative i f (fun j => z (e.symm j)) ^ 2 := fun z => by
    simp_rw [g, derivative_comp_arrowCongr e]
    exact e.sum_comp (fun i => derivative i f (fun j => z (e.symm j)) ^ 2)
  have hrhs : noiseOp ρ (fun z => √((1 - g z ^ 2) ^ 2 +
        2 * (1 - ρ ^ 2) * ∑ k : Fin (Fintype.card ι), derivative k g z ^ 2)) x' =
      noiseOp ρ (fun y => √((1 - f y ^ 2) ^ 2 +
        2 * (1 - ρ ^ 2) * ∑ i : ι, derivative i f y ^ 2)) x := by
    simp_rw [hsum, g]
    rw [noiseOp_comp_arrowCongr e ρ (fun y => √((1 - f y ^ 2) ^ 2 +
      2 * (1 - ρ ^ 2) * ∑ i : ι, derivative i f y ^ 2)) x', hx']
  rwa [hlhs, hrhs] at hfin

/-- The noise operator preserves expectations: `𝔼 (T_ρ f) = 𝔼 f`. -/
private theorem expect_noiseOp (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    𝔼 x, noiseOp ρ f x = 𝔼 x, f x := by
  rw [← fourierCoeff_empty, fourierCoeff_noiseOp, card_empty, pow_zero, one_mul,
    fourierCoeff_empty]

/-- **Noise-semigroup variance-decay inequality**: for `-1 ≤ ρ ≤ 1` and a Boolean function
`f : (ι → Bool) → Bool` read as signs `F = (-1)^f`,
`Var[F] - Var[T_ρ F] ≤ √(2 (1 - ρ²)) 𝔼[√(sens_f)]`. -/
theorem expect_sub_expect_sq_sub_noiseOp_le {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (ι → Bool) → Bool) :
    (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) -
        (𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
          𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2) ≤
      √(2 * (1 - ρ ^ 2)) * 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
  let F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hF_abs : ∀ x, |F x| ≤ 1 := fun x => by simp [F, abs_signVal]
  have hF_sq : ∀ x, F x ^ 2 = 1 := fun x => by rw [sq, signVal_mul_self]
  have hdiff : (𝔼 x, (F x - 𝔼 y, F y) ^ 2) -
      (𝔼 x, (noiseOp ρ F x - 𝔼 y, noiseOp ρ F y) ^ 2) =
      𝔼 x, (1 - noiseOp ρ F x ^ 2) := by
    rw [expect_sub_expect_sq_signVal, Fintype.expect_sub_expect_sq, expect_noiseOp,
      expect_sub_distrib, Fintype.expect_const]
    ring
  rw [hdiff]
  have havg := expect_le_expect (s := univ) fun x _ => one_sub_noiseOp_sq_le hρ0 hρ1 hF_abs x
  rw [expect_noiseOp] at havg
  refine havg.trans_eq ?_
  have hpt (y : ι → Bool) :
      √((1 - F y ^ 2) ^ 2 + 2 * (1 - ρ ^ 2) * ∑ i : ι, derivative i F y ^ 2) =
        √(2 * (1 - ρ ^ 2)) * √(#{i | f (Function.update y i (!y i)) ≠ f y} : ℝ) := by
    have hgrad : (∑ i : ι, derivative i F y ^ 2) =
        (#{i | f (Function.update y i (!y i)) ≠ f y} : ℝ) :=
      sum_gradient_signVal_sq f y
    rw [hF_sq y, sub_self, zero_pow two_ne_zero, zero_add, hgrad,
      Real.sqrt_mul (by nlinarith : 0 ≤ 2 * (1 - ρ ^ 2))]
  simp_rw [hpt, ← mul_expect]

/-- **Talagrand's undirected sensitivity inequality** [Talagrand1993]: for every Boolean function
`f : (ι → Bool) → Bool` read as signs `F = (-1)^f`,
`Var[F] ≤ √2 𝔼[√(sens_f)]`. -/
theorem expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity
    (f : (ι → Bool) → Bool) :
    𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 ≤
      √2 * 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
  have h0 := expect_sub_expect_sq_sub_noiseOp_le (ρ := 0) (by norm_num) zero_le_one f
  have hzero : 𝔼 x, (noiseOp 0 (fun z => signVal (f z)) x -
      𝔼 y, noiseOp 0 (fun z => signVal (f z)) y) ^ 2 = 0 := by
    simp [noiseOp_zero]
  rw [hzero, sub_zero, zero_pow two_ne_zero, sub_zero, mul_one] at h0
  exact h0

end QuadraticTensorization

/-! ### Coordinate-exposure martingale hypercontractivity -/

section MartingaleHypercontractivity

/-- `L^1`–`L^2` log-convexity interpolation for `lpNorm r u ^ 2` when `1 < r < 2`. -/
private theorem lpNorm_sq_le_one_two_interp {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) (u : (ι → Bool) → ℝ) :
    lpNorm r u ^ 2 ≤
      lpNorm 1 u ^ (2 * (2 - r) / r) * (𝔼 x, u x ^ 2) ^ ((r - 1) * (2 / r)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hlog := Fintype.expect_rpow_le_rpow_mul_rpow (f := fun x => |u x|) (fun _ => abs_nonneg _)
    (θ := 2 - r) (p := 1) (q := 2) (by linarith) (by linarith) zero_le_one zero_le_two
  have hexp : (2 - r) * 1 + (1 - (2 - r)) * 2 = r := by ring
  have h1m : 1 - (2 - r) = r - 1 := by ring
  have hsq_abs : (fun x => |u x| ^ (2 : ℝ)) = fun x => u x ^ 2 :=
    funext fun x => by rw [Real.rpow_two, sq_abs]
  rw [hexp, h1m, hsq_abs] at hlog
  simp_rw [Real.rpow_one] at hlog
  have hpow := Real.rpow_le_rpow (expect_abs_rpow_nonneg r u) hlog (by positivity : 0 ≤ 2 / r)
  have hlhs : lpNorm r u ^ 2 = (𝔼 x, |u x| ^ r) ^ (2 / r) := by
    rw [lpNorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (expect_abs_rpow_nonneg r u)]
    congr 1; ring
  rw [hlhs]
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (expect_nonneg fun _ _ => abs_nonneg _) _)
      (Real.rpow_nonneg (expect_nonneg fun _ _ => sq_nonneg _) _),
    ← Real.rpow_mul (expect_nonneg fun _ _ => abs_nonneg _),
    ← Real.rpow_mul (expect_nonneg fun _ _ => sq_nonneg _), lpNorm_one]
  congr 2; ring

/-- Finite Hölder inequality in convex form `∑ a_i^θ b_i^(1 - θ) ≤ (∑ a_i)^θ (∑ b_i)^(1 - θ)`. -/
private theorem sum_rpow_mul_rpow_le {α : Type*} (s : Finset α) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {a b : α → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, a i ^ θ * b i ^ (1 - θ)) ≤ (∑ i ∈ s, a i) ^ θ * (∑ i ∈ s, b i) ^ (1 - θ) := by
  have hθ' : 0 < 1 - θ := sub_pos.mpr hθ1
  have hpq : θ⁻¹.HolderConjugate (1 - θ)⁻¹ :=
    ⟨by rw [inv_inv, inv_inv]; ring, inv_pos.mpr hθ0, inv_pos.mpr hθ'⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := fun i => a i ^ θ)
    (g := fun i => b i ^ (1 - θ)) hpq (fun i hi => Real.rpow_nonneg (ha i hi) _)
    (fun i hi => Real.rpow_nonneg (hb i hi) _)
  refine h.trans_eq ?_
  simp only [one_div, inv_inv]
  congr 2
  · exact sum_congr rfl fun i hi => by
      rw [← Real.rpow_mul (ha i hi), mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
  · exact sum_congr rfl fun i hi => by
      rw [← Real.rpow_mul (hb i hi), mul_inv_cancel₀ hθ'.ne', Real.rpow_one]

private theorem lpNorm_one_coordExpect_le {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    lpNorm 1 (coordExpect i f) ≤ lpNorm 1 f := by
  rw [lpNorm_one, lpNorm_one, ← expect_coordExpect i (fun x => |f x|)]
  refine expect_le_expect fun x _ => ?_
  rw [coordExpect, coordExpect, abs_div, abs_two]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two

/-- Fourier projection of `f` onto subsets supported on `{j : Fin n | k ≤ j.val}`. -/
private noncomputable def suffixProj {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  ∑ S : Finset (Fin n), (if ∀ j ∈ S, k ≤ j.val then fourierCoeff f S else 0) * chi ℝ S x

private theorem fourierCoeff_suffixProj {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (suffixProj k f) S = if ∀ j ∈ S, k ≤ j.val then fourierCoeff f S else 0 :=
  fourierCoeff_sum_mul_chi _ S

private theorem suffixProj_zero {n : ℕ} (f : (Fin n → Bool) → ℝ) : suffixProj 0 f = f := by
  funext x
  simp only [suffixProj, Nat.zero_le, implies_true, ↓reduceIte, sum_fourierCoeff_mul_chi]

private theorem suffixProj_self {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    suffixProj n f = fun _ => 𝔼 y, f y := by
  funext x
  rw [suffixProj, sum_eq_single ∅]
  · simp [fourierCoeff_empty]
  · intro S _ hS
    obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.mp hS
    have hnot : ¬ ∀ m ∈ S, n ≤ m.val := fun h => not_le_of_gt j.isLt (h j hj)
    simp [hnot]
  · simp

private theorem coordExpect_suffixProj {n k : ℕ} (hk : k < n) (f : (Fin n → Bool) → ℝ) :
    coordExpect ⟨k, hk⟩ (suffixProj k f) = suffixProj (k + 1) f := by
  refine fourierCoeff_injective (funext fun S => ?_)
  rw [fourierCoeff_coordExpect, fourierCoeff_suffixProj, fourierCoeff_suffixProj]
  by_cases hmem : (⟨k, hk⟩ : Fin n) ∈ S
  · have hnot : ¬ ∀ j ∈ S, k + 1 ≤ j.val := fun h => by
      have hlt : k + 1 ≤ k := h ⟨k, hk⟩ hmem
      omega
    rw [ite_eq_left hmem, ite_eq_right hnot]
  · have hiff : (∀ j ∈ S, k ≤ j.val) ↔ (∀ j ∈ S, k + 1 ≤ j.val) := by
      refine ⟨fun h j hj => ?_, fun h j hj => Nat.le_of_succ_le (h j hj)⟩
      have hge := h j hj
      have hne : j.val ≠ k := fun heq => hmem ((show j = ⟨k, hk⟩ from Fin.ext heq) ▸ hj)
      omega
    rw [ite_eq_right hmem, if_congr hiff rfl rfl]

private theorem lpNorm_one_suffixProj_le {n : ℕ} :
    ∀ (k : ℕ), k ≤ n → ∀ (f : (Fin n → Bool) → ℝ), lpNorm 1 (suffixProj k f) ≤ lpNorm 1 f
  | 0, _, f => by rw [suffixProj_zero]
  | k + 1, hk, f => by
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    rw [← coordExpect_suffixProj hk_lt]
    exact (lpNorm_one_coordExpect_le ⟨k, hk_lt⟩ _).trans (lpNorm_one_suffixProj_le k hk_lt.le f)

private theorem noiseOp_suffixProj {n : ℕ} (ρ : ℝ) (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    noiseOp ρ (suffixProj k f) = suffixProj k (noiseOp ρ f) := by
  refine fourierCoeff_injective (funext fun S => ?_)
  simp only [fourierCoeff_noiseOp, fourierCoeff_suffixProj]
  split_ifs <;> ring

private theorem suffixProj_diff_eq {n : ℕ} (j : Fin n) (f : (Fin n → Bool) → ℝ) :
    (fun x => suffixProj j.val f x - suffixProj (j.val + 1) f x) =
      suffixProj j.val (coordLaplacian j f) := by
  refine fourierCoeff_injective (funext fun S => ?_)
  rw [fourierCoeff_sub, fourierCoeff_suffixProj, fourierCoeff_suffixProj, fourierCoeff_suffixProj,
    fourierCoeff_coordLaplacian]
  by_cases h1 : ∀ m ∈ S, j.val ≤ m.val
  · by_cases hmem : j ∈ S
    · have h2 : ¬ ∀ m ∈ S, j.val + 1 ≤ m.val := fun h => by have := h j hmem; omega
      simp_rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left hmem, sub_zero]
    · have h2 : ∀ m ∈ S, j.val + 1 ≤ m.val := fun m hm => by
        have hge := h1 m hm
        have hne : m.val ≠ j.val := fun heq => hmem (Fin.ext heq ▸ hm)
        omega
      simp_rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right hmem, sub_self]
  · have h2 : ¬ ∀ m ∈ S, j.val + 1 ≤ m.val := fun h => h1 fun m hm => Nat.le_of_succ_le (h m hm)
    simp_rw [ite_eq_right h1, ite_eq_right h2, sub_self]

private theorem sum_expect_suffixProj_diff_sq {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    (∑ j : Fin n, 𝔼 x, (suffixProj j.val h x - suffixProj (j.val + 1) h x) ^ 2) =
      𝔼 x, (h x - 𝔼 y, h y) ^ 2 := by
  let φ : ℕ → ℝ := fun k => 𝔼 x, suffixProj k h x ^ 2
  have hstep (k : ℕ) :
      𝔼 x, (suffixProj k h x - suffixProj (k + 1) h x) ^ 2 = φ k - φ (k + 1) := by
    dsimp [φ]
    simp only [expect_sq_eq_sum_fourierCoeff_sq, fourierCoeff_sub, fourierCoeff_suffixProj,
      ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases h1 : ∀ m ∈ S, k ≤ m.val
    · by_cases h2 : ∀ m ∈ S, k + 1 ≤ m.val
      · simp_rw [ite_eq_left h1, ite_eq_left h2, sub_self, zero_pow two_ne_zero]
      · simp_rw [ite_eq_left h1, ite_eq_right h2, sub_zero, zero_pow two_ne_zero, sub_zero]
    · have h2 : ¬ ∀ m ∈ S, k + 1 ≤ m.val := fun hh => h1 fun m hm => Nat.le_of_succ_le (hh m hm)
      simp_rw [ite_eq_right h1, ite_eq_right h2, sub_self, zero_pow two_ne_zero]
  have hfin : (∑ j : Fin n, 𝔼 x, (suffixProj j.val h x - suffixProj (j.val + 1) h x) ^ 2) =
      ∑ k ∈ range n, (φ k - φ (k + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => hstep j.val
  rw [hfin, sum_range_sub' φ n]
  have h0 : φ 0 = 𝔼 x, h x ^ 2 := by simp [φ, suffixProj_zero]
  have hn : φ n = (𝔼 y, h y) ^ 2 := by simp [φ, suffixProj_self]
  rw [h0, hn, Fintype.expect_sub_expect_sq]

/-- Coordinate-exposure martingale hypercontractivity on `Fin n` (`0 < ρ < 1`). -/
private theorem expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow_fin {n : ℕ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (f : (Fin n → Bool) → Bool) :
    𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
        𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2 ≤
      (∑ i : Fin n, influence i (fun z => signVal (f z)) ^ 2) ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2)) *
        (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) ^ (2 * ρ ^ 2 / (1 + ρ ^ 2)) := by
  let F : (Fin n → Bool) → ℝ := fun x => signVal (f x)
  let r : ℝ := 1 + ρ ^ 2
  let θ : ℝ := (1 - ρ ^ 2) / (1 + ρ ^ 2)
  have hr1 : 1 < r := by dsimp [r]; nlinarith
  have hr2 : r < 2 := by dsimp [r]; nlinarith
  have hθ0 : 0 < θ := div_pos (by nlinarith) (by positivity)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have h1mθ : 1 - θ = 2 * ρ ^ 2 / (1 + ρ ^ 2) := by dsimp [θ]; field_simp; ring
  let d : Fin n → (Fin n → Bool) → ℝ := fun j x =>
    suffixProj j.val F x - suffixProj (j.val + 1) F x
  have hvar_noise : 𝔼 x, (noiseOp ρ F x - 𝔼 y, noiseOp ρ F y) ^ 2 =
      ∑ j : Fin n, lpNorm 2 (noiseOp ρ (d j)) ^ 2 := by
    rw [← sum_expect_suffixProj_diff_sq (noiseOp ρ F)]
    refine sum_congr rfl fun j _ => ?_
    rw [lpNorm_two_sq]
    exact expect_congr rfl fun x _ => by
      dsimp [d]; rw [noiseOp_sub, noiseOp_suffixProj, noiseOp_suffixProj]
  have hd_l1 (j : Fin n) : lpNorm 1 (d j) ≤ influence j F := by
    rw [show d j = suffixProj j.val (coordLaplacian j F) from suffixProj_diff_eq j F]
    refine (lpNorm_one_suffixProj_le j.val j.isLt.le _).trans_eq ?_
    rw [lpNorm_one, influence]
    refine expect_congr rfl fun x _ => ?_
    rw [coordLaplacian_eq_chi_mul_derivative, abs_mul, chi_singleton, abs_signVal, one_mul,
      ← sq_derivative_signVal f j x]
  have hterm (j : Fin n) : lpNorm 2 (noiseOp ρ (d j)) ^ 2 ≤
      (influence j F ^ 2) ^ θ * (𝔼 x, d j x ^ 2) ^ (1 - θ) := by
    have hbon : lpNorm 2 (noiseOp ρ (d j)) ≤ lpNorm r (d j) :=
      lpNorm_two_noiseOp_le hr1.le hr2.le hρ0.le
        (by dsimp [r]; rw [add_sub_cancel_left, Real.sqrt_sq hρ0.le]) (d j)
    have hsq := (pow_le_pow_left₀ (lpNorm_nonneg 2 _) hbon 2).trans
      (lpNorm_sq_le_one_two_interp hr1 hr2 (d j))
    have hexp1 : 2 * (2 - r) / r = 2 * θ := by dsimp [r, θ]; ring
    have hexp2 : (r - 1) * (2 / r) = 1 - θ := by rw [h1mθ]; dsimp [r]; ring
    rw [hexp1, hexp2] at hsq
    refine hsq.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (expect_nonneg fun _ _ =>
      sq_nonneg _) _))
    rw [← Real.rpow_natCast (influence j F) 2, ← Real.rpow_mul (influence_nonneg j F),
      Nat.cast_ofNat]
    exact Real.rpow_le_rpow (lpNorm_nonneg 1 _) (hd_l1 j) (by positivity)
  rw [hvar_noise, ← h1mθ]
  calc ∑ j : Fin n, lpNorm 2 (noiseOp ρ (d j)) ^ 2
      ≤ ∑ j : Fin n, (influence j F ^ 2) ^ θ * (𝔼 x, d j x ^ 2) ^ (1 - θ) :=
        sum_le_sum fun j _ => hterm j
    _ ≤ (∑ j : Fin n, influence j F ^ 2) ^ θ * (∑ j : Fin n, 𝔼 x, d j x ^ 2) ^ (1 - θ) :=
        sum_rpow_mul_rpow_le univ hθ0 hθ1 (fun _ _ => sq_nonneg _)
          (fun _ _ => expect_nonneg fun _ _ => sq_nonneg _)
    _ = (∑ j : Fin n, influence j F ^ 2) ^ θ * (𝔼 x, (F x - 𝔼 y, F y) ^ 2) ^ (1 - θ) := by
        rw [sum_expect_suffixProj_diff_sq F]

/-- **Coordinate-exposure martingale hypercontractivity**: for every finite decidable coordinate
type `ι`, `-1 ≤ ρ ≤ 1`, and Boolean function `f : (ι → Bool) → Bool` with sign version `F = (-1)^f`,
`Var[T_ρ F] ≤ (∑ᵢ Infᵢ[F]²)^((1 - ρ²)/(1 + ρ²)) Var[F]^(2 ρ² / (1 + ρ²))`. -/
theorem expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (ι → Bool) → Bool) :
    𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
        𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2 ≤
      (∑ i : ι, influence i (fun z => signVal (f z)) ^ 2) ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2)) *
        (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) ^ (2 * ρ ^ 2 / (1 + ρ ^ 2)) := by
  rcases eq_or_ne ρ 0 with rfl | hρne0
  · simp only [noiseOp_zero, sub_self, zero_pow two_ne_zero, Fintype.expect_const]
    exact mul_nonneg (Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _)
      (Real.rpow_nonneg (expect_nonneg fun _ _ => sq_nonneg _) _)
  rcases eq_or_lt_of_le (abs_le.mpr ⟨hρ0, hρ1⟩) with habs1 | habs_lt1
  · rw [← sq_abs ρ, habs1, one_pow, sub_self, zero_div, Real.rpow_zero, one_mul,
      show (2 : ℝ) * 1 / (1 + 1) = 1 by norm_num, Real.rpow_one]
    exact expect_sub_expect_sq_noiseOp_le (abs_le.mpr ⟨hρ0, hρ1⟩) _
  have hvar_abs :
      (𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
          𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2) =
        𝔼 x, (noiseOp |ρ| (fun z => signVal (f z)) x -
          𝔼 y, noiseOp |ρ| (fun z => signVal (f z)) y) ^ 2 := by
    rw [Fintype.expect_sub_expect_sq, Fintype.expect_sub_expect_sq, expect_noiseOp, expect_noiseOp,
      expect_sq_eq_sum_fourierCoeff_sq, expect_sq_eq_sum_fourierCoeff_sq]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_noiseOp, fourierCoeff_noiseOp, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (#S) 2, pow_mul, pow_mul, sq_abs]
  rw [hvar_abs, ← sq_abs ρ]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let g : (Fin (Fintype.card ι) → Bool) → Bool := fun z => f fun j => z (e.symm j)
  have hfin := expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow_fin
    (abs_pos.mpr hρne0) habs_lt1 g
  have hmean : (𝔼 y, signVal (g y)) = 𝔼 y, signVal (f y) :=
    Fintype.expect_comp_arrowCongr e (fun y => signVal (f y))
  have hvar : (𝔼 x, (signVal (g x) - 𝔼 y, signVal (g y)) ^ 2) =
      𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 := by
    rw [hmean]
    exact Fintype.expect_comp_arrowCongr e (fun y => (signVal (f y) - 𝔼 z, signVal (f z)) ^ 2)
  have hnoise_var : (𝔼 x, (noiseOp |ρ| (fun z => signVal (g z)) x -
        𝔼 y, noiseOp |ρ| (fun z => signVal (g z)) y) ^ 2) =
      𝔼 x, (noiseOp |ρ| (fun z => signVal (f z)) x -
        𝔼 y, noiseOp |ρ| (fun z => signVal (f z)) y) ^ 2 := by
    rw [expect_noiseOp, expect_noiseOp, hmean]
    have hpt (z : Fin (Fintype.card ι) → Bool) :
        noiseOp |ρ| (fun w => signVal (g w)) z =
          noiseOp |ρ| (fun w => signVal (f w)) (fun j => z (e.symm j)) :=
      noiseOp_comp_arrowCongr e |ρ| (fun w => signVal (f w)) z
    simp_rw [hpt]
    exact Fintype.expect_comp_arrowCongr e
      (fun y => (noiseOp |ρ| (fun z => signVal (f z)) y - 𝔼 z, signVal (f z)) ^ 2)
  have hinf : (∑ k : Fin (Fintype.card ι), influence k (fun z => signVal (g z)) ^ 2) =
      ∑ i : ι, influence i (fun z => signVal (f z)) ^ 2 := by
    have hk (k : Fin (Fintype.card ι)) :
        influence k (fun z => signVal (g z)) = influence (e k) (fun z => signVal (f z)) :=
      influence_comp_arrowCongr e k (fun z => signVal (f z))
    simp_rw [hk]
    exact e.sum_comp (fun i => influence i (fun z => signVal (f z)) ^ 2)
  rwa [hvar, hnoise_var, hinf] at hfin

end MartingaleHypercontractivity

/-! ### Talagrand's small-variance bound and the Eldan–Gross sensitivity–influence inequality -/

section EldanGross

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a `±1`-valued function `F = (-1)^f`, `‖F - 𝔼 F‖₁ = Var[F]`. -/
private theorem lpNorm_one_sub_expect_signVal (f : (ι → Bool) → Bool) :
    lpNorm 1 (fun x => signVal (f x) - 𝔼 y, signVal (f y)) =
      𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 := by
  let μ : ℝ := 𝔼 y, signVal (f y)
  have hlo : -1 ≤ μ := by
    calc (-1 : ℝ) = 𝔼 _ : ι → Bool, (-1 : ℝ) := (Fintype.expect_const _).symm
      _ ≤ 𝔼 y, signVal (f y) := expect_le_expect fun y _ => by cases f y <;> norm_num [signVal]
  have hhi : μ ≤ 1 := by
    calc 𝔼 y, signVal (f y) ≤ 𝔼 _ : ι → Bool, (1 : ℝ) :=
          expect_le_expect fun y _ => by cases f y <;> norm_num [signVal]
      _ = 1 := Fintype.expect_const _
  have hpt (x : ι → Bool) : |signVal (f x) - μ| = 1 - μ * signVal (f x) := by
    cases f x
    · rw [signVal_false, mul_one, abs_of_nonneg (by linarith)]
    · rw [signVal_true, mul_neg_one, sub_neg_eq_add, abs_of_nonpos (by linarith)]; ring
  rw [lpNorm_one, expect_sub_expect_sq_signVal]
  calc 𝔼 x, |signVal (f x) - μ| = 𝔼 x, (1 - μ * signVal (f x)) :=
        expect_congr rfl fun x _ => hpt x
    _ = 1 - μ ^ 2 := by
        rw [expect_sub_distrib, Fintype.expect_const, ← mul_expect]
        dsimp [μ]; ring

/-- Hypercontractive variance contraction `Var[T_ρ F] ≤ Var[F]^(1 + (1 - ρ²)/(1 + ρ²))`. -/
private theorem expect_sub_expect_sq_noiseOp_le_rpow {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (f : (ι → Bool) → Bool) :
    𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
        𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2 ≤
      (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) ^ (1 + (1 - ρ ^ 2) / (1 + ρ ^ 2)) := by
  let F : (ι → Bool) → ℝ := fun x => signVal (f x)
  let u : (ι → Bool) → ℝ := fun x => F x - 𝔼 y, F y
  let r : ℝ := 1 + ρ ^ 2
  have hr1 : 1 < r := by dsimp [r]; nlinarith
  have hr2 : r < 2 := by dsimp [r]; nlinarith
  have hvar_eq : 𝔼 x, (noiseOp ρ F x - 𝔼 y, noiseOp ρ F y) ^ 2 = lpNorm 2 (noiseOp ρ u) ^ 2 := by
    rw [lpNorm_two_sq, expect_noiseOp]
    exact expect_congr rfl fun x _ => by dsimp [u]; rw [noiseOp_sub, noiseOp_const]
  have hbon : lpNorm 2 (noiseOp ρ u) ≤ lpNorm r u :=
    lpNorm_two_noiseOp_le hr1.le hr2.le hρ0.le
      (by dsimp [r]; rw [add_sub_cancel_left, Real.sqrt_sq hρ0.le]) u
  have hsq := (pow_le_pow_left₀ (lpNorm_nonneg 2 _) hbon 2).trans
    (lpNorm_sq_le_one_two_interp hr1 hr2 u)
  rw [hvar_eq]
  refine hsq.trans_eq ?_
  have hu1 : lpNorm 1 u = 𝔼 x, (F x - 𝔼 y, F y) ^ 2 := lpNorm_one_sub_expect_signVal f
  have hexp : 2 * (2 - r) / r + (r - 1) * (2 / r) = 1 + (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
    dsimp [r]; field_simp; ring
  have hpos : 0 < 2 * (2 - r) / r + (r - 1) * (2 / r) := by
    have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith
    rw [hexp]; positivity
  rw [hu1, ← Real.rpow_add' (expect_nonneg fun _ _ => sq_nonneg _) hpos.ne', hexp]

private theorem exp_neg_half_le_two_thirds : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hinv : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]

/-- Shared noise-selection step: if `Var[T_ρ F] ≤ Var[F] * r^((1 - ρ²)/(1 + ρ²))` with
`log r ≤ -L ≤ -2`, choosing `ρ = √(1 - 1 / L)` yields `(1 / 3) Var[F] ≤ √(2 / L) 𝔼[√(sens_f)]`. -/
private theorem one_third_variance_le_sqrt_two_div_mul_sensitivity
    (f : (ι → Bool) → Bool) {L r : ℝ} (hL : 2 ≤ L) (hr0 : 0 < r) (hr : Real.log r ≤ -L)
    (hvar : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
      (𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
          𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2) ≤
        (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) *
          r ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2))) :
    (1 / 3 : ℝ) * (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) ≤
      √(2 / L) * 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
  have hL_pos : 0 < L := by linarith
  let ε : ℝ := 1 / L
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hL
  let ρ : ℝ := √(1 - ε)
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ2 : ρ ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have hρ1 : ρ < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  let θ : ℝ := (1 - ρ ^ 2) / (1 + ρ ^ 2)
  have hθ_ge : 1 / (2 * L) ≤ θ := by
    dsimp [θ]; rw [hρ2, sub_sub_cancel]
    calc 1 / (2 * L) = ε / 2 := by dsimp [ε]; ring
      _ ≤ ε / (1 + (1 - ε)) := div_le_div_of_nonneg_left hε_pos.le (by linarith) (by linarith)
  have hrθ_le : r ^ θ ≤ 2 / 3 := by
    rw [Real.rpow_def_of_pos hr0]
    have hθL : 1 / 2 ≤ θ * L := by
      calc (1 / 2 : ℝ) = (1 / (2 * L)) * L := by field_simp [hL_pos.ne']
        _ ≤ θ * L := mul_le_mul_of_nonneg_right hθ_ge hL_pos.le
    have harg : Real.log r * θ ≤ -(1 / 2 : ℝ) := by
      have hθ_nn : 0 ≤ θ := le_trans (by positivity) hθ_ge
      nlinarith
    exact (Real.exp_le_exp.mpr harg).trans exp_neg_half_le_two_thirds
  have hV_nn : 0 ≤ 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  have hvar_t : (𝔼 x, (noiseOp ρ (fun z => signVal (f z)) x -
        𝔼 y, noiseOp ρ (fun z => signVal (f z)) y) ^ 2) ≤
      (2 / 3) * (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) :=
    (hvar hρ0 hρ1).trans ((mul_le_mul_of_nonneg_left hrθ_le hV_nn).trans_eq (mul_comm _ _))
  have hdecay := expect_sub_expect_sq_sub_noiseOp_le (by linarith) hρ1.le f
  rw [show 2 * (1 - ρ ^ 2) = 2 / L by rw [hρ2]; dsimp [ε]; ring] at hdecay
  linarith

/-- **Talagrand's small-variance sensitivity inequality** [Talagrand1993]: for every finite
decidable coordinate type `ι` and every nonconstant Boolean function `f : (ι → Bool) → Bool`
with sign version `F = (-1)^f`,
`(1 / (3 √3)) Var[F] √(log (e / Var[F])) ≤ 𝔼[√(sens_f)]`. -/
theorem talagrand_small_variance_sensitivity (f : (ι → Bool) → Bool)
    (hV : 0 < 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) :
    (1 / (3 * √3)) * (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) *
        √(Real.log (Real.exp 1 / 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2)) ≤
      𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
  set V : ℝ := 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2
  set S : ℝ := 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ)
  have hS_nn : 0 ≤ S := expect_nonneg fun _ _ => Real.sqrt_nonneg _
  rcases lt_or_ge (Real.exp (-2)) V with hlarge | hsmall
  · have hlog_lt : Real.log (Real.exp 1 / V) < 3 := by
      rw [Real.log_div (Real.exp_pos 1).ne' hV.ne', Real.log_exp]
      have hlogV : -2 < Real.log V := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlarge
      linarith
    have hbase : V ≤ √2 * S :=
      expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity f
    have h3 : √2 * √3 ≤ 3 * √3 := by
      have hsq9 : √(9 : ℝ) = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 9)).trans_eq hsq9)
        (Real.sqrt_nonneg 3)
    calc (1 / (3 * √3)) * V * √(Real.log (Real.exp 1 / V))
        ≤ (1 / (3 * √3)) * (√2 * S) * √3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbase (by positivity))
            (Real.sqrt_le_sqrt hlog_lt.le) (Real.sqrt_nonneg _) (by positivity)
      _ = (√2 * √3 / (3 * √3)) * S := by ring
      _ ≤ 1 * S := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr h3) hS_nn
      _ = S := one_mul S
  · let L : ℝ := -Real.log V
    have hL_ge2 : 2 ≤ L := by
      have hlogV : Real.log V ≤ -2 := by
        simpa only [Real.log_exp] using Real.log_le_log hV hsmall
      dsimp [L]; linarith
    have hL_pos : 0 < L := by linarith
    have hthird : (1 / 3 : ℝ) * V ≤ √(2 / L) * S :=
      one_third_variance_le_sqrt_two_div_mul_sensitivity f hL_ge2 hV (by dsimp [L]; linarith)
        fun {ρ} hρ0 hρ1 => by
          have h := expect_sub_expect_sq_noiseOp_le_rpow hρ0 hρ1 f
          rwa [Real.rpow_add hV, Real.rpow_one] at h
    have hlog_le : Real.log (Real.exp 1 / V) ≤ (3 / 2) * L := by
      rw [Real.log_div (Real.exp_pos 1).ne' hV.ne', Real.log_exp]; dsimp [L]; linarith
    have hsqrt_log : √(Real.log (Real.exp 1 / V)) ≤ √(3 / 2) * √L :=
      (Real.sqrt_le_sqrt hlog_le).trans_eq (Real.sqrt_mul (by norm_num) L)
    have hprod : √(2 / L) * √(3 / 2) * √L = √3 := by
      rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
        ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / L)]
      congr 1; field_simp [hL_pos.ne']
    calc (1 / (3 * √3)) * V * √(Real.log (Real.exp 1 / V))
        ≤ (1 / (3 * √3)) * V * (√(3 / 2) * √L) :=
          mul_le_mul_of_nonneg_left hsqrt_log (by positivity)
      _ = (1 / √3) * ((1 / 3) * V) * (√(3 / 2) * √L) := by ring
      _ ≤ (1 / √3) * (√(2 / L) * S) * (√(3 / 2) * √L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hthird (by positivity))
            (by positivity)
      _ = ((√(2 / L) * √(3 / 2) * √L) / √3) * S := by ring
      _ = S := by rw [hprod, div_self (by positivity), one_mul]

/-- A nonconstant Boolean function has positive sum of squared influences. -/
private theorem sum_influence_sq_pos_of_variance_pos (f : (ι → Bool) → Bool)
    (hV : 0 < 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) :
    0 < ∑ i : ι, influence i (fun z => signVal (f z)) ^ 2 := by
  have htot : 0 < ∑ i : ι, influence i (fun z => signVal (f z)) :=
    hV.trans_le (expect_sub_expect_sq_le_totalInfluence _)
  by_contra h
  push Not at h
  have hzero : ∀ i : ι, influence i (fun z => signVal (f z)) = 0 := fun i => by
    have hle : influence i (fun z => signVal (f z)) ^ 2 ≤ 0 :=
      (single_le_sum (f := fun j : ι => influence j (fun z => signVal (f z)) ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ i)).trans h
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  simp [hzero] at htot

private theorem log_two_add_exp_div_le_eight {W : ℝ} (hW : Real.exp (-6) ≤ W) :
    Real.log (2 + Real.exp 1 / W) ≤ 8 := by
  have hW_pos : 0 < W := (Real.exp_pos (-6)).trans_le hW
  have hdiv_le : Real.exp 1 / W ≤ Real.exp 7 := by
    calc Real.exp 1 / W ≤ Real.exp 1 / Real.exp (-6) :=
          div_le_div_of_nonneg_left (Real.exp_pos 1).le (Real.exp_pos _) hW
      _ = Real.exp 7 := by rw [← Real.exp_sub]; norm_num
  have harg_le : 2 + Real.exp 1 / W ≤ Real.exp 8 := by
    have he7 : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
    have he8 : Real.exp 8 = Real.exp 7 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9]
  simpa only [Real.log_exp] using Real.log_le_log (by positivity) harg_le

private theorem log_two_add_exp_div_le_four_thirds {W : ℝ} (hW0 : 0 < W)
    (hW : W < Real.exp (-6)) :
    Real.log (2 + Real.exp 1 / W) ≤ (4 / 3) * (-Real.log W) := by
  have hlogW : Real.log W < -6 := by
    simpa only [Real.log_exp] using Real.log_lt_log hW0 hW
  have hW_lt1 : W < 1 := hW.trans_le (Real.exp_le_one_iff.mpr (by norm_num))
  have harg_le : 2 + Real.exp 1 / W ≤ Real.exp 2 / W := by
    rw [show (2 : ℝ) + Real.exp 1 / W = (2 * W + Real.exp 1) / W by field_simp [hW0.ne']]
    refine div_le_div_of_nonneg_right ?_ hW0.le
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9]
  have hle := Real.log_le_log (by positivity) harg_le
  rw [Real.log_div (Real.exp_pos 2).ne' hW0.ne', Real.log_exp] at hle
  linarith

/-- Martingale regime of Eldan–Gross (`W < e⁻⁶` and `√W < V`). -/
private theorem eldan_gross_martingale_case (f : (ι → Bool) → Bool)
    (hV : 0 < 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2)
    (hW_pos : 0 < ∑ i : ι, influence i (fun z => signVal (f z)) ^ 2)
    (hW_small : ∑ i : ι, influence i (fun z => signVal (f z)) ^ 2 < Real.exp (-6))
    (hV_big : √(∑ i : ι, influence i (fun z => signVal (f z)) ^ 2) <
      𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) :
    (1 / 16 : ℝ) * (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) *
        √(Real.log (2 + Real.exp 1 / ∑ i : ι, influence i (fun z => signVal (f z)) ^ 2)) ≤
      𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
  set W : ℝ := ∑ i : ι, influence i (fun z => signVal (f z)) ^ 2
  set V : ℝ := 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2
  set S : ℝ := 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ)
  have hlogW : Real.log W < -6 := by
    simpa only [Real.log_exp] using Real.log_lt_log hW_pos hW_small
  set L : ℝ := Real.log (V / W)
  have hL_gt : (1 / 2) * (-Real.log W) < L := by
    rw [show L = Real.log V - Real.log W from Real.log_div hV.ne' hW_pos.ne']
    have h := Real.log_lt_log (Real.sqrt_pos.mpr hW_pos) hV_big
    rw [Real.log_sqrt hW_pos.le] at h
    linarith
  have hL_pos : 0 < L := by linarith
  have hthird : (1 / 3 : ℝ) * V ≤ √(2 / L) * S :=
    one_third_variance_le_sqrt_two_div_mul_sensitivity f (by linarith) (div_pos hW_pos hV)
      (by
        rw [Real.log_div hW_pos.ne' hV.ne',
          show L = Real.log V - Real.log W from Real.log_div hV.ne' hW_pos.ne']
        linarith)
      fun {ρ} hρ0 hρ1 => by
        have hmart := expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow
          (by linarith) hρ1.le f
        set θ : ℝ := (1 - ρ ^ 2) / (1 + ρ ^ 2)
        have h1mθ : 2 * ρ ^ 2 / (1 + ρ ^ 2) = 1 - θ := by
          dsimp [θ]
          field_simp
          ring
        refine hmart.trans_eq ?_
        rw [h1mθ, Real.div_rpow hW_pos.le hV.le, Real.rpow_sub hV, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hV θ).ne']
        dsimp [V, W]
        ring
  have hlog_bound := log_two_add_exp_div_le_four_thirds hW_pos hW_small
  have hsqrt_log : √(Real.log (2 + Real.exp 1 / W)) ≤ √3 * √L :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_mul (by norm_num) L)
  have hprod : √(2 / L) * √3 * √L = √6 := by
    rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / L)]
    congr 1
    field_simp [hL_pos.ne']
    norm_num
  have h6_le : √6 ≤ 3 := by
    have hsq9 : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_le_sqrt (by norm_num : (6 : ℝ) ≤ 9)).trans_eq hsq9
  have h1_16 : (1 / 16 : ℝ) ≤ 1 / (3 * √6) := by
    rw [one_div_le_one_div (by norm_num) (by positivity)]
    linarith
  calc (1 / 16 : ℝ) * V * √(Real.log (2 + Real.exp 1 / W))
      ≤ (1 / (3 * √6)) * V * (√3 * √L) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1_16 hV.le) hsqrt_log
          (Real.sqrt_nonneg _) (by positivity)
    _ = (1 / √6) * ((1 / 3) * V) * (√3 * √L) := by ring
    _ ≤ (1 / √6) * (√(2 / L) * S) * (√3 * √L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hthird (by positivity))
          (by positivity)
    _ = ((√(2 / L) * √3 * √L) / √6) * S := by ring
    _ = S := by rw [hprod, div_self (by positivity), one_mul]

/-- **The Eldan–Gross sensitivity–influence inequality** [EldanGross2022]: for every finite
decidable coordinate type `ι` and every nonconstant Boolean function `f : (ι → Bool) → Bool` with
sign version `F = (-1)^f`,
`(1 / 16) Var[F] √(log (2 + e / ∑ᵢ Infᵢ[F]²)) ≤ 𝔼[√(sens_f)]`. -/
theorem eldan_gross_sensitivity (f : (ι → Bool) → Bool)
    (hV : 0 < 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) :
    (1 / 16 : ℝ) * (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) *
        √(Real.log (2 + Real.exp 1 / ∑ i : ι, influence i (fun z => signVal (f z)) ^ 2)) ≤
      𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
  set V : ℝ := 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2
  set W : ℝ := ∑ i : ι, influence i (fun z => signVal (f z)) ^ 2
  set S : ℝ := 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ)
  have hW_pos : 0 < W := sum_influence_sq_pos_of_variance_pos f hV
  have hS_nn : 0 ≤ S := expect_nonneg fun _ _ => Real.sqrt_nonneg _
  rcases le_or_gt (Real.exp (-6)) W with hW_large | hW_small
  · have hlog_le := log_two_add_exp_div_le_eight hW_large
    have hbase := expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity f
    have hsqrt16 : √2 * √8 = 4 := by
      rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * 8 = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    calc (1 / 16 : ℝ) * V * √(Real.log (2 + Real.exp 1 / W))
        ≤ (1 / 16 : ℝ) * (√2 * S) * √8 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbase (by norm_num))
            (Real.sqrt_le_sqrt hlog_le) (Real.sqrt_nonneg _) (by positivity)
      _ = (√2 * √8 / 16) * S := by ring
      _ = (1 / 4 : ℝ) * S := by rw [hsqrt16]; ring
      _ ≤ S := by linarith
  · rcases le_or_gt V √W with hV_small | hV_big
    · have hlog_bound := log_two_add_exp_div_le_four_thirds hW_pos hW_small
      have hlog_V : (1 / 3) * Real.log (2 + Real.exp 1 / W) ≤ Real.log (Real.exp 1 / V) := by
        rw [Real.log_div (Real.exp_pos 1).ne' hV.ne', Real.log_exp]
        have h := Real.log_le_log hV hV_small
        rw [Real.log_sqrt hW_pos.le] at h
        have hlogW : Real.log W < -6 := by
          simpa only [Real.log_exp] using Real.log_lt_log hW_pos hW_small
        linarith
      have hsqrt_V :
          (1 / √3) * √(Real.log (2 + Real.exp 1 / W)) ≤ √(Real.log (Real.exp 1 / V)) := by
        have h := Real.sqrt_le_sqrt hlog_V
        rwa [Real.sqrt_mul (by norm_num), Real.sqrt_div one_pos.le, Real.sqrt_one] at h
      have h1_9 : (1 / 16 : ℝ) ≤ (1 / (3 * √3)) * (1 / √3) := by
        rw [one_div_mul_one_div, mul_assoc, Real.mul_self_sqrt (by norm_num)]
        norm_num
      calc (1 / 16 : ℝ) * V * √(Real.log (2 + Real.exp 1 / W))
          ≤ ((1 / (3 * √3)) * (1 / √3)) * V * √(Real.log (2 + Real.exp 1 / W)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_9 hV.le) (Real.sqrt_nonneg _)
        _ = (1 / (3 * √3)) * V * ((1 / √3) * √(Real.log (2 + Real.exp 1 / W))) := by ring
        _ ≤ (1 / (3 * √3)) * V * √(Real.log (Real.exp 1 / V)) :=
            mul_le_mul_of_nonneg_left hsqrt_V (by positivity)
        _ ≤ S := talagrand_small_variance_sensitivity f hV
    · exact eldan_gross_martingale_case f hV hW_pos hW_small hV_big

end EldanGross

end Cslib.BitString
