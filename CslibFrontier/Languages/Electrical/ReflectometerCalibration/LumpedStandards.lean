/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.Arith
public import CslibFrontier.Languages.Electrical.ReflectometerCalibration.Enclosure

/-!
# Calibration standards with lumped models, and certified separation on a band

The calibration kit of a reflectometer (a vector network analyzer is the usual instance) defines
its standards by lumped models. The open is a fringing capacitance `C (ω)`, a polynomial in the frequency (LibreVNA's `C0 + C1 f + C2 f² + C3 f³`,
`calstandard.cpp`, line 188), the short an inductance `L (ω)`, and the load a resistance with a
series inductance. With reference impedance `Z₀`, their reflection coefficients are

* open: `Γ = (1 - i X) / (1 + i X)` with `X = ω Z₀ C (ω)` (`FreqRatFun.openStd`);
* short: `Γ = (i Y - 1) / (i Y + 1)` with `Y = ω L (ω) / Z₀` (`FreqRatFun.shortStd`);
* load: `Γ = (R - Z₀ + i X) / (R + Z₀ + i X)` with `X = ω L (ω)` (`FreqRatFun.loadStd`).

Each is a `FreqRatFun`: a complex-valued rational function `(p (ω) + i q (ω)) / (u (ω) + i v (ω))`
of the real angular frequency `ω`, with rational coefficient lists `p, q, u, v`. Offset lines
(delay `e^{-i ω τ}` and loss) are not rational in `ω` and are not modelled; they can be applied
per frequency as data.

## Separation on a band

For two such functions `F₁ = n₁ / d₁` and `F₂ = n₂ / d₂`,
`|F₁ - F₂|² = |n₁ d₂ - n₂ d₁|² / (|d₁|² |d₂|²)`, and every term is a real polynomial in `ω`.
`FreqRatFun.sepOn F₁ F₂ δ lo hi` checks, by the Sturm checks of
`CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign`, that `|d₁|²` and `|d₂|²`
have no root on the band and that `|n₁ d₂ - n₂ d₁|² - δ² |d₁|² |d₂|² ≥ 0` there. If it accepts,
then `δ ≤ |F₁ (ω) - F₂ (ω)|` at every `ω` of the band (`FreqRatFun.le_norm_sub_of_sepOn`).

Three standards pairwise separated by `δ` on a band feed the closed-form bound of
`CslibFrontier.Languages.Electrical.ReflectometerCalibration.Enclosure` at every frequency of the
band (`norm_sub_correct_oslSolve_le_of_sepOn`): this is milestone 4 of #10005, the band over which
the OSL system stays away from singular (`oslDenom` is a Vandermonde product of the definitions).

## Clients

A made-up kit (`Z₀ = 50`, an open with a cubic fringing capacitance, a short with a constant
inductance, a 50.5 Ω load with a series inductance; frequencies in units where the values are
small rationals) is certified pairwise separated by `1/2` on a band. An open with a far larger
capacitance turns towards the short as the frequency grows: at the witness frequency `ω = 100` its
definition is within `0.1` of the short's, so no separation `1/2` holds on any band containing it,
and there the OSL disk of `oslDisk` (tolerances `0.005`, `0.01`, `0.02`, the error box of
`CslibFrontier.Languages.Electrical.ReflectometerCalibration.Enclosure`'s clients) has radius
above `0.2`, against below `0.06` at `ω = 10`.

## Main definitions

* `Cslib.Electrical.Reflectometer.FreqRatFun`, `FreqRatFun.eval`, `FreqRatFun.evalQ`.
* `FreqRatFun.openStd`, `FreqRatFun.shortStd`, `FreqRatFun.loadStd`.
* `FreqRatFun.sepOn`.

## Main results

* `FreqRatFun.toComplex_evalQ`: exact values at rational frequencies.
* `FreqRatFun.le_norm_sub_of_sepOn`: soundness of the separation check.
* `Cslib.Electrical.Reflectometer.norm_sub_correct_oslSolve_le_of_sepOn`: the OSL error bound at
  every frequency of a certified band.

The proofs do not follow a source.
-/

public section

namespace Cslib.Electrical.Reflectometer

open Polynomial Complex Cslib.RealRoot
open Cslib.LinearAlgebra (toComplex toComplex_apply)

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

/-- `-1` is not a square in `ℚ`, so `ℚ(i)` is a field (a local instance, as in
`CslibFrontier.Languages.Electrical.ReflectometerCalibration.Enclosure`). -/
local instance : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨by rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]⟩

/-- The real polynomial with rational coefficient list `l`, at `ω`. -/
@[expose] noncomputable def rpoly (l : List ℚ) (ω : ℝ) : ℝ := aeval ω (ofCoeffList l)

/-- A **complex rational function of a real frequency**:
`(p (ω) + i q (ω)) / (u (ω) + i v (ω))`, with rational coefficient lists. -/
structure FreqRatFun where
  /-- The real part of the numerator. -/
  p : List ℚ
  /-- The imaginary part of the numerator. -/
  q : List ℚ
  /-- The real part of the denominator. -/
  u : List ℚ
  /-- The imaginary part of the denominator. -/
  v : List ℚ

namespace FreqRatFun

open Polynomial.CoeffList

/-- The numerator at `ω`. -/
@[expose] noncomputable def num (F : FreqRatFun) (ω : ℝ) : ℂ := rpoly F.p ω + rpoly F.q ω * I

/-- The denominator at `ω`. -/
@[expose] noncomputable def den (F : FreqRatFun) (ω : ℝ) : ℂ := rpoly F.u ω + rpoly F.v ω * I

/-- The value at the real frequency `ω`. -/
@[expose] noncomputable def eval (F : FreqRatFun) (ω : ℝ) : ℂ := F.num ω / F.den ω

/-- The exact value at a rational frequency, in `ℚ(i)`. -/
@[expose] def evalQ (F : FreqRatFun) (ω : ℚ) : ℚi :=
  ⟨evalAt F.p ω, evalAt F.q ω⟩ / ⟨evalAt F.u ω, evalAt F.v ω⟩

private theorem rpoly_ratCast (l : List ℚ) (ω : ℚ) : rpoly l ω = evalAt l ω :=
  aeval_ratCast l ω

/-- At a rational frequency the value is the exact Gaussian rational `evalQ`. -/
theorem toComplex_evalQ (F : FreqRatFun) (ω : ℚ) : toComplex (F.evalQ ω) = F.eval ω := by
  rw [evalQ, map_div₀, eval, num, den, toComplex_apply, toComplex_apply]
  simp only [rpoly_ratCast]

/-- `|d|² = u² + v²`, as a coefficient list. -/
@[expose] def denSq (F : FreqRatFun) : List ℚ := add (mul F.u F.u) (mul F.v F.v)

/-- The real part of `n₁ d₂ - n₂ d₁`. -/
@[expose] def crossRe (F G : FreqRatFun) : List ℚ :=
  sub (sub (mul F.p G.u) (mul F.q G.v)) (sub (mul G.p F.u) (mul G.q F.v))

/-- The imaginary part of `n₁ d₂ - n₂ d₁`. -/
@[expose] def crossIm (F G : FreqRatFun) : List ℚ :=
  sub (add (mul F.p G.v) (mul F.q G.u)) (add (mul G.p F.v) (mul G.q F.u))

/-- The polynomial `|n₁ d₂ - n₂ d₁|² - δ² |d₁|² |d₂|²`, nonnegative exactly where `|F - G| ≥ δ`
(where the denominators do not vanish). -/
@[expose] def sepPoly (F G : FreqRatFun) (δ : ℚ) : List ℚ :=
  sub (add (mul (crossRe F G) (crossRe F G)) (mul (crossIm F G) (crossIm F G)))
    (smul (δ ^ 2) (mul F.denSq G.denSq))

/-- **The separation check** of `F` and `G` by `δ` on the band `[lo, hi]` (`[lo, ∞)` for
`hi = none`): both denominators are root-free and `sepPoly F G δ ≥ 0` there. -/
@[expose] def sepOn (F G : FreqRatFun) (δ lo : ℚ) (hi : Option ℚ) : Bool :=
  rootFreeOn F.denSq lo hi && rootFreeOn G.denSq lo hi && nonnegOn (sepPoly F G δ) lo hi

private theorem rpoly_add (a b : List ℚ) (ω : ℝ) :
    rpoly (add a b) ω = rpoly a ω + rpoly b ω := by simp [rpoly]

private theorem rpoly_mul (a b : List ℚ) (ω : ℝ) :
    rpoly (mul a b) ω = rpoly a ω * rpoly b ω := by simp [rpoly]

private theorem rpoly_sub (a b : List ℚ) (ω : ℝ) :
    rpoly (sub a b) ω = rpoly a ω - rpoly b ω := by simp [rpoly]

private theorem rpoly_smul (c : ℚ) (a : List ℚ) (ω : ℝ) :
    rpoly (smul c a) ω = c * rpoly a ω := by simp [rpoly]

private theorem rpoly_eq_eval (l : List ℚ) (ω : ℝ) :
    rpoly l ω = ((ofCoeffList l).map (algebraMap ℚ ℝ)).eval ω := by
  rw [rpoly, eval_map_algebraMap]

/-- `‖d (ω)‖² = |d|²(ω)`. -/
private theorem sq_norm_den (F : FreqRatFun) (ω : ℝ) : ‖F.den ω‖ ^ 2 = rpoly F.denSq ω := by
  rw [Complex.sq_norm, den, Complex.normSq_add_mul_I, denSq, rpoly_add, rpoly_mul, rpoly_mul]
  ring

/-- `‖n₁ d₂ - n₂ d₁‖²` in terms of the cross polynomials. -/
private theorem sq_norm_cross (F G : FreqRatFun) (ω : ℝ) :
    ‖F.num ω * G.den ω - G.num ω * F.den ω‖ ^ 2 =
      rpoly (crossRe F G) ω ^ 2 + rpoly (crossIm F G) ω ^ 2 := by
  have h : F.num ω * G.den ω - G.num ω * F.den ω =
      (rpoly (crossRe F G) ω : ℂ) + (rpoly (crossIm F G) ω : ℂ) * I := by
    simp only [num, den, crossRe, crossIm, rpoly_add, rpoly_mul, rpoly_sub]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [h, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- **Soundness of the separation check.** If `sepOn F G δ lo hi` accepts, then at every `ω` of
the band the denominators of `F` and `G` do not vanish and `δ ≤ ‖F ω - G ω‖`. -/
theorem le_norm_sub_of_sepOn {F G : FreqRatFun} {δ lo : ℚ} {hi : Option ℚ}
    (h : sepOn F G δ lo hi = true) {ω : ℝ} (hω : ω ∈ bandSet lo hi) :
    F.den ω ≠ 0 ∧ G.den ω ≠ 0 ∧ (δ : ℝ) ≤ ‖F.eval ω - G.eval ω‖ := by
  simp only [sepOn, Bool.and_eq_true] at h
  obtain ⟨⟨hF, hG⟩, hP⟩ := h
  have hF' : rpoly F.denSq ω ≠ 0 := by
    rw [rpoly_eq_eval]; exact eval_ne_zero_of_rootFreeOn hF hω
  have hG' : rpoly G.denSq ω ≠ 0 := by
    rw [rpoly_eq_eval]; exact eval_ne_zero_of_rootFreeOn hG hω
  have hFd : F.den ω ≠ 0 := fun h0 => hF' (by rw [← sq_norm_den, h0, norm_zero]; ring)
  have hGd : G.den ω ≠ 0 := fun h0 => hG' (by rw [← sq_norm_den, h0, norm_zero]; ring)
  refine ⟨hFd, hGd, ?_⟩
  have hP' : 0 ≤ rpoly (sepPoly F G δ) ω := by
    rw [rpoly_eq_eval]; exact eval_nonneg_of_nonnegOn hP hω
  simp only [sepPoly, rpoly_sub, rpoly_add, rpoly_mul, rpoly_smul] at hP'
  have hsub : F.eval ω - G.eval ω =
      (F.num ω * G.den ω - G.num ω * F.den ω) / (F.den ω * G.den ω) := by
    rw [eval, eval, div_sub_div _ _ hFd hGd, mul_comm (F.den ω)]
  have hpos : 0 < ‖F.den ω * G.den ω‖ ^ 2 := by
    have := mul_ne_zero hFd hGd
    positivity
  have hsq : (δ : ℝ) ^ 2 ≤ ‖F.eval ω - G.eval ω‖ ^ 2 := by
    rw [hsub, norm_div, div_pow, le_div_iff₀ hpos, sq_norm_cross, norm_mul, mul_pow,
      sq_norm_den, sq_norm_den]
    push_cast at hP'
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- A constant reflection coefficient. -/
@[expose] def const (g : ℚi) : FreqRatFun := ⟨[g.re], [g.im], [1], []⟩

/-- `ω a (ω)`, for the coefficient list `a`. -/
@[expose] def timesω (a : List ℚ) : List ℚ := 0 :: a

/-- The **open** with fringing capacitance `C (ω)` (coefficient list `C`) at reference impedance
`Z₀`: `Γ = (1 - i X) / (1 + i X)` with `X = ω Z₀ C (ω)`. -/
@[expose] def openStd (Z₀ : ℚ) (C : List ℚ) : FreqRatFun :=
  ⟨[1], neg (timesω (smul Z₀ C)), [1], timesω (smul Z₀ C)⟩

/-- The **short** with inductance `L (ω)` at reference impedance `Z₀`:
`Γ = (i Y - 1) / (i Y + 1)` with `Y = ω L (ω) / Z₀`. -/
@[expose] def shortStd (Z₀ : ℚ) (L : List ℚ) : FreqRatFun :=
  ⟨[-1], timesω (smul Z₀⁻¹ L), [1], timesω (smul Z₀⁻¹ L)⟩

/-- The **load**, a resistance `R` with series inductance `L (ω)`, at reference impedance `Z₀`:
`Γ = (R - Z₀ + i X) / (R + Z₀ + i X)` with `X = ω L (ω)`. -/
@[expose] def loadStd (Z₀ R : ℚ) (L : List ℚ) : FreqRatFun :=
  ⟨[R - Z₀], timesω L, [R + Z₀], timesω L⟩

end FreqRatFun

open FreqRatFun

/-- **The OSL error bound on a certified band.** If the defined standards `S` are pairwise
separated by `δ > 0` on the band (`sepOn`), then at every frequency `ω` of the band the bound of
`norm_sub_correct_oslSolve_le_of_sep` holds with the definitions `S i` evaluated at `ω`. -/
theorem norm_sub_correct_oslSolve_le_of_sepOn {S : Fin 3 → FreqRatFun} {δ lo : ℚ}
    {hi : Option ℚ} (hsep : ∀ i j, i ≠ j → sepOn (S i) (S j) δ lo hi = true) {ω : ℝ}
    (hω : ω ∈ bandSet lo hi) (hδ : (0 : ℝ) < δ) {e : OnePortError ℂ} {x : Fin 3 → ℂ}
    (hS : ∀ i, 1 - e.S * x i ≠ 0) {z : ℂ}
    (hz : 1 - e.S * z ≠ 0)
    (hd : oslDenom (fun i => (S i).eval ω) (fun i => e.measure (x i)) ≠ 0)
    (hPw : (oslSolve (fun i => (S i).eval ω) fun i => e.measure (x i)).R +
      (oslSolve (fun i => (S i).eval ω) fun i => e.measure (x i)).S *
        (e.measure z - (oslSolve (fun i => (S i).eval ω) fun i => e.measure (x i)).D) ≠ 0)
    {ρ r : ℝ}
    (hg : ∀ i, ‖(oslSolve (fun i => (S i).eval ω) fun i => e.measure (x i)).correct
      (e.measure z) - (S i).eval ω‖ ≤ ρ)
    (hε : ∀ i, ‖x i - (S i).eval ω‖ ≤ r) (h : 3 * r * ρ < (δ : ℝ) ^ 2) :
    ‖z - (oslSolve (fun i => (S i).eval ω) fun i => e.measure (x i)).correct (e.measure z)‖ ≤
      3 * r * ρ * (ρ + r) / ((δ : ℝ) ^ 2 - 3 * r * ρ) :=
  norm_sub_correct_oslSolve_le_of_sep hS hz hd hPw hδ
    (fun i j hij => (le_norm_sub_of_sepOn (hsep i j hij) hω).2.2) hg hε h

/-! ### Clients -/

/-- A made-up kit at `Z₀ = 50`: a short with inductance `1/100`, an open with fringing
capacitance `C (ω) = 1/2000 + ω/10⁵ - ω²/10⁶ + ω³/10⁸`, and a `50.5 Ω` load with a series
inductance `1/1000`. -/
private def kit : Fin 3 → FreqRatFun :=
  ![shortStd 50 [1 / 100],
    openStd 50 [1 / 2000, 1 / 100000, -1 / 1000000, 1 / 100000000],
    loadStd 50 (101 / 2) [1 / 1000]]

/-- **The kit is separated by `1/2` on the band `[0, 20]`.** -/
private example : ∀ i j : Fin 3, i ≠ j → sepOn (kit i) (kit j) (1 / 2) 0 (some 20) = true := by
  decide +kernel

/-- An open with a far larger fringing capacitance, `1/125`, beside the same short and load. -/
private def bigCapKit : Fin 3 → FreqRatFun := ![kit 0, openStd 50 [1 / 125], kit 2]

/-- The error box of the clients. -/
private def box : OnePortError ℚi := ⟨⟨0.031, -0.012⟩, ⟨0.08, 0.045⟩, ⟨0.92, -0.21⟩⟩

/-- The tolerances of the short, the open and the load. -/
private def tol : Fin 3 → ℚ := ![0.005, 0.01, 0.02]

/-- The device. -/
private def dut : ℚi := ⟨0.3, -0.45⟩

/-- The OSL disk of the device at the rational frequency `ω`, with the big-capacitance kit's
definitions there and readings generated by `box`. -/
private def diskAt (ω : ℚ) : RatDisk :=
  oslDisk (fun i => (bigCapKit i).evalQ ω) (fun i => box.measure ((bigCapKit i).evalQ ω))
    (box.measure dut) tol

/-- **Witness frequency**: at `ω = 100` the big-capacitance open is defined within `0.1` of the
short, and the certified OSL disk has radius above `0.2`; at `ω = 10` it is below `0.06`. Both
disks are certified (`oslDiskCheck`). -/
private example :
    QuadraticAlgebra.norm ((bigCapKit 1).evalQ 100 - (bigCapKit 0).evalQ 100) < (1 / 10) ^ 2 ∧
      oslDiskCheck (fun i => (bigCapKit i).evalQ 100)
        (fun i => box.measure ((bigCapKit i).evalQ 100)) (box.measure dut) tol = true ∧
      1 / 5 < (diskAt 100).radius ∧
      oslDiskCheck (fun i => (bigCapKit i).evalQ 10)
        (fun i => box.measure ((bigCapKit i).evalQ 10)) (box.measure dut) tol = true ∧
      (diskAt 10).radius < 3 / 50 := by
  decide +kernel

/-- No separation `1/2` holds for the big-capacitance kit on a band containing the witness
frequency `100`. -/
private example {lo : ℚ} {hi : Option ℚ} (hω : (100 : ℝ) ∈ bandSet lo hi) :
    sepOn (bigCapKit 1) (bigCapKit 0) (1 / 2) lo hi = false := by
  by_contra h
  have h1 := (le_norm_sub_of_sepOn (Bool.not_eq_false _ ▸ h) hω).2.2
  rw [show (100 : ℝ) = ((100 : ℚ) : ℝ) by norm_num, ← toComplex_evalQ, ← toComplex_evalQ,
    ← map_sub] at h1
  have hq : QuadraticAlgebra.norm ((bigCapKit 1).evalQ 100 - (bigCapKit 0).evalQ 100) <
      (1 / 10) ^ 2 := by decide +kernel
  have h2 := pow_le_pow_left₀ (by norm_num) h1 2
  rw [Complex.sq_norm, Cslib.LinearAlgebra.normSq_toComplex] at h2
  have h3 := (Rat.cast_lt (K := ℝ)).2 hq
  push_cast at h3
  norm_num at h2 h3
  linarith

end Cslib.Electrical.Reflectometer
