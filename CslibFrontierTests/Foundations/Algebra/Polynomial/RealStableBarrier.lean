/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealStableBarrier
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for Multivariate `1 + ∂_k` Lower-Shift Barrier -/

public section

namespace CslibFrontierTests.Foundations.Algebra.Polynomial.RealStableBarrier

open Cslib.RealStable MvPolynomial

/-- Concrete unfactored bivariate example `p(x₀, x₁) = (x₀ + 3)(x₁ + 3) - 1` at `(0, 0)` with
`Δ = 1 / 2` (exercising genuine bivariate coupling `7 / 19 < 3 / 8`). -/
example :
    let p : MvPolynomial (Fin 2) ℝ := (X 0 + C 3) * (X 1 + C 3) - 1
    (p + pderiv 0 p).IsRealStable ∧
      (∀ v : Fin 2 → ℝ, (∀ i, Function.update (0 : Fin 2 → ℝ) 0 (-(1 / 2)) i ≤ v i) →
        0 < eval v (p + pderiv 0 p)) ∧
      eval (Function.update (0 : Fin 2 → ℝ) 0 (-(1 / 2))) (pderiv 1 (p + pderiv 0 p)) /
          eval (Function.update (0 : Fin 2 → ℝ) 0 (-(1 / 2))) (p + pderiv 0 p) ≤
        eval 0 (pderiv 1 p) / eval 0 p := by
  intro p
  have hp : p.IsRealStable := by
    refine Or.inr fun z hz h0 => ?_
    simp only [p, map_sub, map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Complex.coe_algebraMap, map_one, sub_eq_zero] at h0
    have him := congrArg Complex.im h0; have hre := congrArg Complex.re h0
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero, Complex.one_im, Complex.one_re] at him hre
    have h0im : 0 < (z 0).im := hz 0
    have h1im : 0 < (z 1).im := hz 1
    have key : (z 0).im * (((z 1).re + 3) ^ 2 + (z 1).im ^ 2) = -(z 1).im := by
      linear_combination ((z 1).re + 3) * him - (z 1).im * hre
    have hnn : 0 ≤ (z 0).im * (((z 1).re + 3) ^ 2 + (z 1).im ^ 2) := by positivity
    linarith
  have hpos : ∀ v : Fin 2 → ℝ, (∀ i, (0 : ℝ) ≤ v i) → 0 < eval v p := fun v hv => by
    simp only [p, map_sub, MvPolynomial.eval_mul, MvPolynomial.eval_add,
      MvPolynomial.eval_X, MvPolynomial.eval_C, map_one]
    nlinarith [hv 0, hv 1]
  have hs : eval 0 (pderiv 0 p) / eval 0 p ≤ (1 - (1 / 2 : ℝ)) / ((1 / 2) * (2 - 1 / 2)) := by
    simp [p]; norm_num
  have hbar := lower_shift_barrier hp 0 0 (Δ := 1 / 2) (by norm_num) (by norm_num) hpos hs
  have hupd : Function.update (0 : Fin 2 → ℝ) 0 ((0 : Fin 2 → ℝ) 0 - 1 / 2) =
      Function.update (0 : Fin 2 → ℝ) 0 (-(1 / 2)) := by simp
  rw [hupd] at hbar
  exact ⟨hbar.1, hbar.2.1, hbar.2.2 1 (by decide)⟩

/--
info: 'Cslib.RealStable.shiftPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealStable.shiftPoly

/--
info: 'Cslib.RealStable.eval_shiftPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealStable.eval_shiftPoly

/--
info: 'Cslib.RealStable.isRealStable_shiftPoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealStable.isRealStable_shiftPoly

/--
info: 'Cslib.RealStable.pderiv_shiftPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealStable.pderiv_shiftPoly

/--
info: 'Cslib.RealStable.lower_shift_barrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealStable.lower_shift_barrier

end CslibFrontierTests.Foundations.Algebra.Polynomial.RealStableBarrier
