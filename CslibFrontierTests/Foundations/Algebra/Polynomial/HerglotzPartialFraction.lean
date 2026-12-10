/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.HerglotzPartialFraction
import Mathlib.Tactic.NormNum

/-! # Tests for Herglotz Partial-Fraction Representation -/

public section

namespace CslibFrontierTests.Foundations.Algebra.Polynomial.HerglotzPartialFraction

open Cslib.RealStable

/-- Concrete rational Pick function `(w + 3) / (w + 2) = 1 + 1 / (w + 2)` on `[-1/2, ∞)`. -/
example :
    ∃ (c₀ : ℝ) (k : ℕ) (α b : Fin k → ℝ), 0 ≤ c₀ ∧
      (∀ l : Fin k, 0 < α l ∧ (2 : ℝ) ≤ b l) ∧
      (∀ w : ℝ, -(1 / 2 : ℝ) ≤ w →
        (_root_.Polynomial.X + _root_.Polynomial.C (3 : ℝ)).eval w /
            (_root_.Polynomial.X + _root_.Polynomial.C (2 : ℝ)).eval w =
          c₀ + ∑ l : Fin k, α l / (w + b l) ∧
        HasDerivAt (fun x => (_root_.Polynomial.X + _root_.Polynomial.C (3 : ℝ)).eval x /
            (_root_.Polynomial.X + _root_.Polynomial.C (2 : ℝ)).eval x)
          (-∑ l : Fin k, α l / (w + b l) ^ 2) w) := by
  have hA : (_root_.Polynomial.X + _root_.Polynomial.C (2 : ℝ)).Monic :=
    _root_.Polynomial.monic_X_add_C 2
  have hsplit : (_root_.Polynomial.X + _root_.Polynomial.C (2 : ℝ)).roots.card =
      (_root_.Polynomial.X + _root_.Polynomial.C (2 : ℝ)).natDegree := by simp
  refine rational_herglotz_partial_fraction hA hsplit (B_lo := 2) (Δ := 1 / 2)
    (by norm_num) (fun r hr => by simp at hr; linarith) (by norm_num) ?_ ?_
  · intro x hx
    simp only [_root_.Polynomial.eval_add, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
    exact div_nonneg (by linarith) (by linarith)
  · intro z hz
    simp only [_root_.Polynomial.map_add, _root_.Polynomial.map_X, _root_.Polynomial.map_C,
      _root_.Polynomial.eval_add, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C,
      Complex.coe_algebraMap]
    have hAz : z + 2 ≠ 0 := fun h0 => by
      have him := congrArg Complex.im h0; simp at him; linarith
    have hden : 0 < Complex.normSq (z + 2) := Complex.normSq_pos.mpr hAz
    rw [Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    have hnum : z.im * (z.re + 2) - (z.re + 3) * z.im ≤ 0 := by linarith
    have hd := div_nonpos_of_nonpos_of_nonneg hnum hden.le
    rw [sub_div] at hd
    simpa [← sub_div] using hd

/--
info: 'Cslib.RealStable.rational_herglotz_partial_fraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealStable.rational_herglotz_partial_fraction

end CslibFrontierTests.Foundations.Algebra.Polynomial.HerglotzPartialFraction
