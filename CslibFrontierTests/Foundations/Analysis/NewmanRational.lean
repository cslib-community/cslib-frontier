/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.NewmanRational
import Mathlib.Tactic.NormNum

/-!
# Witness, Non-Vacuity, and Axiom Tests for `NewmanRational`

Ordinary-`import` `module`-client checks exercising every public definition and theorem of
`CslibFrontier.Foundations.Analysis.NewmanRational`:

1. Real Newman `|x|` structural properties (`newmanAbs_props`) and uniform `3 * exp (-√n)`
   approximation (`abs_sub_newmanAbsRat_le`);
2. Cleared-`ℤ[X]` Newman `|x|` degree, coefficient, positivity, and approximation bounds
   (`abs_sub_newmanIntAbsRat_le`);
3. Cleared-`ℤ[X]` Newman–BRS rational `sgn(x)` bounds (`abs_sign_sub_intSignRat_le`)
   in both the small-degree (`d < 2 * m`) and main (`2 * m ≤ d`) regimes, including range
   envelopes on `[-1, 1]`;
4. Newman `(1 / 2) * exp (-7 * √n)` rational `|x|` lower bound, Zolotarev–Gonchar
   `exp (-11 * d / m)` rational `sgn(x)` lower bound (at `q = X`, which has a pole at `0` in the
   dead zone `(-1 / 2, 1 / 2)`), and Bernstein–de la Vallée Poussin `1 / (2 * π * (2 * n + 3))`
   polynomial lower bound;
5. Exhaustive `#guard_msgs (whitespace := lax) in #print axioms` across all 17 public declarations.
-/

namespace CslibFrontierTests.Foundations.Analysis.NewmanRational

open Cslib.Analysis.Newman Polynomial

/-! ### 1. Concrete Non-Vacuity Witnesses -/

/-- Direct computational values of `newmanNodePoly` and `newmanIntNodePoly`. -/
example :
    (newmanNodePoly 2 (1 / 2)).eval 1 = 3 / 2 ∧
    (newmanIntNodePoly 2 2).eval 1 = 3 := by
  refine ⟨?_, ?_⟩
  · simp [newmanNodePoly]; norm_num
  · simp [newmanIntNodePoly]

/-- Structural properties of real Newman numerator/denominator at `n = 4, ξ = 1 / 2`. -/
example :
    (newmanAbsNum 4 (1 / 2)).natDegree ≤ 4 ∧
    (newmanAbsDen 4 (1 / 2)).natDegree ≤ 4 ∧
    (1 / 32 : ℝ) ≤ (newmanAbsDen 4 (1 / 2)).eval (-1 / 3) ∧
    0 ≤ (newmanAbsNum 4 (1 / 2)).eval (-1 / 3) ∧
    (newmanAbsNum 4 (1 / 2)).eval (-1 / 3) = (newmanAbsNum 4 (1 / 2)).eval (1 / 3) := by
  obtain ⟨hdegN, hdegD, hfloor, _, hnonneg, hevenN, _⟩ :=
    newmanAbs_props 4 (ξ := (1 / 2 : ℝ)) (by norm_num)
  have hfl : (1 / 32 : ℝ) ≤ (newmanAbsDen 4 (1 / 2)).eval (-1 / 3) := by
    have h0 := hfloor (-1 / 3)
    have hconst : (1 / 32 : ℝ) = 2 * (1 / 2 : ℝ) ^ (4 * (4 - 1) / 2) := by norm_num
    rw [hconst]; exact h0
  have hev : (newmanAbsNum 4 (1 / 2)).eval (-1 / 3) = (newmanAbsNum 4 (1 / 2)).eval (1 / 3) := by
    simpa [neg_div] using hevenN (1 / 3)
  exact ⟨hdegN, hdegD, hfl, hnonneg (-1 / 3), hev⟩

/-- Real Newman `|x|` uniform error at `n = 4, x = 1 / 2`. -/
example : |(|(1 / 2 : ℝ)|) - newmanAbsRat 4 (1 / 2)| ≤ 3 * Real.exp (-Real.sqrt 4) :=
  abs_sub_newmanAbsRat_le (n := 4) (by decide) ⟨by norm_num, by norm_num⟩

/-- Cleared-`ℤ[X]` Newman `|x|` bounds at `n = 4` evaluated at `x = -1 / 3`. -/
example :
    (newmanIntAbsNum 4).natDegree ≤ 4 ∧
    (newmanIntAbsDen 4).natDegree ≤ 4 ∧
    ((newmanIntAbsNum 4).coeff 2).natAbs ≤ 2 ^ 4 * (Nat.sqrt 4 + 1) ^ 6 ∧
    0 < ((newmanIntAbsDen 4).map (algebraMap ℤ ℝ)).eval (-1 / 3) ∧
    |(|(-1 / 3 : ℝ)|) - ((newmanIntAbsNum 4).map (algebraMap ℤ ℝ)).eval (-1 / 3) /
      ((newmanIntAbsDen 4).map (algebraMap ℤ ℝ)).eval (-1 / 3)| ≤
      3 * Real.exp (-Real.sqrt 4) := by
  obtain ⟨hdegN, hdegD, hcoeffN, _, hpos, herr⟩ := abs_sub_newmanIntAbsRat_le (n := 4) (by decide)
  exact ⟨hdegN, hdegD, hcoeffN 2, hpos (-1 / 3), herr (-1 / 3) ⟨by norm_num, by norm_num⟩⟩

/-- Cleared-`ℤ[X]` Newman–BRS `sgn(x)` in both `d < 2 * m` (`m = 2, d = 3`) and `2 * m ≤ d`
(`m = 1, d = 4`), including global denominator positivity, range envelope, and error bound. -/
example :
    (newmanIntSignNum 2 3).natDegree ≤ 3 ∧
    |(SignType.sign (1 / 2 : ℝ) : ℝ) -
      ((newmanIntSignNum 2 3).map (algebraMap ℤ ℝ)).eval (1 / 2) /
      ((newmanIntSignDen 2 3).map (algebraMap ℤ ℝ)).eval (1 / 2)| ≤
      (7 / 2 : ℝ) * Real.exp (-(3 : ℝ) / (2 * (2 : ℝ))) ∧
    2 * (((4 / 1 - 1 : ℕ) : ℝ) ^ 6) ≤
      ((newmanIntSignDen 1 4).map (algebraMap ℤ ℝ)).eval (-1 / 2) ∧
    |(SignType.sign (-1 / 2 : ℝ) : ℝ) -
      ((newmanIntSignNum 1 4).map (algebraMap ℤ ℝ)).eval (-1 / 2) /
      ((newmanIntSignDen 1 4).map (algebraMap ℤ ℝ)).eval (-1 / 2)| ≤
      (7 / 2 : ℝ) * Real.exp (-(4 : ℝ) / (2 * (1 : ℝ))) := by
  obtain ⟨h1_deg, _, _, _, _, _, _, h1_err⟩ :=
    abs_sign_sub_intSignRat_le (m := 2) (d := 3) (by decide) (by decide)
  obtain ⟨_, _, _, _, _, _, h2_env, h2_err⟩ :=
    abs_sign_sub_intSignRat_le (m := 1) (d := 4) (by decide) (by decide)
  exact ⟨h1_deg, by simpa using h1_err (1 / 2) ⟨by norm_num, by norm_num⟩,
    (h2_env (by decide) (-1 / 2) ⟨by norm_num, by norm_num⟩).left,
    by simpa using h2_err (-1 / 2) ⟨by norm_num, by norm_num⟩⟩

/-- Concrete Newman `|x|` lower bound on `p(X) = X ^ 2`, `q(X) = X ^ 2 + 1` (`n = 2`). -/
example :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 2 : ℝ) * Real.exp (-7 * Real.sqrt 2) ≤
        |(|x|) - (X ^ 2 : ℝ[X]).eval x / (X ^ 2 + 1 : ℝ[X]).eval x| := by
  refine exp_neg_seven_sqrt_le_sup_abs_sub_rat (n := 2) (by decide) (X ^ 2) (X ^ 2 + 1) ?_ ?_ ?_
  · simp
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  · intro x _
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    exact (add_pos_of_nonneg_of_pos (sq_nonneg x) one_pos).ne'

/-- Concrete Zolotarev–Gonchar `sgn(x)` lower bound on `p(X) = 1`, `q(X) = X` (`m = 1, d = 1`,
where `q` has a pole at `0` in the dead zone `(-1 / 2, 1 / 2)` outside `1 / 2 ≤ |x| ≤ 1`). -/
example :
    ∃ x : ℝ, (1 / (2 : ℝ) ^ 1 ≤ |x| ∧ |x| ≤ 1) ∧
      Real.exp (-11 * (1 : ℝ) / (1 : ℝ)) ≤
        |(SignType.sign x : ℝ) - (1 : ℝ[X]).eval x / (X : ℝ[X]).eval x| := by
  have h := exp_neg_eleven_le_sup_sign_sub_rat (m := 1) (by decide) 1 1 X
    (by simp) Polynomial.natDegree_X_le fun x hx => by
      simp only [Polynomial.eval_X]
      intro h0
      rw [h0, abs_zero] at hx
      norm_num at hx
  simpa using h

/-- Concrete Bernstein–de la Vallée Poussin polynomial lower bound on `p(X) = X ^ 2` (`n = 2`). -/
example :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      1 / (2 * Real.pi * (2 * (2 : ℝ) + 3)) ≤ |(|x|) - (X ^ 2 : ℝ[X]).eval x| :=
  inv_linear_le_sup_abs_sub_poly 2 (X ^ 2) (by simp)

/-! ### 2. Exhaustive Standard-3 Axiom Audits (`#print axioms`) on All 17 Public Declarations -/

/--
info: 'Cslib.Analysis.Newman.newmanNodePoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms newmanNodePoly

/--
info: 'Cslib.Analysis.Newman.newmanAbsNum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms newmanAbsNum

/--
info: 'Cslib.Analysis.Newman.newmanAbsDen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms newmanAbsDen

/--
info: 'Cslib.Analysis.Newman.newmanAbsRat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms newmanAbsRat

/--
info: 'Cslib.Analysis.Newman.newmanAbs_props' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms newmanAbs_props

/--
info: 'Cslib.Analysis.Newman.abs_sub_newmanAbsRat_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_sub_newmanAbsRat_le

/--
info: 'Cslib.Analysis.Newman.newmanIntNodePoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms newmanIntNodePoly

/--
info: 'Cslib.Analysis.Newman.newmanIntAbsNum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms newmanIntAbsNum

/--
info: 'Cslib.Analysis.Newman.newmanIntAbsDen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms newmanIntAbsDen

/--
info: 'Cslib.Analysis.Newman.abs_sub_newmanIntAbsRat_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_sub_newmanIntAbsRat_le

/--
info: 'Cslib.Analysis.Newman.newmanIntSignNodePoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms newmanIntSignNodePoly

/--
info: 'Cslib.Analysis.Newman.newmanIntSignNum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms newmanIntSignNum

/--
info: 'Cslib.Analysis.Newman.newmanIntSignDen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms newmanIntSignDen

/--
info: 'Cslib.Analysis.Newman.abs_sign_sub_intSignRat_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_sign_sub_intSignRat_le

/--
info: 'Cslib.Analysis.Newman.exp_neg_seven_sqrt_le_sup_abs_sub_rat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exp_neg_seven_sqrt_le_sup_abs_sub_rat

/--
info: 'Cslib.Analysis.Newman.exp_neg_eleven_le_sup_sign_sub_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exp_neg_eleven_le_sup_sign_sub_rat

/--
info: 'Cslib.Analysis.Newman.inv_linear_le_sup_abs_sub_poly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_linear_le_sup_abs_sub_poly

end CslibFrontierTests.Foundations.Analysis.NewmanRational
