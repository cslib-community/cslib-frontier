/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Khrapchenko
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Shared Internal Helpers for Håstad's Shrinkage Proof

Internal induction, small-`q` threshold, and real-logarithm helpers shared privately across
`SizeTail`, `Internal.BadCases`, `Internal.ExcessSize`, and `HastadShrinkage`.

## Main definitions

- `Cslib.Circuits.Formula.Hastad.Internal.hastadThresh`: the small-`q` threshold quantity
  `2 q √(L log₂ L)`.

## Main results

- `Cslib.Circuits.Formula.Hastad.Internal.dmFormula_noConst_ind_ordered`: strong induction on
  constant-free `DMFormula` leaf size for duality- and `and`-commutativity-invariant predicates.
- `Cslib.Circuits.Formula.Hastad.Internal.hastadThresh_mono`: monotonicity of `hastadThresh` in
  the leaf count `L`.
- `Cslib.Circuits.Formula.Hastad.Internal.one_le_logb_two`,
  `Cslib.Circuits.Formula.Hastad.Internal.logb_two_mul`, and
  `Cslib.Circuits.Formula.Hastad.Internal.sqrt_le_mul_sqrt`: elementary base-2 logarithm and
  square-root scaling bounds.

## References

- [Hastad1998] J. Håstad, *The shrinkage exponent of De Morgan formulas is 2*,
  SIAM J. Comput. 27(1), 48–64 (1998).
-/

public section

namespace Cslib.Circuits.Formula.Hastad.Internal

open Cslib.Circuits.Formula.Hastad

/-- Håstad's small-`q` threshold quantity `2 q √(L log₂ L)`. -/
noncomputable abbrev hastadThresh (p : ℝ) (L : ℕ) : ℝ :=
  2 * qParam p * Real.sqrt ((L : ℝ) * Real.logb 2 (L : ℝ))

/-- Strong induction on constant-free `DMFormula` leaf size for predicates preserved by duality
and `and`-commutativity, reducing the step to ordered conjunctions `ψ₁.and ψ₂` with
`ψ₁.leafSize ≤ ψ₂.leafSize`. -/
theorem dmFormula_noConst_ind_ordered {n : ℕ} {P : DMFormula n → Prop}
    (hdual : ∀ φ : DMFormula n, P φ.dual → P φ)
    (hcomm : ∀ φ₁ φ₂ : DMFormula n, P (φ₂.and φ₁) → P (φ₁.and φ₂))
    (hlit : ∀ i neg, P (.lit i neg))
    (hand : ∀ ψ₁ ψ₂ : DMFormula n, ψ₁.NoConst → ψ₂.NoConst → ψ₁.leafSize ≤ ψ₂.leafSize →
      (∀ χ : DMFormula n, χ.NoConst → χ.leafSize < (ψ₁.and ψ₂).leafSize → P χ) → P (ψ₁.and ψ₂))
    {φ : DMFormula n} (hφ : φ.NoConst) : P φ := by
  induction hN : φ.leafSize using Nat.strong_induction_on generalizing φ with
  | _ N ih =>
    subst hN
    have step_and : ∀ {ψ₁ ψ₂ : DMFormula n}, ψ₁.NoConst → ψ₂.NoConst →
        (ψ₁.and ψ₂).leafSize = φ.leafSize → P (ψ₁.and ψ₂) := by
      intro ψ₁ ψ₂ h₁ h₂ hsz
      have hih : ∀ χ : DMFormula n, χ.NoConst → χ.leafSize < (ψ₁.and ψ₂).leafSize → P χ :=
        fun χ hχ hlt => ih χ.leafSize (hsz ▸ hlt) hχ rfl
      rcases le_or_gt ψ₁.leafSize ψ₂.leafSize with h12 | h21
      · exact hand ψ₁ ψ₂ h₁ h₂ h12 hih
      · refine hcomm ψ₁ ψ₂ (hand ψ₂ ψ₁ h₂ h₁ h21.le fun χ hχ hlt => hih χ hχ ?_)
        simp only [DMFormula.leafSize] at hlt ⊢
        omega
    cases φ with
    | const _ => exact hφ.elim
    | lit i neg => exact hlit i neg
    | and φ₁ φ₂ => exact step_and hφ.1 hφ.2 rfl
    | or φ₁ φ₂ =>
      refine hdual _ ?_
      rw [DMFormula.dual_or]
      exact step_and (DMFormula.noConst_dual.mpr hφ.1) (DMFormula.noConst_dual.mpr hφ.2)
        (by simp [DMFormula.leafSize])

/-- For `2 ≤ x`, `1 ≤ log₂ x`. -/
theorem one_le_logb_two {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
  simpa using hx

/-- For positive `x`, `log₂ (2 * x) = 1 + log₂ x`. -/
theorem logb_two_mul {x : ℝ} (hx : 0 < x) : Real.logb 2 (2 * x) = 1 + Real.logb 2 x := by
  rw [Real.logb_mul two_ne_zero hx.ne', Real.logb_self_eq_one one_lt_two]

/-- Square-root scaling: if `0 ≤ c`, `0 ≤ b`, and `a ≤ c ^ 2 * b`, then `√a ≤ c * √b`. -/
theorem sqrt_le_mul_sqrt {a b c : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (h : a ≤ c ^ 2 * b) :
    Real.sqrt a ≤ c * Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hb]
  exact h

/-- Monotonicity of `hastadThresh p L ≤ 1` in the leaf count `L`. -/
theorem hastadThresh_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {M N : ℕ}
    (h1 : 1 ≤ M) (hMN : M ≤ N) (hq : hastadThresh p N ≤ 1) : hastadThresh p M ≤ 1 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h1
  have hMNr : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hMNr
  have hprod := mul_le_mul hMNr hlog (Real.logb_nonneg one_lt_two hM1) (Nat.cast_nonneg N)
  have hq0 := qParam_nonneg hp0 hp1
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by positivity)).trans hq

end Cslib.Circuits.Formula.Hastad.Internal
