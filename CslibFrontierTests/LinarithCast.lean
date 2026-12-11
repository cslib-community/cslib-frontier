/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Basic.NNReal.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-! # `cast_linarith`: numeric facts in an ordered field -/

namespace CslibFrontierTests.LinarithCast

open scoped NNReal

/-! ### What `linarith` misses -/

-- `linarith` casts `h` to `ℤ`, not to `ℝ`.
example (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b + 1 := by
  fail_if_success linarith
  cast_linarith

/-! ### Comparisons that are cast -/

-- A strict comparison is used as `a + 1 ≤ b`, which `ℝ` does not know from `a < b`.
example (a b : ℕ) (h : a < b) : (a : ℝ) + 1 ≤ b := by cast_linarith

example (a b : ℤ) (h : a < b) : (a : ℝ) + 1 ≤ b := by cast_linarith

example (a b : ℤ) (h : a ≤ b) (x : ℚ) (hx : x ≤ a) : x ≤ b := by cast_linarith

example (a b : ℤ) (h : a = b) (x : ℚ) (hx : x ≤ a) : x ≤ b := by cast_linarith

-- A negated comparison, and a field other than `ℝ`.
example (a b : ℕ) (h : ¬b ≤ a) : (a : ℚ) + 1 ≤ b := by cast_linarith

-- An equation; the casts are pushed through `+` and `*`.
example (a b c : ℕ) (h : a + 2 * b = c) (x : ℝ) (hx : x ≤ a) : x + 2 * b ≤ c := by
  cast_linarith

-- Products stay atoms, as in `linarith`.
example (a b : ℕ) (h : a * b ≤ 4) : (a : ℝ) * b ≤ 4 := by cast_linarith

-- A truncated subtraction stays a cast atom.
example (a b : ℕ) (h : a - b ≤ 3) : ((a - b : ℕ) : ℝ) ≤ 3 := by cast_linarith

-- The goal can be `False`; the field comes from the hypotheses.
example (a b : ℕ) (h : a < b) (x : ℝ) (h₁ : (b : ℝ) ≤ x) (h₂ : x < a + 1) : False := by
  cast_linarith

-- The casts in the field are pushed too: `↑(a + b)` is the sum `↑a + ↑b`.
example (a b : ℕ) (x : ℝ) (h : x ≤ a + b) : x ≤ ((a + b : ℕ) : ℝ) := by
  fail_if_success linarith
  cast_linarith

-- The nonnegativity of a cast natural number is known.
example (n : ℕ) (x : ℝ) (h : x + n ≤ 0) : x ≤ 0 := by cast_linarith

/-! ### Hypothesis lists -/

example (a b : ℕ) (h : a ≤ b) (x : ℝ) (hx : x = a) : x ≤ b := by cast_linarith only [h, hx]

-- Supplied terms are cast too.
example (k n : ℕ) (f : ℕ → ℕ) (hf : ∀ m, f m ≤ 2 * m) (hk : k ≤ n) : (f k : ℝ) ≤ 2 * n := by
  cast_linarith only [hf k, hk]

/-! ### Local definitions -/

-- `set` replaces the cast by a local definition; the two are the same atom.
example (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b + 1 := by
  set x : ℝ := (a : ℝ)
  cast_linarith only [h]

example (V : Type) [Finite V] (k : ℕ) (h : Nat.card V ≤ 2 * k) : (Nat.card V : ℝ) / 2 ≤ k := by
  set n : ℝ := (Nat.card V : ℝ) with hn
  cast_linarith

/-! ### `cast_nlinarith` -/

example (a : ℕ) (h : 2 ≤ a) : (4 : ℝ) ≤ (a : ℝ) ^ 2 := by cast_nlinarith

example (a b : ℕ) (ha : 1 ≤ a) (hb : 3 ≤ b) (x : ℝ) (hx : x ≤ 3) : x ≤ (a : ℝ) * b := by
  cast_nlinarith

/-! ### Attached `!` -/

example (a b : ℕ) (h : a < b) : (a : ℝ) + 1 ≤ b := by cast_linarith! [h]

example (a : ℕ) (h : 2 ≤ a) : (4 : ℝ) ≤ (a : ℝ) ^ 2 := by cast_nlinarith!

/-! ### Preprocessor lists without `natToInt` -/

-- The cast runs after `filterComparisons`, which turns `¬ b ≤ a` into `a < b`.
example (a b : ℤ) (h : ¬ b ≤ a) : (a : ℚ) + 1 ≤ b := by
  cast_linarith (config := { preprocessors :=
    [Mathlib.Tactic.Linarith.filterComparisons, Mathlib.Tactic.Linarith.compWithZero] })

/-! ### Rational, nonnegative-rational, and nonnegative-real casts -/

-- `ℚ → ℝ`: `≤`, `<`, `=`, pushed casts in `ℝ`, `only`, and `cast_nlinarith`.
example (a b : ℚ) (h : a < b) (x : ℝ) (hx : x ≤ a) : x < b := by
  fail_if_success linarith
  cast_linarith only [h, hx]

example (a b : ℚ) (h : a + b = 1) (x : ℝ) (hx : x ≤ ((a + b : ℚ) : ℝ)) : x ≤ 1 := by
  cast_linarith [h]

example (a : ℚ) (h : 0 ≤ a) (x : ℝ) (hx : (a : ℝ) < x) : ((a * a : ℚ) : ℝ) < x ^ 2 := by
  cast_nlinarith only [h, hx]

-- Strict `ℚ` inequalities are not strengthened by `+ 1`.
example (a b : ℚ) (h : a < b) : (a : ℝ) < b := by
  fail_if_success have : (a : ℝ) + 1 ≤ b := by cast_linarith only [h]
  cast_linarith only [h]

-- `ℚ≥0 → ℝ` (and `ℚ≥0` goal discharged from `ℝ` hypotheses; dense `<` is not strengthened).
example (a b : ℚ≥0) (h : a < b) (x : ℝ) (hx : x ≤ a) : x < b := by
  fail_if_success linarith
  fail_if_success have : (a : ℝ) + 1 ≤ b := by cast_linarith only [h]
  cast_linarith only [h, hx]

example (a b : ℚ≥0) (h : (a : ℝ) + 1 ≤ b) : a + 1 ≤ b := by
  cast_linarith only [h]

-- `ℝ≥0 → ℝ` (without `NNRealPreprocessor`): `≤`, `<`, `=`, `only`, `cast_nlinarith`, dense `<`.
example (a b : ℝ≥0) (h : a < b) (x : ℝ) (hx : x ≤ a) : x < b := by
  fail_if_success linarith
  fail_if_success have : (a : ℝ) + 1 ≤ b := by cast_linarith only [h]
  cast_linarith only [h, hx]

example (a b : ℝ≥0) (h : a + b = 1) : (a : ℝ) + b = 1 := by cast_linarith only [h]

example (a b : ℝ≥0) (h : (a : ℝ) + 1 < b) : a + 1 < b := by cast_linarith only [h]

example (κ : ℝ≥0) (h : 0 < κ) (c : ℝ) (hc2 : c ^ 2 = 1 - (κ : ℝ) ^ 2) : c < 1 := by
  fail_if_success cast_linarith only [h, hc2]
  cast_nlinarith only [h, hc2]

/-! ### Reducible wrappers, `let`-bound hypotheses, and standalone `castToField` -/

private abbrev myCast (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)

private noncomputable abbrev myDiv (x : ℝ) : ℝ := x / 2

private abbrev myIneq (a b : ℕ) : Prop := (a : ℝ) ≤ (b : ℝ)

-- Reducible `abbrev` hiding a cast works in `cast_linarith` (alone or beside bare casts) and
-- standalone `castToField`.
example (a b : ℕ) (h : a ≤ b) (x : ℝ) (hx : x ≤ myCast a) : x ≤ (b : ℝ) + 1 := by
  cast_linarith

example (a b c : ℕ) (h : a ≤ b) (x : ℝ) (hx : x + (c : ℝ) ≤ (c : ℝ) + myCast a) :
    x ≤ (b : ℝ) + 1 := by
  cast_linarith

example (a b : ℕ) (h : a ≤ b) (x : ℝ) (hx : x ≤ myCast a) : x ≤ (b : ℝ) + 1 := by
  linarith (config := { preprocessors :=
    [Mathlib.Tactic.Linarith.filterComparisons,
     Mathlib.Tactic.Linarith.castToField,
     Mathlib.Tactic.Linarith.compWithZero] })

-- Reducible `abbrev` hiding a denominator or comparison proposition, and opaque-atom division
-- handled via the `Linarith.linarith` fallback path.
example (b c : ℕ) (h : c ≤ b) (x y z : ℝ) (hx : x ≤ myDiv z) (hy : myDiv z + b ≤ y) :
    x + c ≤ y := by
  cast_linarith

example (f : ℝ → ℝ) (a b : ℕ) (h : a ≤ b) (x : ℝ) (hx : f (1 / 2 + 1 / 2) + (b : ℝ) ≤ x) :
    f 1 + (a : ℝ) ≤ x := by
  cast_linarith

example (a b : ℕ) (h : myIneq a b) (c : ℕ) (hbc : b ≤ c) : (a : ℝ) ≤ c := by
  cast_linarith

-- Nested casts (`ℕ → ℤ → ℝ`, `Fin.val`) and beta-redexes work cleanly.
example (a b : ℕ) (h : a ≤ b) (x : ℝ) (hx : x ≤ (((a + 1 : ℕ) : ℤ) : ℝ)) : x ≤ (b : ℝ) + 1 := by
  cast_linarith

example (n : ℕ) (i : Fin n) (x : ℝ) (hx : x ≤ ((i.val + 1 : ℕ) : ℝ)) :
    x ≤ (i : ℝ) + 1 := by
  cast_linarith

example (a b : ℕ) (h : a ≤ b) (x : ℝ) (hx : x ≤ (fun y : ℝ => y) ((a + 1 : ℕ) : ℝ)) :
    x ≤ (b : ℝ) + 1 := by
  cast_linarith

-- `let`-bound `Prop` hypotheses and `let`-bound numeric variables.
example (a b : ℕ) (hab : a ≤ b) : (a : ℝ) ≤ b + 1 := by
  let h : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  cast_linarith

example (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b + 1 := by
  let k : ℕ := a
  have hk : k ≤ b := h
  cast_linarith

-- Standalone `castToField` on combined `ℚ` and `ℝ` comparisons (pushing casts inside `ℚ` first).
example (a b : ℕ) (q : ℚ) (hq : ((a + b : ℕ) : ℚ) ≤ q) (x : ℝ) (hx : (q : ℝ) ≤ x) :
    (a : ℝ) + b ≤ x := by
  linarith (config := { preprocessors :=
    [Mathlib.Tactic.Linarith.filterComparisons,
     Mathlib.Tactic.Linarith.castToField,
     Mathlib.Tactic.Linarith.compWithZero] })

/-! ### Failures and other types -/

-- A nonlinear fact about the naturals is not derived.
example (a : ℕ) : (a : ℝ) ≤ (a : ℝ) ^ 2 := by
  fail_if_success cast_linarith
  exact_mod_cast Nat.le_self_pow two_ne_zero a

-- Without an ordered field, it is `linarith`.
example (a b : ℕ) (h : a < b) : a + 1 ≤ b := by cast_linarith

end CslibFrontierTests.LinarithCast
