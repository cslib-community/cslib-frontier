/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of real_log)

public import CslibFrontier.Tactic.RealLog
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Tests for `real_log` -/

public section

namespace CslibFrontierTests.RealLogTactic

/-- Auxiliary definition used to test `def` unfolding inside `real_log [...]`. -/
noncomputable def testScale (x : ℝ) : ℝ := x ^ (2 : ℝ)

-- Multiplicative / rpow / exp / sqrt / zpow equalities lifted to log-space
example (r_exp r' : ℝ) :
    (2 : ℝ) ^ (-(2 * r_exp)) / ((2 : ℝ) ^ (-r')) ^ 2 = (2 : ℝ) ^ (-(2 * (r_exp - r'))) := by
  real_log
example (B s : ℝ) (hB : 0 < B) :
    B ^ (s / 4) * B ^ (s / 4) = B ^ (s / 2) := by real_log
example (Y ε₀ M : ℝ) :
    (Real.exp (-Y)) ^ (ε₀ * M) = Real.exp (-(ε₀ * M * Y)) := by real_log
example (s L k : ℝ) (hs : 0 < s) (hL : 0 < L) (hk : 0 < k) :
    Real.sqrt 2 * Real.sqrt ((2 * s * L) / k) = 2 * Real.sqrt (s * L / k) := by real_log
example (n : ℝ) (hn : 0 < n) :
    (n ^ (-(1 / 3 : ℝ))) ^ 2 * n = n ^ (1 / 3 : ℝ) := by real_log
example (x : ℝ) (hx : 0 < x) (k : ℤ) :
    x ^ k * x ^ (-k) = 1 := by real_log
example (x y r : ℝ) (hx : 0 < x) (hy : 0 < y) (hr : 0 < 1 - r) (hr0 : r ≠ 0) :
    (x ^ (1 / (1 - r)) * y ^ (1 / r)) ^ r = x ^ (r / (1 - r)) * y := by real_log

-- Direct log-space equalities and inequalities (including prime factoring and nested logs)
example (k : ℕ) :
    Real.log (3 * (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) =
      Real.log 3 + ((k : ℝ) + 1) * Real.log 2 + ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) := by
  real_log
example : Real.log (16 : ℝ) = 4 * Real.log 2 := by real_log
example (hlog2 : Real.log 2 < 1) : Real.log (16 : ℝ) ≤ 4 := by real_log [hlog2]
example (a b : ℝ) (ha : 1 < a) (hab : Real.log a ≤ Real.log b) :
    Real.log (Real.log a) ≤ Real.log (Real.log b) := by
  have := Real.log_pos ha; real_log [hab]

-- Inequalities lifted to log-space with multiplicative hints, transitive positivity, and log signs
example (n ε : ℝ) (hn : 0 < n) (hε : 0 < ε) (hεn : n ^ (-(1 / 3 : ℝ)) ≤ ε) :
    n ^ (1 / 3 : ℝ) ≤ ε ^ 2 * n := by real_log [hεn]
example : Real.exp (5 / 4 : ℝ) ≤ 4 := by real_log [Real.log_two_gt_d9]
example (ℓ₀ ℓ₁ : ℝ) (h : 2 ≤ ℓ₁ - ℓ₀) :
    (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) ≤ 1 / 4 := by real_log
example (m ρ k r_exp : ℝ) (hm0 : 0 < m) (hm : m ≤ (2 : ℝ) ^ (ρ / 3))
    (hexp : ρ / 3 + (k - 2 * r_exp) ≤ -2) :
    m * (2 : ℝ) ^ (k - 2 * r_exp) ≤ 1 / 4 := by real_log [hm]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a < b) :
    a ^ (2 : ℝ) < b ^ (2 : ℝ) := by real_log [h]
example (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Real.sqrt a ≤ Real.sqrt b := by real_log [hab]
example (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (h : a ≤ b ^ (1 / k)) :
    a ^ k ≤ b := by real_log [h]
example (x y : ℝ) (h : Real.exp x ≤ Real.exp y) : x ≤ y := by real_log [h]
example (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) (h : a ≤ b) :
    ((n : ℝ) ^ a) ^ (2 : ℕ) ≤ (n : ℝ) ^ (2 * b) := by
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  real_log [h]

-- Local `let` and `def` unfolding in `[...]`
example (ρ : ℝ) :
    let d := ρ - 8
    (2 : ℝ) ^ (2 * ρ / 3) = (2 : ℝ) ^ (16 / 3 : ℝ) * (2 : ℝ) ^ (2 * d / 3) := by
  intro d; real_log [d]
example (x : ℝ) (hx : 0 < x) : testScale x * x = x ^ (3 : ℝ) := by real_log [testScale]

-- Outer metavariable isolation (goal mvars rejected; context mvar prop hyps cleared safely)
example (a : ℝ) (ha : 0 < a) : ∃ c : ℝ, a ^ (2 : ℝ) = a * a ∧ c = 1 := by
  refine ⟨?c, ?h1, ?h2⟩
  case h1 => real_log
  case c => exact 1
  case h2 => exact rfl
example (a : ℝ) (ha : 0 < a) : ∃ c : ℝ, (c = 1 → a ^ (2 : ℝ) = a * a) ∧ c = 1 := by
  refine ⟨?c, fun _hc => ?h1, ?h2⟩
  case h1 => real_log
  case c => exact 1
  case h2 => exact rfl

-- Negative tests: non-ℝ goals, non-positive bases, false bounds, unresolved goal mvars
example (n : ℕ) : n = n := by
  fail_if_success real_log
  rfl
example (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℝ) := by
  fail_if_success real_log
  rfl

/-- error: real_log: expected an equality or inequality on ℝ, got
  n = m -/
#guard_msgs in
example (n m : ℕ) : n = m := by real_log

/-- error: real_log: goal contains unresolved metavariables -/
#guard_msgs in
example (a : ℝ) (ha : 0 < a) : ∃ c : ℝ, a ^ (2 : ℝ) = c := by
  refine ⟨?_, ?_⟩
  swap
  real_log

/-- error: real_log: could not close goal as a positive multiplicative or log relation on ℝ -/
#guard_msgs in
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a = b := by real_log

/-- error: real_log: could not close goal as a positive multiplicative or log relation on ℝ -/
#guard_msgs in
example (x : ℝ) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by real_log

end CslibFrontierTests.RealLogTactic
