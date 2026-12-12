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

set_option linter.privateModule false

namespace CslibFrontierTests.RealLogTactic

/-- Auxiliary definition used to test `def` unfolding inside `real_log [...]`. -/
private noncomputable def testScale (x : ℝ) : ℝ := x ^ (2 : ℝ)

/-- Non-reducible positive constant used for `SideCache` hint-coherence regressions. -/
private noncomputable def testVal : ℝ := Real.exp 1

private theorem testVal_pos : 0 < testVal := Real.exp_pos 1

private theorem testVal_hint_log :
    0 < testVal + Real.log (testVal * 2) - Real.log (testVal * 2) := by
  simpa using testVal_pos

/-- Reducible `ℝ` alias used to test `isOrderProp` / `collectHypTiers` fallback. -/
private abbrev TestReal := ℝ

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
example (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) (h : a ≤ b) :
    ((n : ℝ) ^ a) ^ (2 : ℕ) ≤ (n : ℝ) ^ (2 * b) := by
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  real_log [h]

-- Local `let` and `def` unfolding in `[...]`, plus shadowed local `HMul` resilience
example (ρ : ℝ) :
    let d := ρ - 8
    (2 : ℝ) ^ (2 * ρ / 3) = (2 : ℝ) ^ (16 / 3 : ℝ) * (2 : ℝ) ^ (2 * d / 3) := by
  intro d; real_log [d]
example (x : ℝ) (hx : 0 < x) : testScale x * x = x ^ (3 : ℝ) := by real_log [testScale]
example : Real.log (16 : ℝ) = 4 * Real.log 2 := by
  let _inst : HMul ℝ ℝ ℝ := ⟨fun x y => -(x * y)⟩
  real_log

-- Structural `pow_nonneg`, `SideCache` coherence, tiered `linarith`, log signs, and `let` logs
example (a b : ℝ) (_ha : 0 ≤ a) (hb : 0 < b) :
    Real.log ((b + a ^ (2 : ℕ)) * 2) = Real.log (b + a ^ (2 : ℕ)) + Real.log 2 := by real_log
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    (b + a ^ (3 : ℕ)) ^ (2 : ℝ) = (b + a ^ (3 : ℕ)) * (b + a ^ (3 : ℕ)) := by real_log
example : Real.log (testVal * 2) = Real.log testVal + Real.log 2 := by
  real_log [testVal_hint_log]
example (b : ℝ) (_hb : 0 < b) (_h1 : Real.log (testVal * 2) = Real.log b) :
    Real.log (testVal * 2) = Real.log testVal + Real.log 2 := by
  real_log [_h1, testVal_pos]
example (b : ℝ) (_hb : 0 < b) (_h1 : Real.log (testVal ^ (2 : ℝ)) = Real.log b) :
    testVal ^ (2 : ℝ) = testVal * testVal := by
  real_log [_h1, testVal_pos]
example (a b : ℝ) (h : Real.log a ≥ Real.log b ∧ True) : Real.log b ≤ Real.log a := by real_log
example (a b : ℝ) (h : ¬ (Real.log a > Real.log b)) : Real.log a ≤ Real.log b := by real_log
example (a b : ℝ) (h : Real.log a ≥ 1 ∧ Real.log b ≥ 1) : 2 ≤ Real.log a + Real.log b := by real_log
example (a b : ℝ) (h : @LE.le TestReal inferInstance (Real.log a) (Real.log b)) :
    Real.log a + 1 ≤ Real.log b + 1 := by real_log
example (b c x y : ℝ) (hb : 1 < b) (_hc : 1 < c) (_h0 : 0 ≤ Real.log b) (hxy : x < y) :
    x * Real.log b + Real.log c < y * Real.log b + Real.log c := by real_log
example (a x y : ℝ) (_h1 : 1 ≤ a) (h2 : 1 + 1 ≤ a) (hxy : x ≤ y * Real.log a) :
    x / Real.log a ≤ y := by real_log
example (b x y z : ℝ) (hb : 0 < b) (hx : 1 < x) (hxb : x - b ≤ 0) (hyz : y ≤ z) :
    b ^ y ≤ b ^ z := by real_log
example (x y : ℝ) (hxy : x ≤ y) :
    x * Real.log (3 - 2 : ℝ) ≤ y * Real.log (3 - 2 : ℝ) := by real_log
example (x : ℝ) : let L := Real.log 4; L ≤ x → Real.log 4 ≤ x := by
  intro L h; real_log
example (a : ℝ) (f : (0 < a → ℝ) → ℝ) :
    Real.log 2 + f (fun _ : 0 < a => Real.log (a * 2)) + f (fun _ : 0 < a => Real.log (a * 3)) =
    Real.log 2 + f (fun _ : 0 < a => Real.log a + Real.log 2) +
      f (fun _ : 0 < a => Real.log a + Real.log 3) := by real_log
example (a : ℝ) (f : (0 < a → ℝ) → ℝ) :
    Real.log (a * 2) + f (fun _ : 0 < a => Real.log (a * 3)) =
    Real.log (a * 2) + f (fun _ : 0 < a => Real.log a + Real.log 3) := by real_log
example (a b x y : ℝ) (ha : 1 < a) (hb : 1 < b) (hxy : x < y) :
    x * (Real.log a + Real.log b) < y * (Real.log a + Real.log b) := by real_log
example (a b c : ℝ) (hc : 1 < c) (h : Real.log a / Real.log c ≤ Real.log b / Real.log c) :
    Real.log a ≤ Real.log b := by real_log [h]

-- Outer metavariable isolation:
-- (1) `clearMVarPropHyps` clears contradictory mvar hyps so `linarith` cannot depend on `?c`
example (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, (0 < c → c < 0 → a ^ (2 : ℝ) ≤ a * a) ∧ c = 1 := by
  refine ⟨?c, fun _h1 _h2 => ?h1, ?h2⟩
  case h1 => real_log
  case c => exact 1
  case h2 => exact rfl

-- (2) `!pf.hasMVar` rejects a `ring` proof referencing `?c` unfolded from `let d := ?c`
example : ∃ c : ℝ, (let d := c; Real.log d + Real.log d = 2 * Real.log d) ∧ c = 2 := by
  refine ⟨?c, ?h1, ?h2⟩
  case h1 =>
    intro d
    fail_if_success real_log [d]
    ring
  case c => exact 2
  case h2 => exact rfl

-- (3) Outer `withNewMCtxDepth` prevents `assumption` from assigning natural outer mvar `?c := 1`
example (a : ℝ) (_ha : 0 < a) (_h1a : 0 < (1 : ℝ) * a) (_ha1 : 0 < a * (1 : ℝ)) : True := by
  have h : ∀ {c : ℝ}, (let d := c; c = 1 → d * a = a * 1) → c = 2 → True := fun _ _ => trivial
  apply h
  · intro d h1
    fail_if_success real_log [d]
    simp [d, h1, mul_comm]
  · rfl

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

-- Exotic `LE ℝ` / `LT ℝ` instances in goals and hints (explicit and shadowed `letI`)
/-- error: real_log: expected an equality or inequality on ℝ, got
  a ^ 2 ≤ a * a -/
#guard_msgs in
example (a : ℝ) (ha : 0 < a) : @LE.le ℝ ⟨fun x y => x < y⟩ (a ^ (2 : ℝ)) (a * a) := by real_log

/-- error: real_log: expected an equality or inequality on ℝ, got
  a ^ 2 ≤ a * a -/
#guard_msgs in
example (a : ℝ) (ha : 0 < a) :
    letI : LE ℝ := ⟨fun x y => x < y⟩; a ^ (2 : ℝ) ≤ a * a := by real_log

/-- error: real_log: expected an equality or inequality on ℝ, got
  a ^ 2 < a * a -/
#guard_msgs in
example (a : ℝ) (ha : 0 < a) : @LT.lt ℝ ⟨fun x y => y < x⟩ (a ^ (2 : ℝ)) (a * a) := by real_log

/-- error: real_log: expected hint to be an equality or inequality on ℝ, got
  a ≤ b -/
#guard_msgs in
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : @LE.le ℝ ⟨fun x y => y ≤ x⟩ a b) :
    a ^ (2 : ℝ) ≤ b ^ (2 : ℝ) := by real_log [h]

/-- error: real_log: expected hint to be an equality or inequality on ℝ, got
  a < b -/
#guard_msgs in
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : @LT.lt ℝ ⟨fun x y => y < x⟩ a b) :
    a ^ (2 : ℝ) < b ^ (2 : ℝ) := by real_log [h]

-- Exotic arithmetic instances and heterogeneous `ℕ × ℝ` ops fail cleanly (no stdout/kernel errors)
/-- error: real_log: could not close goal as a positive multiplicative or log relation on ℝ -/
#guard_msgs in
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    @HMul.hMul ℝ ℝ ℝ ⟨fun x y => -(x * y)⟩ a b = a * b := by real_log

/-- error: real_log: expected an equality or inequality on ℝ, got
  a / b = a / b -/
#guard_msgs in
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    @HDiv.hDiv ℝ ℝ ℝ ⟨fun x y => -(x / y)⟩ a b = a / b := by real_log

/-- error: real_log: expected an equality or inequality on ℝ, got
  a⁻¹ = a⁻¹ -/
#guard_msgs in
example (a : ℝ) (ha : 0 < a) :
    @Inv.inv ℝ ⟨fun x => -x⁻¹⟩ a = a⁻¹ := by real_log

/-- error: real_log: could not close goal as a positive multiplicative or log relation on ℝ -/
#guard_msgs in
example (a : ℝ) (ha : 0 < a) :
    @HPow.hPow ℝ ℝ ℝ ⟨fun x y => -(x ^ y)⟩ a (2 : ℝ) = a * a := by real_log

/-- error: real_log: could not close goal as a positive multiplicative or log relation on ℝ -/
#guard_msgs in
example (n : ℕ) (a : ℝ) (ha : 0 < a) :
    @HMul.hMul ℕ ℝ ℝ ⟨fun k x => (k : ℝ) * x⟩ n a = (n : ℝ) * a := by real_log

/-- error: real_log: could not close goal as a positive multiplicative or log relation on ℝ -/
#guard_msgs in
example (n : ℕ) (a : ℝ) (ha : 0 < a) :
    @HPow.hPow ℕ ℝ ℝ ⟨fun k x => (k : ℝ) ^ x⟩ n a = (n : ℝ) ^ a := by real_log

-- Hint elaboration hygiene: unknown identifiers and unresolved hint mvars fail with one clean error
/-- error: Unknown identifier `unknownId` -/
#guard_msgs in
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) :
    a ^ (2 : ℝ) ≤ b ^ (2 : ℝ) := by real_log [h, unknownId]

/-- error: Unknown identifier `unknownId` -/
#guard_msgs in
example : Real.log (16 : ℝ) = 4 * Real.log 2 := by real_log [unknownId]

/-- error: real_log: hint contains unresolved metavariables -/
#guard_msgs in
example (a : ℝ) (ha : 0 < a) : a ^ (2 : ℝ) = a * a := by real_log [_]

/-- error: real_log: hint contains unresolved metavariables -/
#guard_msgs in
example (a : ℝ) (ha : 0 < a) : ∃ c : ℝ, (c = 1 → a ^ (2 : ℝ) = a * a) ∧ c = 1 := by
  refine ⟨?c, fun hc => ?h1, ?h2⟩
  case h1 => real_log [hc]
  case c => exact 1
  case h2 => exact rfl

end CslibFrontierTests.RealLogTactic
