/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.NatBound

/-! # Tests for `nat_bound` -/

set_option linter.privateModule false

namespace CslibFrontierTests.NatBound

-- Verify `CslibFrontier.Tactic.NatBound` transitively imports `Cslib.Init`.
set_option linter.hashCommand false in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  unless env.allImportedModuleNames.contains `Cslib.Init do
    throwError "expected `Cslib.Init` in transitive imports of `CslibFrontier.Tactic.NatBound`"

/-! ## Power normalization and exponent arithmetic -/

example (ll d b : ℕ) (hmul : d * (2 * ll + 4) ≤ b) :
    (2 ^ (ll + 1)) ^ d * (2 ^ (ll + 2)) ^ d * 2 ^ d ≤ 2 ^ b := by
  nat_bound

example (p r k : ℕ) (hp : p ≤ 16 * r ^ 2) (hk : k ≤ 5 * r ^ 2) :
    4 * p ^ 2 * r ^ 4 * k ≤ 5120 * (2 * r) ^ 10 := by
  nat_bound

example (M b σ : ℕ) (hM : 0 < M) (hb : 0 < b) (hσ : 5 * σ ≤ b) :
    3 * 2 ^ 25 * (M ^ 3 * b ^ 6) * (2 ^ (4 * b)) ^ 9 * 16 ^ σ * 2 ^ σ <
      2 ^ 27 * M ^ 3 * b ^ 6 * 2 ^ (37 * b) := by
  nat_bound

/-! ## Constant absorption and sum-of-products domination -/

example (n K d : ℕ) (hK1 : 1 ≤ K) (hn : n ≤ 2 ^ K) (hK : K ≤ 2 ^ K) (hd : d ≤ 2 ^ K) :
    8 * (16 * n * (40 * K * d + 2)) ≤ 3 * 2 ^ (20 * K) := by
  nat_bound

example (N q r' : ℕ) (hN : N ≤ 2 ^ (3 * r')) (hq : q ≤ 2 ^ (r' + 2)) (hq_le : q ≤ 12 * r' + 8) :
    N * q + 2 ^ q ≤ 2 ^ (12 * r' + 9) := by
  nat_bound

example (k Cv b S : ℕ) (hS : 0 < S) (hb : b + 1 ≤ S) :
    (3 * k) * (2 * (Cv * (b + 1) + 2) + 1) ≤ 15 * ((k + 1) * (Cv + 4) * S) := by
  nat_bound

example (c ell : ℕ) (hc : 1 ≤ c) (hell : 1 ≤ ell) :
    2 * c * (2 * c + ell) + 3 * c ≤ 6 * c ^ 2 * ell + 3 * c * ell := by
  nat_bound

/-! ## Division reductions, strict `<`, excess RHS factors, and hints -/

example (k r ell m : ℕ) (hell : 0 < ell) (hden : 160 * ell ≤ 2 ^ (r + 16))
    (hexp : k + (r + 16) ≤ ell - 1) (hm : 2 ^ (ell - 1) ≤ m) :
    2 ^ k ≤ m / (160 * ell) := by
  nat_bound

example (P I B : ℕ) (hP : P < 2 ^ B) (hI : I ≤ 2 ^ B) :
    P * I < 2 ^ (2 * B) := by
  nat_bound

example (b D Y : ℕ) (hY : 0 < Y) :
    (b + 1) ^ D ≤ (b + 1) ^ D * Y ∧ Y ≤ (b + 1) ^ D * Y :=
  ⟨by nat_bound, by nat_bound⟩

example (a b c d : ℕ) (f : ℕ → ℕ) (hf : ∀ x, f x ≤ x ^ 2) :
    a * f b * c ≤ a * b ^ 2 * (c * (d + 1)) := by
  nat_bound [hf b]

/-! ## Safety: outer-metavariable isolation and non-`ℕ` error guards -/

-- Unassigned outer metavariables `?w` in hypotheses or the goal itself must NOT be assigned.
example (k m : ℕ) :
    ∃ w : ℕ, (k ≤ w → 2 ^ k * 2 ^ m ≤ 2 ^ (k + m + 1)) ∧ w = 42 := by
  apply Exists.intro
  · constructor
    · intro _
      nat_bound
    · rfl

example (k : ℕ) : ∃ w : ℕ, 2 ^ k ≤ w ∧ w = 2 ^ k + 7 := by
  apply Exists.intro
  · constructor
    · fail_if_success nat_bound
      exact Nat.le_add_right _ 7
    · rfl

-- Non-`ℕ` goals (`ℤ`, `Prop`) must fail cleanly without `AppBuilder` errors.
/-- error: nat_bound expects a `ℕ` inequality (`≤` or `<`), got
  a ≤ b -/
#guard_msgs in
example (a b : ℤ) (h : a ≤ b) : a ≤ b := by
  nat_bound

/-- error: nat_bound expects a `ℕ` inequality (`≤` or `<`), got
  True -/
#guard_msgs in
example : True := by
  nat_bound

-- Unprovable `ℕ` inequalities fail cleanly without leaving partial goals.
example (a b : ℕ) (h : a ≤ b) : a ≤ b := by
  fail_if_success
    have : 2 * b ≤ a := by nat_bound
  exact h

-- Heterogeneous operations and custom local `ℕ` instances must be rejected cleanly (no
-- `AppBuilder` crash or kernel-rejected proof on false goals).
section ExoticInstances

local instance : HMul Bool ℕ ℕ := ⟨fun b n => if b then n + 1 else n⟩
/-- error: nat_bound could not prove
  true * a ≤ b -/
#guard_msgs in
example (a b : ℕ) (h : a ≤ b) : true * a ≤ b := by
  nat_bound

end ExoticInstances

section ExoticLE

local instance (priority := high) : LE ℕ := ⟨fun a b => Nat.le b a⟩
/-- error: nat_bound expects a `ℕ` inequality (`≤` or `<`), got
  1 ≤ 2 -/
#guard_msgs in
example : 1 ≤ 2 := by
  nat_bound

end ExoticLE

section ExoticPow

local instance (priority := high) : HPow ℕ ℕ ℕ := ⟨fun a _ => a⟩
/-- error: nat_bound could not prove
  2 ^ a * 2 ^ b ≤ 2 ^ (a + b) -/
#guard_msgs in
example (a b : ℕ) : 2 ^ a * 2 ^ b ≤ 2 ^ (a + b) := by
  nat_bound

end ExoticPow

section ExoticDiv

local instance (priority := high) : HDiv ℕ ℕ ℕ := ⟨fun x _ => x + 10⟩
/-- error: nat_bound could not prove
  a / 2 ≤ a -/
#guard_msgs in
example (a : ℕ) : a / 2 ≤ a := by
  nat_bound

end ExoticDiv

end CslibFrontierTests.NatBound
