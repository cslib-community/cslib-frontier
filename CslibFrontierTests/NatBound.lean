/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.NatBound
import Mathlib.Algebra.Notation.Defs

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
    (2 ^ (ll + 1)) ^ d * (2 ^ (ll + 2)) ^ d * 2 ^ d ≤ 2 ^ b := by nat_bound

example (p r k : ℕ) (hp : p ≤ 16 * r ^ 2) (hk : k ≤ 5 * r ^ 2) :
    4 * p ^ 2 * r ^ 4 * k ≤ 5120 * (2 * r) ^ 10 := by nat_bound

example (M b σ : ℕ) (hM : 0 < M) (hb : 0 < b) (hσ : 5 * σ ≤ b) :
    3 * 2 ^ 25 * (M ^ 3 * b ^ 6) * (2 ^ (4 * b)) ^ 9 * 16 ^ σ * 2 ^ σ <
      2 ^ 27 * M ^ 3 * b ^ 6 * 2 ^ (37 * b) := by nat_bound

/-! ## Constant absorption and sum-of-products domination -/

example (n K d : ℕ) (hK1 : 1 ≤ K) (hn : n ≤ 2 ^ K) (hK : K ≤ 2 ^ K) (hd : d ≤ 2 ^ K) :
    8 * (16 * n * (40 * K * d + 2)) ≤ 3 * 2 ^ (20 * K) := by nat_bound

example (N q r' : ℕ) (hN : N ≤ 2 ^ (3 * r')) (hq : q ≤ 2 ^ (r' + 2)) (hq_le : q ≤ 12 * r' + 8) :
    N * q + 2 ^ q ≤ 2 ^ (12 * r' + 9) := by nat_bound

example (k Cv b S : ℕ) (hS : 0 < S) (hb : b + 1 ≤ S) :
    (3 * k) * (2 * (Cv * (b + 1) + 2) + 1) ≤ 15 * ((k + 1) * (Cv + 4) * S) := by nat_bound

example (c ell k : ℕ) (hc : 1 ≤ c) (hell : 1 ≤ ell) :
    2 * c * (2 * c + ell) * 2 ^ k + 3 * c * 2 ^ k ≤ (6 * c ^ 2 * ell + 3 * c * ell) * 2 ^ k := by
  nat_bound

/-! ## Division reductions, strict `<`, excess RHS factors, hints, and multi-goal stacks -/

example (k r ell m : ℕ) (hell : 0 < ell) (hden : 160 * ell ≤ 2 ^ (r + 16))
    (hexp : k + (r + 16) ≤ ell - 1) (hm : 2 ^ (ell - 1) ≤ m) :
    2 ^ k ≤ m / (160 * ell) := by nat_bound

example (P I B : ℕ) (hP : P < 2 ^ B) (hI : I ≤ 2 ^ B) : P * I < 2 ^ (2 * B) := by nat_bound

example (b D Y : ℕ) (hY : 0 < Y) :
    (b + 1) ^ D ≤ (b + 1) ^ D * Y ∧ Y ≤ (b + 1) ^ D * Y :=
  ⟨by nat_bound, by nat_bound⟩

example (a b c d : ℕ) (f : ℕ → ℕ) (hf : ∀ x, f x ≤ x ^ 2) :
    a * f b * c ≤ a * b ^ 2 * (c * (d + 1)) := by nat_bound [hf b]

example (a b c : ℕ) (h : a + b ≤ c) : 3 * 2 ^ a * 2 ^ b ≤ 2 ^ (c + 2) ∧ True := by
  constructor
  · nat_bound
  · trivial

example (a b c : ℕ) (h : a + b ≤ c) (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n) :
    3 * 2 ^ a * 2 ^ b ≤ 2 ^ (c + 2) ∧ f a ≤ a := by
  constructor <;> try nat_bound
  exact hf a

/-! ## Safety: outer-metavariable isolation, hint errors, and non-`ℕ` goals -/

example (k m : ℕ) : ∃ w : ℕ, (k ≤ w → 2 ^ k * 2 ^ m ≤ 2 ^ (k + m + 1)) ∧ w = 42 := by
  apply Exists.intro
  · constructor
    · intro _; nat_bound
    · rfl

example (k : ℕ) : ∃ w : ℕ, 2 ^ k ≤ w ∧ w = 2 ^ k + 7 := by
  apply Exists.intro
  · constructor
    · fail_if_success nat_bound
      exact Nat.le_add_right (2 ^ k) 7
    · rfl

example (k : ℕ) (_g : ∀ x, k ≤ x → x = 5 → 1 ≤ 2) :
    ∃ w : ℕ, (k ≤ w → 2 ^ k ≤ 2 ^ (k + 1)) ∧ w = 42 := by
  apply Exists.intro
  · constructor
    · intro hkw
      fail_if_success nat_bound [_g _ hkw rfl]
      fail_if_success
        have : 2 ^ k ≤ 0 := by nat_bound [_g _ hkw rfl]
      nat_bound
    · rfl

example (k : ℕ) (_g : ∀ x, k ≤ x → 1 ≤ 2) :
    ∃ w : ℕ, (k ≤ w → 2 ^ k ≤ 2 ^ (k + 1)) ∧ w = 42 := by
  apply Exists.intro
  · constructor
    · intro hkw
      nat_bound [hkw, _g _ hkw]
    · rfl

/-- error: nat_bound could not prove
  2 ^ k ≤ 0 -/
#guard_msgs in
example (k : ℕ) : 2 ^ k ≤ 0 := by nat_bound [show 2 ^ k ≤ 0 from bogusIdent]

/-- error: nat_bound expects a `ℕ` inequality (`≤` or `<`), got
  a ≤ b -/
#guard_msgs in
example (a b : ℤ) (h : a ≤ b) : a ≤ b := by nat_bound

/-- error: nat_bound expects a `ℕ` inequality (`≤` or `<`), got
  True -/
#guard_msgs in
example : True := by nat_bound

example (a b : ℕ) (h : a ≤ b) : a ≤ b := by
  fail_if_success
    have : 2 * b ≤ a := by nat_bound
  exact h

/-! ## Safety: huge `Nat.pow`, nested powers, shifts, and non-`Prop` hyps -/

/-- error: nat_bound could not prove
  2 ^ 2 ^ 65 ≤ x -/
#guard_msgs in
example (x : ℕ) : 2 ^ (2 ^ 65) ≤ x := by nat_bound

example (x : ℕ) : x = x := by
  fail_if_success have : 2 ^ 36893488147419103232 ≤ x := by nat_bound
  fail_if_success have : 0 ^ 36893488147419103232 ≤ x := by nat_bound
  fail_if_success have : ((2 ^ 10000) ^ 10000) ^ 10000 ≤ x := by nat_bound
  fail_if_success have : ((((2 ^ 100) ^ 100) ^ 100) ^ 100) ^ 100 ≤ x := by nat_bound
  fail_if_success have : (1 <<< (2 ^ 65)) ≤ x := by nat_bound
  fail_if_success have : (1 <<< 36893488147419103232) ≤ x := by nat_bound
  fail_if_success have : (1 >>> (2 ^ 65)) ≤ x := by nat_bound
  fail_if_success have : (1 >>> 36893488147419103232) ≤ x := by nat_bound
  fail_if_success have : (2 ^ 10000) ^ 2 ≤ 2 ^ (2 * 10000) := by nat_bound
  fail_if_success have : (2 ^ (2 ^ 65)) ^ 2 ≤ 2 ^ (2 * 2 ^ 65) := by nat_bound
  fail_if_success have : 2 ^ 10000 + 2 ^ (5000 + 5000) ≤ 2 * 2 ^ 10000 := by nat_bound
  fail_if_success have : (2 + 0) ^ 10000 * 2 ^ 10000 ≤ 2 ^ 20000 := by nat_bound
  rfl

example (x : ℕ) : 1 ^ 36893488147419103232 * x ≤ x := by nat_bound
example (x : ℕ) (h : x ≤ 2 ^ 65) : 2 ^ x ≤ 2 ^ (2 ^ 65) := by nat_bound
example (n : ℕ) (_ : n ≤ 2 ^ 120 * n) : 2 ^ 120 ≤ 2 ^ 120001 * 240 := by nat_bound
example (x y : ℕ) (_ : 2 ^ (2 ^ 65) ≤ y) : 2 ^ x ≤ 2 ^ (x + 1) := by nat_bound
example (x y : ℕ) (h : 2 ^ (2 ^ 65) ≤ y) (_ : h = h) : 2 ^ x ≤ 2 ^ (x + 1) := by nat_bound
example (x y : ℕ) (h : let k := 2 ^ 65; 2 ^ k ≤ y) (_ : h = h) :
    2 ^ x ≤ 2 ^ (x + 1) := by nat_bound
example (x y : ℕ) (h : 2 ^ (2 ^ 65) ≤ y) : 2 ^ x ≤ 2 ^ (x + 1) := by have _ := h; nat_bound [h]
example (x : ℕ) (_h : ((2 ^ 10000) ^ 10000) ^ 10000 ≤ x) : 2 ^ x ≤ 2 ^ (x + 1) := by nat_bound
example (x : ℕ) (_h : 1 <<< (2 ^ 65) ≤ x) : 2 ^ x ≤ 2 ^ (x + 1) := by nat_bound
example (x : ℕ) (_p : { y : ℕ // 2 ^ (2 ^ 65) ≤ y }) : 2 ^ x ≤ 2 ^ (x + 1) := by nat_bound
example (x : ℕ) (p : { y : ℕ // 2 ^ (2 ^ 65) ≤ y }) :
    let _q := p; 2 ^ x ≤ 2 ^ (x + 1) := by intro; nat_bound
example (x : ℕ) : let big := 2 ^ (2 ^ 65); let _h : big ≤ big := Nat.le_refl big;
    2 ^ x ≤ 2 ^ (x + 1) := by intro _ _; nat_bound
example : (2 ^ (2 ^ 65)) ^ 1 ≤ 2 ^ (2 ^ 65) ∧ (2 ^ (2 ^ 65)) + 0 ≤ 2 ^ (2 ^ 65) :=
  ⟨by nat_bound, by nat_bound⟩
example (x : ℕ) : 2 ^ (2 ^ 65) * 2 ^ x ≤ 2 ^ (2 ^ 65 + x) := by nat_bound
example : 2 ^ 10000 ≤ 2 ^ (5000 + 5000) ∧ (2 ^ 10000) ^ 2 ≤ 2 ^ (2 * 10000) := by
  constructor <;> try nat_bound
  exact Nat.le_of_eq (by generalize (10000 : ℕ) = k; rw [← Nat.pow_mul, Nat.mul_comm])
example : 2 ^ (2 ^ 65) ≤ 2 ^ (2 ^ 65 + 0) ∧ (2 + 0) ^ 10000 ≤ 2 ^ 10000 :=
  ⟨by nat_bound, by nat_bound⟩
example (a : ℕ) (h : a ≤ 2) : a ^ 10000 ≤ 2 ^ (5000 + 5000) ∧ 2 * (2 + 0) ^ 10000 ≤ 2 ^ 10001 :=
  ⟨by nat_bound, by nat_bound⟩
example (_h : 2 + 0 ≤ 3) (h2 : 2 ^ 65 + 0 ≤ 2 ^ 66) :
    2 ^ 10000 ≤ 3 ^ 10000 ∧ 2 ^ (2 ^ 65) ≤ 2 ^ (2 ^ 66) := ⟨by nat_bound, by nat_bound⟩
example (x : ℕ) (h : 2 ^ 10000 ≤ x) : 2 ^ (5000 + 5000) ≤ x := by nat_bound

/-! ## Safety: heterogeneous and exotic local `ℕ` instances -/

section HetOps
local instance : HMul Bool ℕ ℕ := ⟨fun b n => if b then n + 1 else n⟩
local instance : HAdd Bool ℕ ℕ := ⟨fun b n => if b then n + 1 else n⟩
local instance : HDiv Bool ℕ ℕ := ⟨fun b n => if b then n + 1 else n⟩
local instance : HPow Bool ℕ ℕ := ⟨fun b n => if b then n + 1 else n⟩
/-- error: nat_bound could not prove
  true * a ≤ b -/
#guard_msgs in
example (a b : ℕ) (h : a ≤ b) : true * a ≤ b := by nat_bound
example (a b : ℕ) (_h : a ≤ b) : True := by
  fail_if_success have : true + a ≤ b := by nat_bound
  fail_if_success have : true / a ≤ b := by nat_bound
  fail_if_success have : true ^ a ≤ b := by nat_bound
  trivial
end HetOps

section ExoticOfNat
local instance (priority := high) : OfNat ℕ 0 := ⟨5⟩
/-- error: nat_bound could not prove
  0 ≤ 1 -/
#guard_msgs in
example : (0 : ℕ) ≤ 1 := by nat_bound
end ExoticOfNat

example : let _ : OfNat ℕ 0 := ⟨5⟩; True := by
  intro; fail_if_success (have : (0 : ℕ) ≤ 1 := by nat_bound)
  trivial

section ExoticZeroOne
local instance (priority := high) : Zero ℕ := ⟨5⟩
local instance (priority := high) : One ℕ := ⟨5⟩
example : True := by
  fail_if_success have : @Zero.zero ℕ _ ≤ 1 := by nat_bound
  fail_if_success have : @One.one ℕ _ ≤ 2 := by nat_bound
  trivial
end ExoticZeroOne

section ExoticHAdd
local instance (priority := high) : HAdd ℕ ℕ ℕ := ⟨fun a b => Nat.add (Nat.add a b) 1000⟩
/-- error: nat_bound could not prove
  a + b ≤ 2 ^ (k + 1) -/
#guard_msgs in
example (a b k : ℕ) (ha : a ≤ 2 ^ k) (hb : b ≤ 2 ^ k) : a + b ≤ 2 ^ (k + 1) := by nat_bound
end ExoticHAdd

example (a b k : ℕ) (ha : a ≤ 2 ^ k) (hb : b ≤ 2 ^ k) :
    let _ : HAdd ℕ ℕ ℕ := ⟨fun x y => x + y + 1000⟩; a + b = a + b := by
  intro; have _ := ha; have _ := hb
  fail_if_success have : a + b ≤ 2 ^ (k + 1) := by nat_bound
  rfl

section ExoticHAddCanonical
local instance (priority := high) : HAdd ℕ ℕ ℕ := ⟨fun a b => Nat.mul a b⟩
example (a b : ℕ) : 2 ^ a * 2 ^ b ≤ 2 ^ (Nat.add a b) := by nat_bound
end ExoticHAddCanonical

section ExoticOther
local instance (priority := high) : LE ℕ := ⟨fun a b => Nat.le b a⟩
local instance (priority := high) : LT ℕ := ⟨fun a b => Nat.lt b a⟩
/-- error: nat_bound expects a `ℕ` inequality (`≤` or `<`), got
  1 ≤ 2 -/
#guard_msgs in
example : 1 ≤ 2 := by nat_bound
example : True := by
  fail_if_success have : 1 < 2 := by nat_bound
  trivial
end ExoticOther

section ExoticArith
local instance (priority := high) : HPow ℕ ℕ ℕ := ⟨fun a _ => a⟩
local instance (priority := high) : HDiv ℕ ℕ ℕ := ⟨fun x _ => x + 10⟩
local instance (priority := high) : HMul ℕ ℕ ℕ := ⟨fun a b => Nat.add a b⟩
local instance (priority := high) : HSub ℕ ℕ ℕ := ⟨fun a b => Nat.add a b⟩
example (a b : ℕ) : a + b = a + b := by
  fail_if_success have : 2 ^ a * 2 ^ b ≤ 2 ^ (a + b) := by nat_bound
  fail_if_success have : a / 2 ≤ a := by nat_bound
  fail_if_success have : a * b ≤ b * a := by nat_bound
  fail_if_success have : a - b ≤ a := by nat_bound
  rfl
end ExoticArith

section ExoticShift
local instance (priority := high) : ShiftLeft ℕ := ⟨fun a _ => Nat.add a 1000⟩
local instance (priority := high) : ShiftRight ℕ := ⟨fun a _ => Nat.add a 1000⟩
/-- error: nat_bound could not prove
  a <<< 1 ≤ 2 * a -/
#guard_msgs in
example (a : ℕ) : a <<< 1 ≤ 2 * a := by nat_bound
example (a : ℕ) : a = a := by
  fail_if_success have : a >>> 1 ≤ a := by nat_bound
  rfl
end ExoticShift

example (a : ℕ) : let _ : ShiftLeft ℕ := ⟨fun x _ => Nat.add x 1000⟩; a = a := by
  intro; fail_if_success (have : a <<< 1 ≤ 2 * a := by nat_bound)
  rfl

example (a : ℕ) : let _ : ShiftRight ℕ := ⟨fun x _ => Nat.add x 1000⟩; a = a := by
  intro; fail_if_success (have : a >>> 1 ≤ a := by nat_bound)
  rfl

end CslibFrontierTests.NatBound
