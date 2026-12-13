/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Tests for `nat_log`

Covers `Nat.log` / `Nat.clog` Galois connections, pairwise monotonicity, base-`b` exponential
upper/lower bound synthesis (`*`, `^`, `+`, literals, `Nat.le_pow_clog`, `Nat.lt_pow_succ_log_self`,
`Nat.pow_log_le_self`, `Nat.lt_two_pow_self`), division clearing, local `let` expansion, and
metaprogramming safety guards (metavariable isolation, `.reducible` transparency, `instPowNat`
warning hygiene, cycle guards, literal caps, and degenerate-base soundness).
-/

-- Log / clog monotonicity and `clog ≤ log + 1`.
example (b M : ℕ) (h : b ≤ M + 1) : Nat.clog 2 b ≤ Nat.log 2 (M + 1) + 1 := by nat_log

example (n : ℕ) : Nat.clog 2 (n + 1) ≤ Nat.log 2 (n + 2) + 1 := by nat_log

example (n : ℕ) :
    Nat.clog 2 (Nat.clog 2 n) ≤ Nat.log 2 (Nat.log 2 n) + 2 := by nat_log

-- Galois bridges: `pow_lt_of_lt_clog`, `le_log_of_pow_le`, `clog_le_of_le_pow`, `log_lt_of_lt_pow`.
example (n k : ℕ) (hk : k < Nat.clog 2 n) : 2 ^ k < n := by nat_log

example (n k : ℕ) (hk : 0 < k) (h : n < 2 ^ k) : Nat.log 2 n < k := by nat_log

example (a b : ℕ) (h : 2 ^ a ≤ b) : a ≤ Nat.log 2 b := by nat_log

example (x k : ℕ) (h : x ≤ 2 ^ k) : Nat.log 2 x ≤ k ∧ Nat.clog 2 x ≤ k :=
  ⟨by nat_log, by nat_log⟩

-- Composable base-2 exponential bounds (`pow_mul`, `pow_add`, literals, `+`, `ac_rfl`).
example (N : ℕ) : N ^ 2 ≤ 2 ^ (2 * Nat.clog 2 N) := by nat_log

example (m k : ℕ) : ((m + 1) ^ 2) ^ k ≤ 2 ^ (2 * k * Nat.clog 2 (m + 1)) := by nat_log

example (s : ℕ) : s ^ 9 ≤ (2 ^ (9 * Nat.log 2 s / 10 + 2)) ^ 10 := by nat_log

example (s : ℕ) (hs : s ≠ 0) : (2 ^ (9 * Nat.log 2 s / 10 + 2)) ^ 10 ≤ 2 ^ 20 * s ^ 9 := by nat_log

example (n : ℕ) (hn : 1 ≤ n) : 2 ^ (Nat.log 2 n + 2) ≤ 4 * n := by nat_log

example (s d l : ℕ) (hs : 0 < s) (hd : 0 < d) (hd2 : d ≤ 2 ^ l) (hl : l + 1 ≤ Nat.log 2 s) :
    2 ^ (Nat.log 2 s - (l + 1)) ≤ s / (2 * d) := by nat_log

example (a : ℕ) : 2 * 2 ^ (3 * a) + 2 ≤ 2 ^ (3 * a + 2) := by nat_log

example (n D : ℕ) : (n + 1) ^ D ≤ 2 ^ (D * n) := by nat_log

-- Non-base-2 monotonicity and local `let` expansion.
example (b k m n : ℕ) (hb : 1 < b) (h : m ≤ n) : b ^ (m + k) ≤ b ^ (n + k) := by nat_log

example (n : ℕ) (hn : 0 < n) : True := by
  let b := Nat.log 2 n / 3
  have _ : (2 ^ b) ^ 3 ≤ n := by nat_log
  trivial

-- Guard: outer unassigned metavariable in goal is not silently assigned by `defEq` or `omega`.
example : ∃ m : ℕ, m ≤ 10 := by
  fail_if_success (apply Exists.intro; · nat_log)
  exact ⟨5, by decide⟩

example : ∃ m : ℕ, m ≤ m + 1 := by
  fail_if_success (apply Exists.intro; · nat_log)
  exact ⟨5, by decide⟩

-- Guard: outer unassigned metavariable in a local hypothesis is never assigned, latched onto, or
-- allowed to leak partial `omega` proofs.
example (a : ℕ) : ∃ P : Prop, ∀ (h : P), h = h → a ≤ 0 := by
  fail_if_success (apply Exists.intro; · intro _ _; nat_log)
  exact ⟨False, fun h _ => h.elim⟩

example (a k : ℕ) (h0 : a ≤ 2 ^ k) : ∃ m : ℕ, (a ≤ 2 ^ m → a ^ 2 ≤ 2 ^ (2 * k + 1)) ∧ m = 3 := by
  apply Exists.intro
  · refine ⟨fun _ => ?_, ?_⟩
    · nat_log
    · rfl

example (a k : ℕ) : ∃ m : ℕ, (∀ (x : a ≤ 2 ^ m), x = x → 1 + k ≤ k + 2) ∧ m = 3 := by
  apply Exists.intro
  · refine ⟨fun _ _ => ?_, ?_⟩
    · nat_log
    · rfl

-- Guard: `.reducible` transparency in `defEq` does not unfold semireducible definitions.
example (n : ℕ) : Nat.pow 2 n ≤ 2 ^ n := by
  fail_if_success nat_log
  exact le_refl _

-- Guard: `mkPow` uses `instPowNat` (zero exponentiation-threshold warnings with `Monoid ℕ`).
#guard_msgs in
example (n : ℕ) (h : 2 ^ 640000 ≤ n) : 640000 ≤ Nat.clog 2 n := by nat_log

-- Guard: `visited` breaks mutual (`a ↔ b`) and self-wrapped (`b ≤ b + b`) hypothesis cycles.
example (a b c : ℕ) (h0 : b ≤ 3 * 2 ^ c) (h1 : a ≤ b) (_h2 : b ≤ a) : a ≤ 2 ^ (c + 2) := by
  nat_log

example (b c : ℕ) (h0 : b ≤ 3 * 2 ^ c) (_h1 : b ≤ b + b) : b ≤ 2 ^ (c + 2) := by
  nat_log

-- Guard: large literal cap (`nv ≤ 10000000`) in `upperPow` and `lowerPow`.
example : True := by
  fail_if_success have : ∀ n : ℕ, 10000001 * n ≤ 2 ^ (Nat.clog 2 n + 24) := by intro n; nat_log
  fail_if_success
    have : ∀ n : ℕ, 0 < n → 2 ^ (22 + Nat.log 2 n) ≤ 10000001 * n := by
      intro n _
      nat_log
  trivial

-- Guard: non-`ℕ` goals are rejected cleanly with an explicit error message.
/--
error: nat_log expects a `ℕ` inequality (`≤`, `<`), got
  1 ≤ 2
-/
#guard_msgs in
example : (1 : ℤ) ≤ 2 := by nat_log

-- Guard: false / degenerate-base / zero-argument goals fail cleanly without corrupting state.
example : True := by
  fail_if_success have : ∀ x : ℕ, 2 ^ Nat.log 2 x ≤ x := by intro x; nat_log
  fail_if_success have : ∀ b k : ℕ, k ≤ Nat.log b (b ^ k) := by intro b k; nat_log
  fail_if_success have : ∀ b m n : ℕ, m ≤ n → b ^ m ≤ b ^ n := by intro b m n _; nat_log
  fail_if_success have : ∀ x k : ℕ, x < 2 ^ k → Nat.log 2 x < k := by intro x k _; nat_log
  trivial

-- Guard: heterogeneous operators fail cleanly without leaking `AppBuilder` errors.
/-- error: nat_log could not close
  b * n ≤ 2 ^ (n + 1) -/
#guard_msgs in example (b : Bool) (n : ℕ) :
    let _ : HMul Bool ℕ ℕ := ⟨fun b n => if b then n else 0⟩; b * n ≤ 2 ^ (n + 1) := by
  intro; nat_log
/-- error: nat_log could not close
  n ^ b ≤ 2 ^ (n + 1) -/
#guard_msgs in example (n : ℕ) (b : Bool) :
    let _ : HPow ℕ Bool ℕ := ⟨fun n b => if b then n else 0⟩; n ^ b ≤ 2 ^ (n + 1) := by
  intro; nat_log
/-- error: nat_log could not close
  b + n ≤ 2 ^ (n + 1) -/
#guard_msgs in example (b : Bool) (n : ℕ) :
    let _ : HAdd Bool ℕ ℕ := ⟨fun b n => if b then n + 1 else n⟩; b + n ≤ 2 ^ (n + 1) := by
  intro; nat_log
/-- error: nat_log could not close
  2 ^ 1 ≤ n / b -/
#guard_msgs in example (n : ℕ) (b : Bool) :
    let _ : HDiv ℕ Bool ℕ := ⟨fun n b => if b then n else 0⟩; 2 ^ 1 ≤ n / b := by
  intro; nat_log

-- Guard: exotic `ℕ` operator/order instances never produce kernel-rejected proofs or `maxRecDepth`.
/-- error: nat_log could not close
  2 ^ k ≤ 2 ^ m -/
#guard_msgs in example (k m : ℕ) (_ : k ≤ m) :
    let _ : HPow ℕ ℕ ℕ := ⟨fun _ b => 10 - b⟩; (2 : ℕ) ^ k ≤ (2 : ℕ) ^ m := by
  intro; nat_log
/-- error: nat_log could not close
  2 ^ k ≤ a / c -/
#guard_msgs in example (k a c : ℕ) (_ : 0 < c) (_ : 2 ^ k * c ≤ a) :
    let _ : HDiv ℕ ℕ ℕ := ⟨fun _ _ => 0⟩; 2 ^ k ≤ a / c := by
  intro; nat_log
/-- error: nat_log expects a `ℕ` inequality (`≤`, `<`), got
  0 ≤ a -/
#guard_msgs in example (a : ℕ) :
    let _ : LE ℕ := ⟨fun a b => Nat.le b a⟩; 0 ≤ a := by
  intro; nat_log
/-- error: nat_log could not close
  a + b ≤ 2 ^ (k + 1) -/
#guard_msgs in example (a b k : ℕ) (_ : a ≤ 2 ^ k) (_ : b ≤ 2 ^ k) :
    let _ : HAdd ℕ ℕ ℕ := ⟨fun a b => a + b + 1000⟩; a + b ≤ 2 ^ (k + 1) := by
  intro; nat_log

-- Guard: huge ground exponents (direct, `hnl`-saturated, `let`-bound, dependent hyp) never panic.
/-- error: nat_log could not close
  2 ^ 65 ≤ Nat.clog 2 x -/
#guard_msgs in example (x : ℕ) (_ : 2 ^ 65 ≤ x) : 2 ^ 65 ≤ Nat.clog 2 x := by nat_log
/-- error: nat_log could not close
  Nat.log 2 x ≤ y -/
#guard_msgs in example (x y : ℕ) (_ : 2 ^ (2 ^ 65) ≤ y) : Nat.log 2 x ≤ y := by nat_log
/-- error: nat_log could not close
  Nat.clog 2 x ≤ k -/
#guard_msgs in example (x : ℕ) : let a := 2 ^ 65; let k := a; Nat.clog 2 x ≤ k := by
  intro a k; nat_log
/-- error: nat_log could not close
  b ^ k ≤ x -/
#guard_msgs in example (x : ℕ) : let b := 2; let k := 2 ^ 65; b ^ k ≤ x := by
  intro b k; nat_log
example (x y : ℕ) (h : 2 ^ (2 ^ 65) ≤ y) (_ : h = h) : Nat.log 2 x ≤ x + 1 := by nat_log
example (x y : ℕ) (h : let k := 2 ^ 65; 2 ^ k ≤ y) (_ : h = h) : Nat.log 2 x ≤ x + 1 := by nat_log

-- Wave 2: `Nat.size`, `Nat.log2`, strict `HAdd`, `Nat.clog_mono_right`, `1 ≤ b`, `e ≤ b ^ 1`.
example (a b c d : ℕ) : (a * b + c * d).size ≤ a.size + b.size + c.size + d.size + 1 := by nat_log
example (n D : ℕ) (hD : D ≠ 0) : ((n + 2) ^ D).size ≤ (Nat.log2 n + 2) * D := by nat_log
example (n m : ℕ) : (2 ^ n * (m + 1)).size ≤ n + Nat.log2 (m + 1) + 1 := by nat_log
example (x : ℕ) (hx : 0 < x) : 2 ^ (x.size - 1) ≤ x ∧ x.size ≤ x := ⟨by nat_log, by nat_log⟩
example (x y : ℕ) (h : x ≤ y) : Nat.clog 2 x ≤ Nat.clog 2 y := by nat_log
example (a b k : ℕ) (h1 : 0 < b) (h2 : a ≤ b) : a * b ^ k ≤ b ^ (k + 1) := by nat_log
example (n : ℕ) (h : Nat.log2 n < 5) : n < 2 ^ 5 := by nat_log

-- Wave 2 guards: huge ground exponents, outer metavariables, and `.reducible` `ac_rfl`.
/-- error: nat_log could not close
  x.size ≤ 2 ^ 65 -/
#guard_msgs in example (x : ℕ) : Nat.size x ≤ 2 ^ 65 := by nat_log
example (n : ℕ) (h : 2 ^ (2 ^ 65) ≤ n) (_ : h = h) : Nat.log2 n ≤ n + 1 := by nat_log
example : ∃ k : ℕ, (5 : ℕ).size ≤ k := by
  fail_if_success (apply Exists.intro; · nat_log)
  exact ⟨3, by decide⟩
example : ∃ k : ℕ, Nat.log2 5 ≤ k := by
  fail_if_success (apply Exists.intro; · nat_log)
  exact ⟨3, by decide⟩
example (n : ℕ) : Nat.add (Nat.pow 2 n) 1 ≤ 2 ^ n + 1 := by
  fail_if_success nat_log
  exact Nat.le_of_eq (by simp)

-- Wave 2 adversarial guards: nested ground powers, huge/exotic shifts, non-`Prop` subtype & `let`.
/-- error: nat_log could not close
  ((2 ^ 10000) ^ 10000) ^ 10000 ≤ y -/
#guard_msgs in example (y : ℕ) : ((2 ^ 10000) ^ 10000) ^ 10000 ≤ y := by nat_log
/-- error: nat_log could not close
  ((((2 ^ 100) ^ 100) ^ 100) ^ 100) ^ 100 ≤ y -/
#guard_msgs in example (y : ℕ) : ((((2 ^ 100) ^ 100) ^ 100) ^ 100) ^ 100 ≤ y := by nat_log
/-- error: nat_log could not close
  1 <<< 2 ^ 65 ≤ y -/
#guard_msgs in example (y : ℕ) : 1 <<< (2 ^ 65) ≤ y := by nat_log
/-- error: nat_log could not close
  1 >>> 2 ^ 65 ≤ y -/
#guard_msgs in example (y : ℕ) : 1 >>> (2 ^ 65) ≤ y := by nat_log
/-- error: nat_log could not close
  a <<< b ≤ 2 ^ (a + b) -/
#guard_msgs in example (a b : ℕ) :
    let _ : ShiftLeft ℕ := ⟨fun x y => x + y + 1000⟩; a <<< b ≤ 2 ^ (a + b) := by
  intro; nat_log
/-- error: nat_log could not close
  a >>> b ≤ a -/
#guard_msgs in example (a b : ℕ) :
    let _ : ShiftRight ℕ := ⟨fun x y => x + y + 1000⟩; a >>> b ≤ a := by
  intro; nat_log
example (x : ℕ) (_p : { y : ℕ // 2 ^ (2 ^ 65) ≤ y }) : Nat.log 2 x ≤ x + 1 := by nat_log
example (x : ℕ) (_p : { y : ℕ // y ^ (2 ^ 65) ≤ 1 }) : Nat.log 2 x ≤ x + 1 := by nat_log
example (x : ℕ) : let _k : ℕ := ((2 ^ 10000) ^ 10000) ^ 10000; Nat.log 2 x ≤ x + 1 := by
  intro _; nat_log
example (x : ℕ) :
    let _p : { y : ℕ // 2 ^ (2 ^ 65) ≤ y } := ⟨2 ^ (2 ^ 65), le_refl _⟩
    Nat.log 2 x ≤ x + 1 := by
  intro _; nat_log
/-- error: nat_log could not close
  2 ^ k ≤ y -/
#guard_msgs in example (y : ℕ) : let k := 1000000; 2 ^ k ≤ y := by intro k; nat_log
example (x : ℕ) :
    let big := 2 ^ (2 ^ 65); let _h : big ≤ big := le_rfl; Nat.log 2 x ≤ x + 1 := by
  intro _ _; nat_log

-- Wave 2 R1/R2 guards: closed ground exprs, `let`-DAG `HMul`/`HAdd`, and `ℕ` type aliases.
/-- error: nat_log could not close
  2 ^ max 100000000 0 ≤ 2 ^ max 100000000 0 + 1 -/
#guard_msgs in example : 2 ^ max 100000000 0 ≤ 2 ^ max 100000000 0 + 1 := by nat_log
example : True := by
  fail_if_success have : 2 ^ max (2 ^ 65) 0 ≤ 2 ^ max (2 ^ 65) 0 + 1 := by nat_log
  fail_if_success have : ∀ x : ℕ, Nat.clog 2 x ≤ max 100000000 0 := by intro x; nat_log
  fail_if_success have : ∀ x : ℕ, Nat.size x ≤ max 100000000 0 := by intro x; nat_log
  fail_if_success have : Nat.log2 (2 ^ max 100000000 0) ≤ max 100000000 0 := by nat_log
  fail_if_success have : let k := max 100000000 0; 2 ^ k ≤ 2 ^ k + 1 := by intro k; nat_log
  fail_if_success have : let a := 100000000; 2 ^ max a 0 ≤ 2 ^ max a 0 + 1 := by intro a; nat_log
  trivial

namespace CslibFrontierTests.NatLog
/-- First-hop `ℕ` alias for `nat_log` `isNatLikeTy` guard tests. -/
public abbrev MyNat1 := ℕ
/-- Two-hop `ℕ` alias for `nat_log` `isNatLikeTy` guard tests. -/
public abbrev MyNat2 := MyNat1
/-- Parameterized `ℕ` alias for `nat_log` `isNatLikeTy` guard tests. -/
public abbrev TaggedNat (_ : Unit) := ℕ

/-- error: nat_log could not close
  ((2 ^ 10000) ^ 10000) ^ 10000 ≤ y -/
#guard_msgs in example (y : ℕ) : (((2 : MyNat2) ^ 10000) ^ 10000) ^ 10000 ≤ y := by nat_log
/-- error: nat_log could not close
  ((2 ^ 10000) ^ 10000) ^ 10000 ≤ y -/
#guard_msgs in example (y : ℕ) : (((2 : TaggedNat ()) ^ 10000) ^ 10000) ^ 10000 ≤ y := by nat_log
/-- error: nat_log could not close
  x ≤ y -/
#guard_msgs in example (y : ℕ) :
    let T := ℕ; let iP : HPow T ℕ T := inferInstanceAs (HPow ℕ ℕ ℕ)
    let iL : LE T := inferInstanceAs (LE ℕ)
    let x : T := @HPow.hPow T ℕ T iP
      (@HPow.hPow T ℕ T iP (@HPow.hPow T ℕ T iP (2 : T) 10000) 10000) 10000
    @LE.le T iL x y := by intro T iP iL x; nat_log
/-- error: nat_log could not close
  a14 ≤ y -/
#guard_msgs in example (y : ℕ) :
    let a0 : MyNat2 := 2 ^ 100; let a1 : MyNat2 := a0 * a0; let a2 : MyNat2 := a1 * a1
    let a3 : MyNat2 := a2 * a2; let a4 : MyNat2 := a3 * a3; let a5 : MyNat2 := a4 * a4
    let a6 : MyNat2 := a5 * a5; let a7 : MyNat2 := a6 * a6; let a8 : MyNat2 := a7 * a7
    let a9 : MyNat2 := a8 * a8; let a10 : MyNat2 := a9 * a9; let a11 : MyNat2 := a10 * a10
    let a12 : MyNat2 := a11 * a11; let a13 : MyNat2 := a12 * a12; let a14 : MyNat2 := a13 * a13
    a14 ≤ y := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ a14; nat_log
end CslibFrontierTests.NatLog

/-- error: nat_log could not close
  a20 ≤ y -/
#guard_msgs in example (y : ℕ) :
    let a0 := 2 ^ 100; let a1 := a0 + a0; let a2 := a1 + a1; let a3 := a2 + a2
    let a4 := a3 + a3; let a5 := a4 + a4; let a6 := a5 + a5; let a7 := a6 + a6
    let a8 := a7 + a7; let a9 := a8 + a8; let a10 := a9 + a9; let a11 := a10 + a10
    let a12 := a11 + a11; let a13 := a12 + a12; let a14 := a13 + a13; let a15 := a14 + a14
    let a16 := a15 + a15; let a17 := a16 + a16; let a18 := a17 + a17; let a19 := a18 + a18
    let a20 := a19 + a19; a20 ≤ y := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a20; nat_log

-- Regression: proof-bearing `let`, dependent hyps, and symbolic `let` power stay fast.
example (a n r E : ℕ) (_ha : 2 ≤ a) (hn : 3 ≤ n) (_hr : 1 ≤ r) (_hE : 3 ≤ E) :
    let P : ℕ := (⟨n, by omega⟩ : { k : ℕ // k ≠ 0 ∧ 3 ≤ k }).val; let A := a ^ P ^ (r - 1)
    3 ≤ P → 2 ^ 1 ≤ A → P ≠ 0 → 3 ≤ A ^ E := by intro P A _ _ _; nat_log

/-- error: nat_log could not close
  Nat.log 2 x ≤ x + 1 -/
#guard_msgs in example (x : ℕ) :
    let inst : HAdd (Bool.rec (motive := fun _ => Type) Bool ℕ true)
      (Bool.rec (motive := fun _ => Type) Bool ℕ true)
      (Bool.rec (motive := fun _ => Type) Bool ℕ true) := ⟨fun _ _ => 0⟩
    Nat.log 2 x ≤ x + 1 := by
  intro inst
  nat_log
example (n : ℕ) :
    @LE.le (Bool.rec (motive := fun _ => Type) Bool ℕ true) instLENat (Nat.log 2 n) n := by nat_log
example (b m k1 k2 : ℕ) (hb : 0 < b) (hk : k1 ≤ k2) : (b ^ m) ^ k1 ≤ (b ^ m) ^ k2 := by nat_log
