/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.SumBound
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Tests for the `sum_bound` tactic
-/

set_option linter.privateModule false

open Finset

namespace CslibFrontierTests.SumBoundTactic

-- 1. Chained triangle inequality + `sum_comm` factoring + two upper bounds.
example {ι : Type*} [Fintype ι] (A B : ι → ι → ℝ) (MA MB : ℝ)
    (hA : ∀ u, ∑ z : ι, |A u z| ≤ MA) (hB : ∀ z, ∑ v : ι, |B z v| ≤ MB) (hMB : 0 ≤ MB) (u : ι) :
    ∑ v : ι, |∑ z : ι, A u z * B z v| ≤ MA * MB := by
  sum_bound

-- 2. Triangle inequality + `abs_of_nonneg` + constant pulling + bound chaining.
example {ι : Type*} [Fintype ι] (p q : ι → ℝ) (K M : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z : ι, p z ≤ K) (hq : ∀ z, |q z| ≤ M) (hM : 0 ≤ M) :
    |∑ z : ι, p z * q z| ≤ K * M := by
  sum_bound

-- 3. Normed-group triangle inequality (`norm_sum_le`) + cardinality upper bound.
example {α E : Type*} [SeminormedAddCommGroup E] (s : Finset α) (f : α → E) (M : ℝ)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ M) :
    ‖∑ x ∈ s, f x‖ ≤ (s.card : ℝ) * M := by
  sum_bound

-- 4. Constant-sum cardinality upper bound over `Fin n → Bool` (`2 ^ n`).
example (n : ℕ) (f : (Fin n → Bool) → ℝ) (M : ℝ) (hf : ∀ x, f x ≤ M) :
    ∑ x : Fin n → Bool, f x ≤ (2 : ℝ) ^ n * M := by
  sum_bound

-- 5. Constant-sum cardinality upper bound over `Finset.Ico` on `ℕ`.
example (a b : ℕ) (f : ℕ → ℕ) (hf : ∀ x, f x ≤ 1) :
    ∑ x ∈ Ico a b, f x ≤ b - a := by
  sum_bound

-- 6. Constant-sum cardinality lower bound (`card_nsmul_le_sum`).
example {α : Type*} (s : Finset α) (f : α → ℝ) (m : ℝ) (hm : ∀ x ∈ s, m ≤ f x) :
    m * (s.card : ℝ) ≤ ∑ x ∈ s, f x := by
  sum_bound

-- 7. Filter-membership constant-sum bound (automatically unpacking `Finset.mem_filter`).
example {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) (t : ℝ) :
    ∑ s ∈ univ.filter (fun x => p x ≤ t), p s ≤
      t * ((univ.filter (fun x => p x ≤ t)).card : ℝ) := by
  sum_bound

-- 8. Two-layer nested `single_le_sum` with indicator `if` (mem witness) and `univ` witness.
example {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (E : α → β → Prop) [∀ a b, Decidable (E a b)] (M : ℝ) (hM : 0 ≤ M)
    {a₀ : α} {b₀ : β} (ha : a₀ ∈ A) (hb : b₀ ∈ B) (hE : E a₀ b₀) :
    M ≤ ∑ a ∈ A, ∑ b ∈ B, if E a b then M else 0 := by
  sum_bound

example {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) (i : ι) :
    f i ≤ ∑ x : ι, f x := by
  sum_bound

-- 9. Subset domination with `sum_comm` binder alignment.
example {α β : Type*} (J A : Finset α) (H : Finset β) (f : α → β → ℝ)
    (hJA : J ⊆ A) (hf : ∀ a b, 0 ≤ f a b) :
    ∑ g ∈ J, ∑ i ∈ H, f g i ≤ ∑ i ∈ H, ∑ g ∈ A, f g i := by
  sum_bound

-- 10. Univ domination under an outer sum combined with a pointwise upper bound.
example {α β : Type*} [Fintype β] (A : Finset α) (U : Finset β) (f g : α → β → ℝ)
    (hfg : ∀ a ∈ A, ∀ b ∈ U, f a b ≤ g a b) (hg : ∀ a b, 0 ≤ g a b) :
    ∑ a ∈ A, ∑ b ∈ U, f a b ≤ ∑ a ∈ A, ∑ b : β, g a b := by
  sum_bound

-- 11. Linear alignment (`mul_sum` + `sum_comm` + `sum_le_sum`).
example {α β : Type*} (s : Finset α) (t : Finset β) (w : α → ℝ) (f g : α → β → ℝ)
    (h : ∀ j ∈ t, ∑ i ∈ s, w i * f i j ≤ ∑ i ∈ s, w i * g i j) :
    ∑ i ∈ s, w i * ∑ j ∈ t, f i j ≤ ∑ j ∈ t, ∑ i ∈ s, w i * g i j := by
  sum_bound

-- 12. Nested `sum_nonneg` with `if` (quantified nonnegativity) and `sum_add_distrib` split.
example {α β : Type*} (A : Finset α) (B : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] (f : α → β → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    0 ≤ ∑ a ∈ A, ∑ b ∈ B, if P a b then f a b else 0 := by
  sum_bound

example {α : Type*} (s : Finset α) (f g : α → ℝ) (c : ℝ)
    (hf : ∀ x ∈ s, f x ≤ g x + c) :
    ∑ x ∈ s, f x ≤ (∑ x ∈ s, g x) + (s.card : ℝ) * c := by
  sum_bound

-- 13. Bracket unfolding + polymorphic global theorem hint (no local bound hypothesis).
private def myUnitSum {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ := ∑ x ∈ s, f x
private def clipped (x : ℝ) : ℝ := min x 1
private theorem clipped_le_one (x : ℝ) : clipped x ≤ 1 := min_le_right x 1

example {α : Type*} (s : Finset α) (f : α → ℝ) :
    myUnitSum s (fun x => clipped (f x)) ≤ (s.card : ℝ) := by
  sum_bound [myUnitSum, clipped_le_one]

-- 14. Negative `#guard_msgs` tests (including verifying zero leaked `hsb✝` hyps with term hints).
/-- error: sum_bound: expected a `≤` inequality goal, got
∑ x ∈ s, f x = ∑ x ∈ s, f x -/
#guard_msgs in
example {α : Type*} (s : Finset α) (f : α → ℝ) : ∑ x ∈ s, f x = ∑ x ∈ s, f x := by
  sum_bound

/-- error: sum_bound: no `Finset.sum` found in goal:
x ≤ x -/
#guard_msgs in
example (x : ℝ) : x ≤ x := by
  sum_bound

/-- error: sum_bound: could not close `Finset.sum` inequality:
α : Type u_1
s : Finset α
f g : α → ℝ
⊢ ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x -/
#guard_msgs in
example {α : Type*} (s : Finset α) (f g : α → ℝ) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  sum_bound [abs_nonneg (0 : ℝ)]

-- 15. Outer-metavariable safety regression tests (`on_goal 2` targets `case h`, never `case x`).
example : ∃ c : ℝ, (∑ _x : Fin 3, (0 : ℝ) ≤ c) ∧ c = 5 := by
  have h0 : ∑ _x : Fin 3, (0 : ℝ) ≤ (0 : ℝ) := by simp
  refine ⟨?c, ?h, ?e⟩
  on_goal 2 => fail_if_success sum_bound
  · exact 5
  · simp
  · rfl

example {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s, f x ≤ 1) :
    ∃ M : ℝ, (∑ x ∈ s, f x ≤ ∑ _x ∈ s, M) ∧ M = 5 := by
  apply Exists.intro
  · constructor
    on_goal 1 => fail_if_success sum_bound
    swap
    · rfl
    sum_bound [fun x hx => (hf x hx).trans (by norm_num : (1 : ℝ) ≤ 5)]

example (s0 : Finset (Fin 3)) (f : Fin 3 → ℝ) (_h : ∑ x ∈ s0, f x ≤ 0) :
    ∃ s : Finset (Fin 3), (∑ x ∈ s, f x ≤ 0) ∧ s = ∅ := by
  refine ⟨?s, ?h, ?e⟩
  on_goal 2 => fail_if_success sum_bound
  · exact ∅
  · simp
  · rfl

example {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) {a : α} (ha : a ∈ s) :
    ∃ k : ℝ, (k ≤ ∑ x ∈ s, f x) ∧ k = 0 := by
  have _ := ha
  apply Exists.intro
  · constructor
    on_goal 1 => fail_if_success sum_bound
    swap
    · rfl
    sum_bound

-- Positive test: `clearUnsafeHyps` must clear metavariable `Prop` hyps before `linarith`.
example (s : Finset ℕ) (a b : ℝ) :
    ∃ c : ℝ, (2 * a ≤ c → c ≤ 2 * b → a + 1 ≤ b + 1 → ∑ _x ∈ s, a ≤ ∑ _x ∈ s, b) ∧ c = 7 := by
  refine ⟨?c, ?h, ?e⟩
  case h =>
    intro _h1 _h2 _hab
    sum_bound
  case e => rfl

-- 16. Huge `Nat.pow` non-panic & non-`maxRecDepth` regression tests (hyps, lets, hints, goals).
example (s : Finset ℕ) (a b : ℝ) (hab : a + 1 ≤ b + 1)
    (P : ((2 : ℕ) ^ 36893488147419103232 = (2 : ℕ) ^ 36893488147419103232) → Prop)
    (h1 : (2 : ℕ) ^ 36893488147419103232 = (2 : ℕ) ^ 36893488147419103232) (_hdep : P h1)
    (_h2 : (2 : ℕ) ^ (2 ^ 65) = (2 : ℕ) ^ (2 ^ 65)) : ∑ _x ∈ s, a ≤ ∑ _x ∈ s, b := by
  let big : ℕ := 2 ^ 36893488147419103232
  have _hl : big = big := rfl
  sum_bound [show (2 : ℕ) ^ 36893488147419103232 = (2 : ℕ) ^ 36893488147419103232 from rfl]

example (s : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ x ∈ s, f x ≤ g x)
    (_h1 : (2 : ℕ) ^ 1048576 ≤ 0) (_h2 : (2 : ℕ) ^ (2 ^ 65) ≤ 0)
    (_h3 : (0 : ℕ) ^ 36893488147419103232 ≤ 0) (_h4 : (2 : ℤ) ^ 1048576 ≤ 0)
    (_h5 : (2 : ℝ) ^ 1048576 ≤ 0) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by sum_bound

example (s : Finset ℕ) : ∑ _x ∈ s, (2 : ℕ) ^ (2 ^ 65) ≤ ∑ _x ∈ s, (2 : ℕ) ^ (2 ^ 65) := by
  sum_bound

example (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∑ _x ∈ s, (0 : ℕ) ^ 36893488147419103232 ≤ ∑ x ∈ s, f x) :
    ∑ _x ∈ s, (0 : ℕ) ^ 36893488147419103232 ≤ ∑ x ∈ s, f x := by
  fail_if_success (clear h; sum_bound)
  exact h

example (s : Finset ℕ) (a b : ℕ) (hab : a + 1 ≤ b + 1)
    (_h1 : (((((2 : ℕ) ^ 100) ^ 100) ^ 100) ^ 100) ^ 100 ≤ 0)
    (_h2 : (1 : ℕ) >>> (2 ^ 65) = (1 : ℕ) >>> (2 ^ 65))
    (_h3 : ShiftLeft.shiftLeft (1 : ℕ) (2 ^ 65) = ShiftLeft.shiftLeft (1 : ℕ) (2 ^ 65))
    (p : { y : ℕ // (2 : ℕ) ^ (2 ^ 65) ≤ y }) : ∑ _x ∈ s, a ≤ ∑ _x ∈ s, b := by
  let _q : { y : ℕ // (2 : ℕ) ^ (2 ^ 65) ≤ y } := p
  let _ : ShiftLeft ℕ := ⟨fun x y => x <<< (2 ^ 65 + y)⟩
  sum_bound

-- `abbrev` huge powers, inline `let`/beta exponents, `let`-DAGs, and rewrite-hint safety.
private abbrev hugeAbbrev : ℕ := (2 : ℕ) ^ (2 ^ 65)

example (s : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ x ∈ s, f x ≤ g x) (_h1 : hugeAbbrev ≤ 0)
    (_h2 : (2 : ℕ) ^ (let k : ℕ := 10000000000; k * k) ≤ 0)
    (_h3 : (2 : ℕ) ^ ((fun k : ℕ => k * k) 10000000000) ≤ 0) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by sum_bound

example (s : Finset ℕ) (a b : ℕ) (hab : a + 1 ≤ b + 1) (_h1 : a ≤ hugeAbbrev)
    (_h2 : a ≤ (2 : ℕ) ^ (let k : ℕ := 10000000000; k * k)) : ∑ _x ∈ s, a ≤ ∑ _x ∈ s, b := by
  let x0 : ℕ := 1; let x1 := x0 + x0; let x2 := x1 + x1; let x3 := x2 + x2
  let x4 := x3 + x3; let x5 := x4 + x4; let x6 := x5 + x5; let x7 := x6 + x6
  let x8 := x7 + x7; let x9 := x8 + x8; let x10 := x9 + x9; let x11 := x10 + x10
  let x12 := x11 + x11; let x13 := x12 + x12; let x14 := x13 + x13; let x15 := x14 + x14
  let x16 := x15 + x15; let x17 := x16 + x16; let x18 := x17 + x17; let x19 := x18 + x18
  let x20 := x19 + x19; let x21 := x20 + x20; let x22 := x21 + x21
  have _hx : x22 = x22 := rfl
  let y0 : ℕ := 2 ^ 100; let y1 := y0 * y0; let y2 := y1 * y1; let y3 := y2 * y2
  let y4 := y3 * y3; let y5 := y4 * y4; let y6 := y5 * y5; let y7 := y6 * y6
  let y8 := y7 * y7; let y9 := y8 * y8; let y10 := y9 * y9; let y11 := y10 * y10
  let y12 := y11 * y11; let y13 := y12 * y12; let y14 := y13 * y13
  have _hy : y14 = y14 := rfl
  sum_bound

#guard_msgs in
example (s : Finset ℕ) :
    ∑ _x ∈ s, ((2 : ℕ) ^ (2 ^ 65) + 0) ≤ ∑ _x ∈ s, (2 : ℕ) ^ (2 ^ 65) := by
  fail_if_success sum_bound [Nat.add_zero]
  rw [Nat.add_zero]

example (s : Finset ℕ)
    (h : ∑ _x ∈ s, ((2 : ℕ) ^ (2 ^ 65)) ^ 1 ≤ ∑ _x ∈ s, (2 : ℕ) ^ (2 ^ 65)) :
    ∑ _x ∈ s, ((2 : ℕ) ^ (2 ^ 65)) ^ 1 ≤ ∑ _x ∈ s, (2 : ℕ) ^ (2 ^ 65) := by
  fail_if_success (clear h; sum_bound)
  exact h

-- 17. Strict hint elaboration: reject invalid / `sorryAx` / unresolved-mvar / non-lemma hints.
private theorem polyEq.{u} {α : Type u} (x : α) : x = x := rfl

example (s : Finset ℕ) (f g : ℕ → ℝ) (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  fail_if_success sum_bound [show ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x from bogusIdent]
  fail_if_success sum_bound [show ∀ x ∈ s, f x ≤ g x from bogusIdent]
  fail_if_success sum_bound [bogusIdent]
  fail_if_success ((try sum_bound [bogusIdent]); done)
  fail_if_success sum_bound [show (0 : ℕ) = 0 from _]
  fail_if_success sum_bound [show (0 : ℕ) = 1 from _]
  fail_if_success sum_bound [(_ : (0 : ℕ) = 0)]
  fail_if_success sum_bound [@polyEq _ _]
  fail_if_success sum_bound [1 + 1]
  sum_bound

example (s : Finset ℕ) (f g : ℕ → ℝ) (h : ∀ x ∈ s, f x ≤ g x)
    (k : ∀ a : ℝ, a = a → ∀ x ∈ s, f x ≤ g x) :
    ∃ w : ℝ, (w = 0 → ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x) ∧ w = 7 := by
  refine ⟨?w, ?h, ?e⟩
  on_goal 2 =>
    intro hw
    have _ : True := by let _ := k; trivial
    fail_if_success sum_bound [k _ hw rfl]
    sum_bound
  · exact 7
  · rfl

-- 18. Shadowing `let` and `local instance (priority := high)` order/algebra instances.
@[instance_reducible] private def revLE (α : Type*) [LE α] : LE α := ⟨fun a b => b ≤ a⟩
@[instance_reducible] private def mulACM : AddCommMonoid ℝ where
  add := (· * ·); zero := 1; add_assoc := mul_assoc; zero_add := one_mul
  add_zero := mul_one; add_comm := mul_comm
  nsmul n x := x ^ n; nsmul_zero _ := pow_zero _; nsmul_succ n x := pow_succ x n

example (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) {a : ℕ} (ha : a ∈ s) :
    f a ≤ ∑ x ∈ s, f x := by
  let _ : LE ℝ := revLE ℝ
  let _ : AddCommMonoid ℝ := mulACM
  sum_bound

example (s : Finset ℕ) (f g : ℕ → ℝ) (h : ∀ x ∈ s, f x - g x ≤ 0) :
    ∑ x ∈ s, f x - ∑ x ∈ s, g x ≤ 0 := by
  let _ : LE ℝ := revLE ℝ
  let _ : HSub ℝ ℝ ℝ := ⟨fun a b => a + b⟩
  sum_bound

example (s : Finset ℕ) (f : ℕ → ℕ) {a : ℕ} (ha : a ∈ s) : f a ≤ ∑ x ∈ s, f x := by
  let _ : OfNat ℕ 0 := ⟨5⟩
  sum_bound

example (s : Finset ℕ) (a b : ℕ) (hab : a + 1 ≤ b + 1) : ∑ _x ∈ s, a ≤ ∑ _x ∈ s, b := by
  let _ : HMul ℕ ℕ ℕ := ⟨fun x y => x + y⟩
  have _hm : (2 : ℕ) * (3 : ℕ) = 5 := rfl
  let _ : HPow ℕ ℕ ℕ := ⟨fun x y => x + y⟩
  have _hp : (2 : ℕ) ^ (1 : ℕ) = 3 := rfl
  sum_bound

section ShadowLocalHigh
local instance (priority := high) : LE ℕ := revLE ℕ
local instance (priority := high) : HMul ℕ ℕ ℕ := ⟨fun x y => x + y⟩
local instance (priority := high) : HPow ℕ ℕ ℕ := ⟨fun x y => x + y⟩

example (s : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ x ∈ s, @LE.le ℕ instLENat (f x) (g x)) :
    @LE.le ℕ instLENat (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by sum_bound

example (s : Finset ℕ) (f : ℕ → ℕ) {a : ℕ} (ha : a ∈ s) :
    @LE.le ℕ instLENat (f a) (∑ x ∈ s, f x) := by sum_bound

example (s : Finset ℕ) (a b : ℕ) (hab : @LE.le ℕ instLENat (a + 1) (b + 1))
    (_hm : (2 : ℕ) * (3 : ℕ) = 5) (_hp : (2 : ℕ) ^ (1 : ℕ) = 3) :
    @LE.le ℕ instLENat (∑ _x ∈ s, a) (∑ _x ∈ s, b) := by sum_bound
end ShadowLocalHigh

end CslibFrontierTests.SumBoundTactic
