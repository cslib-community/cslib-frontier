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

example : ∃ M : ℝ, (∑ _x : Fin 3, (1 : ℝ) ≤ 3 * M) ∧ M = 5 := by
  refine ⟨?M, ?h, ?e⟩
  on_goal 2 => fail_if_success sum_bound
  · exact 5
  · simp
  · rfl

example (s0 : Finset (Fin 3)) (f : Fin 3 → ℝ) (_h : ∑ x ∈ s0, f x ≤ 0) :
    ∃ s : Finset (Fin 3), (∑ x ∈ s, f x ≤ 0) ∧ s = ∅ := by
  refine ⟨?s, ?h, ?e⟩
  on_goal 2 => fail_if_success sum_bound
  · exact ∅
  · simp
  · rfl

example : ∃ k : ℝ, (k * 3 ≤ ∑ _x : Fin 3, (1 : ℝ)) ∧ k = 0 := by
  refine ⟨?k, ?h, ?e⟩
  on_goal 2 => fail_if_success sum_bound
  · exact 0
  · simp
  · rfl

example {α : Type*} (s : Finset α) (f : α → ℝ) (M : ℝ) (hf : ∀ x ∈ s, f x ≤ M) :
    ∃ c : ℝ, (c = 0 → ∑ x ∈ s, f x ≤ (s.card : ℝ) * M) ∧ c = 7 := by
  refine ⟨?c, ?h, ?e⟩
  case h =>
    intro _hc
    sum_bound
  case e => rfl

end CslibFrontierTests.SumBoundTactic
