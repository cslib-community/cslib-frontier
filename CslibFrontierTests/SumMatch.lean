/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.SumMatch

/-! Tests of `sum_match_to_elim` and of `fun_prop` on the resulting `Sum.elim`. -/

public section

namespace CslibFrontierTests.SumMatch

open Turing.MultiTapeTM

/-- Nested sum matches, reversed branch order, `Unit`, and irrefutable tuple payloads. -/
def nestedSum (s : (ℕ × Bool) ⊕ (Unit ⊕ ℕ)) : ℕ :=
  match s with
  | .inr (.inr n) => n + 1
  | .inr (.inl ()) => 0
  | .inl (n, _) => n

example : (fun s => nestedSum s) = fun s =>
    Sum.elim (fun p => p.1) (Sum.elim (fun _ => 0) (fun n => n + 1)) s := by
  unfold nestedSum
  sum_match_to_elim
  rfl

-- `Sum.casesOn`, `Sum.isLeft`, `Sum.isRight`, `Sum.map`, and `Sum.swap` rewrite directly.
example (s : ℕ ⊕ Bool) :
    (Sum.casesOn (motive := fun _ => ℕ) s (fun n => n + 1) (fun b => if b then 1 else 0)) =
      Sum.elim (fun n => n + 1) (fun b => if b then 1 else 0) s := by
  sum_match_to_elim
  rfl

example (s : ℕ ⊕ Bool) : s.isLeft = Sum.elim (fun _ => true) (fun _ => false) s := by
  sum_match_to_elim
  rfl

example (s : ℕ ⊕ Bool) : s.isRight = Sum.elim (fun _ => false) (fun _ => true) s := by
  sum_match_to_elim
  rfl

example (s : ℕ ⊕ Bool) (f : ℕ → ℕ) (g : Bool → Bool) :
    s.map f g = Sum.elim (fun a => Sum.inl (f a)) (fun b => Sum.inr (g b)) s := by
  sum_match_to_elim
  rfl

example (s : ℕ ⊕ Bool) : s.swap = Sum.elim Sum.inr Sum.inl s := by
  sum_match_to_elim
  rfl

-- Multi-discriminant sum matches rewrite to nested `Sum.elim`.
example (s₁ s₂ : ℕ ⊕ ℕ) :
    (match s₁, s₂ with
      | .inl a, .inl b => a + b
      | .inl a, .inr _ => a
      | .inr _, _ => 0) =
      Sum.elim (fun a => Sum.elim (fun b => a + b) (fun _ => a) s₂) (fun _ => 0) s₁ := by
  sum_match_to_elim
  rfl

-- Non-dependent sum matches returning unapplied functions preserve the full arrow result type.
example (a : ℕ) (s : ℕ ⊕ ℕ) :
    (match s with | .inl x => fun k : ℕ => a + x + k | .inr y => fun k => y + k) =
      Sum.elim (fun x k => a + x + k) (fun y k => y + k) s := by
  sum_match_to_elim
  rfl

-- Applied function-valued sum matches keep their trailing arguments outside `Sum.elim`.
example (s : ℕ ⊕ ℕ) (a : ℕ) :
    ((match s with | .inl n => fun k : ℕ => k + n | .inr n => fun k => n + k) a) =
      (Sum.elim (α := ℕ) (β := ℕ) (γ := ℕ → ℕ)
        (fun n k => k + n) (fun n k => n + k) s) a := by
  sum_match_to_elim
  rfl

-- Applied non-dependent `Sum.casesOn` preserves trailing arguments outside `Sum.elim`.
example (s : ℕ ⊕ Bool) :
    (Sum.casesOn (motive := fun _ => ℕ → ℕ) s (fun n a => n + a)
      (fun b a => if b then a else a + 1) 7) =
    Sum.elim (fun n a => n + a) (fun b a => if b then a else a + 1) s 7 := by
  sum_match_to_elim
  rfl

-- Dependent matches, non-`Sum` reducible terms, and refutable constructors fail cleanly.
/-- error: sum_match_to_elim: no sum match in the goal -/
#guard_msgs in
example (n : ℕ) : (let y := n + 1; y + y) = 2 * n + 2 := by
  sum_match_to_elim

/-- error: sum_match_to_elim: no sum match in the goal -/
#guard_msgs in
example (s : ℕ ⊕ Bool) (h : s.isLeft) :
    (match s, h with | .inl n, _ => n) = s.getLeft h := by
  sum_match_to_elim

/-- error: sum_match_to_elim: no sum match in the goal -/
#guard_msgs in
example (s : Bool ⊕ ℕ) : (match s with | .inl true => 1 | _ => 0) = 0 := by
  sum_match_to_elim

-- End-to-end `fun_prop` certificate after `sum_match_to_elim`.
example : ComputableInPolyTime
    (fun s : (Bool × Bool) ⊕ Bool => match s with | .inl (a, b) => a && b | .inr c => !c)
    (encSum (encProd encBool encBool) encBool) encBool := by
  sum_match_to_elim
  fun_prop

end CslibFrontierTests.SumMatch
