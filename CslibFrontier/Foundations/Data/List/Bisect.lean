/-
Copyright (c) 2027 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Mathlib.Data.List.Basic

/-!
# Bisection of a list by a monadic test

`bisectM p l` searches a list for the end of the prefix on which a test `p` holds. It probes the
middle element and continues in the elements after it when the test holds there, and in the
elements before it otherwise, and it returns the length of the prefix. The test is monadic, so
the search can be run in the identity monad or in a monad that counts its tests.

Bisection is correct only when the test holds on a prefix and fails after it. `idRun_bisectM`
says so for a list on which the test never holds after it has failed; on other lists the result
is unspecified. Binary search for a key in a sorted list is the instance where the test compares
an element with the key.

The list is not an array: walking to the middle element is not charged, so bisection saves tests
and nothing else.

The definition uses well-founded recursion and is not exposed. `bisectM_nil` and `bisectM_cons`
are its equations.

## Main definitions

* `Cslib.bisectM`: bisection of a list by a test that holds on a prefix.

## Main results

* `Cslib.map_bisectM`: a monad morphism commutes with bisection.
* `Cslib.idRun_bisectM`: on a list where the test holds on a prefix only, bisection in the
  identity monad returns the length of that prefix.
-/

public section

universe w

namespace Cslib

section Polymorphic

variable {γ : Type} {m : Type → Type w} [Monad m]

/-- Bisection by a test that holds on a prefix of the list: probe the middle element, continue in
the elements after it when the test holds there, and in the elements before it otherwise. On
such a list the result is the length of the prefix. One test per probe. -/
def bisectM (p : γ → m Bool) (l : List γ) : m ℕ :=
  match _ : l[l.length / 2]? with
  | none => pure 0
  | some e => do
    if ← p e then
      return (← bisectM p (l.drop (l.length / 2 + 1))) + (l.length / 2 + 1)
    else
      bisectM p (l.take (l.length / 2))
termination_by l.length
decreasing_by
  all_goals
    have := (List.getElem?_eq_some_iff.1 ‹_›).1
    simp only [List.length_take, List.length_drop]
    omega

/-- Bisection of the empty list returns zero, without a test. -/
@[simp] theorem bisectM_nil (p : γ → m Bool) : bisectM p [] = pure 0 := by
  rw [bisectM]
  rfl

/-- Bisection of a non-empty list probes the middle element and continues in the elements after
it or before it. -/
theorem bisectM_cons (p : γ → m Bool) (e : γ) (l : List γ) :
    bisectM p (e :: l) = (do
      if ← p ((e :: l)[(l.length + 1) / 2]'(by simp only [List.length_cons]; omega)) then
        return (← bisectM p ((e :: l).drop ((l.length + 1) / 2 + 1))) + ((l.length + 1) / 2 + 1)
      else
        bisectM p ((e :: l).take ((l.length + 1) / 2))) := by
  rw [bisectM]
  split
  next h => exact absurd (List.getElem?_eq_none_iff.1 h) (by simp only [List.length_cons]; omega)
  next e' h =>
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 h
    rfl

end Polymorphic

section Transfer

variable {γ : Type} {m n : Type → Type*} [Monad m] [Monad n] {f : {γ : Type} → m γ → n γ}

/-- A monad morphism commutes with bisection. -/
theorem map_bisectM (hf : IsMonadHom m n f) (p : γ → m Bool) (l : List γ) :
    f (bisectM p l) = bisectM (fun e => f (p e)) l := by
  fun_induction bisectM p l with
  | case1 l h =>
    conv_rhs => rw [bisectM, h]
    exact hf.map_pure 0
  | case2 l e h ih1 ih2 =>
    conv_rhs => rw [bisectM, h]
    simp only [hf.map_bind]
    refine bind_congr fun b => ?_
    cases b <;> simp [ih1, ih2, hf.map_bind, hf.map_pure]

end Transfer

section Pure

variable {γ : Type}

/-- On a list where the test never holds after it has failed, bisection returns the length of the
prefix on which the test holds. On other lists it is unspecified. -/
theorem idRun_bisectM (p : γ → Id Bool) {l : List γ}
    (h : l.Pairwise fun a b => Id.run (p b) = true → Id.run (p a) = true) :
    Id.run (bisectM p l) = (l.takeWhile fun e => Id.run (p e)).length := by
  fun_induction bisectM p l with
  | case1 l h0 =>
    have hl : l.length = 0 := by have := List.getElem?_eq_none_iff.1 h0; omega
    simp [List.eq_nil_of_length_eq_zero hl]
  | case2 l e he ihd iht =>
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 he
    set l₁ := l.take (l.length / 2)
    set l₂ := l.drop (l.length / 2 + 1)
    set e := l[l.length / 2]
    have hsplit : l = l₁ ++ e :: l₂ := by simp [l₁, l₂, e]
    have hlen₁ : l₁.length = l.length / 2 := by simp [l₁, Nat.min_eq_left hlt.le]
    rw [hsplit] at h
    simp only [List.pairwise_append, List.pairwise_cons] at h
    obtain ⟨h₁, ⟨-, h₂⟩, h₁₂⟩ := h
    conv_rhs => rw [hsplit]
    by_cases hp : Id.run (p e) = true
    · rw [List.takeWhile_append_of_pos fun a ha => h₁₂ a ha e (by simp) hp]
      simp only [List.takeWhile_cons, Id.run_bind, hp, ↓reduceIte, Id.run_pure, ihd h₂,
        List.length_append, List.length_cons, hlen₁]
      omega
    · rw [List.takeWhile_append]
      simp only [List.takeWhile_cons, Id.run_bind, hp, Bool.false_eq_true, ↓reduceIte, iht h₁]
      split
      next hc => rw [List.append_nil, hc]
      next => rfl

end Pure

end Cslib
