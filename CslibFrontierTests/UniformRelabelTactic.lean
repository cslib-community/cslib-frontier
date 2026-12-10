/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of relabel_uniform and drop_uniform)

public import CslibFrontier.Tactic.UniformRelabel
public import Mathlib.Data.ZMod.Basic

/-! # Tests for `relabel_uniform` and `drop_uniform` -/

public section

namespace CslibFrontierTests.UniformRelabelTactic
open Cslib.Probability

example {q : ℕ} [NeZero q] (c : ZMod q) {γ : Type*} (k : ZMod q → PMF γ) :
    (PMF.uniformOfFintype (ZMod q)).bind (fun x => k (x + c)) =
      (PMF.uniformOfFintype (ZMod q)).bind k := by relabel_uniform (Equiv.addRight c)
example {q : ℕ} [NeZero q] (c : ZMod q) {γ : Type*} (k : ZMod q → PMF γ) :
    (PMF.uniformOfFintype (ZMod q)).bind k =
      (PMF.uniformOfFintype (ZMod q)).bind (fun x => k (c + x)) := by
  relabel_uniform (fun x => c + x)
example {q : ℕ} [NeZero q] (c : ZMod q) : (PMF.uniformOfFintype (ZMod q)).map (c - ·) =
    PMF.uniformOfFintype (ZMod q) := by relabel_uniform (fun x => c - x)
example {q : ℕ} [NeZero q] (c : ZMod q) : PMF.uniformOfFintype (ZMod q) =
    (PMF.uniformOfFintype (ZMod q)).map (· + c) := by relabel_uniform (fun x => x + c)
example {q : ℕ} [NeZero q] (β : ZMod q) {γ : Type} (f : ZMod q × ZMod q → γ) :
    (do let a ← PMF.uniformOfFintype (ZMod q); let b ← PMF.uniformOfFintype (ZMod q)
        PMF.pure (f (a + b * β, b))) =
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).map fun b => f (a, b)) := by
  relabel_uniform (fun p : ZMod q × ZMod q => (p.1 + p.2 * β, p.2))
example {q : ℕ} [NeZero q] (β : ZMod q) {γ : Type*} (g : (Fin 2 → ZMod q) × (Fin 2 → ZMod q) → γ) :
    (PMF.uniformOfFintype (Fin 2 → ZMod q × ZMod q)).map
        (fun r => g (fun i => (r i).1 + (r i).2 * β, fun i => (r i).2)) =
      ((PMF.uniformOfFintype (Fin 2 → ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (Fin 2 → ZMod q)).map fun b => g (a, b)) := by
  relabel_uniform (fun r : Fin 2 → ZMod q × ZMod q =>
    (fun i => (r i).1 + (r i).2 * β, fun i => (r i).2))
  intro r₁ r₂ h; funext i
  have h₁ := congr_fun (Prod.mk.inj h).1 i; have h₂ := congr_fun (Prod.mk.inj h).2 i
  rw [h₂] at h₁; exact Prod.ext (add_right_cancel h₁) h₂
example {n k : ℕ} (c : Fin k → Fin n → Bool) {γ : Type*} (f : (Fin k → Fin n → Bool) → γ) :
    ((PMF.uniformOfFintype (Fin k → Fin n → Bool)).map fun r => f fun j m => xor (r j m) (c j m)) =
      (PMF.uniformOfFintype (Fin k → Fin n → Bool)).map f := by
  relabel_uniform (fun (r : Fin k → Fin n → Bool) j m => xor (r j m) (c j m))
example {α γ : Type*} [Fintype α] [Nonempty α] (f : α → α) (hf : Function.Bijective f)
    (k : α → PMF γ) :
    ((PMF.uniformOfFintype α).bind fun a => k (f a)) = (PMF.uniformOfFintype α).bind k := by
  relabel_uniform f
example {F : Type*} [Field F] [Fintype F] [DecidableEq F] {a b c : F} (hc : c ≠ a * b)
    {γ : Type*} (k : F → F → PMF γ) :
    ((PMF.uniformOfFintype F).bind fun σ => (PMF.uniformOfFintype F).bind fun τ =>
        k (σ + τ * b) (a * (σ + τ * b) + τ * (c - a * b))) =
      ((PMF.uniformOfFintype F).bind fun x => (PMF.uniformOfFintype F).bind fun y => k x y) := by
  relabel_uniform (fun p : F × F => (p.1 + p.2 * b, a * (p.1 + p.2 * b) + p.2 * (c - a * b)))
  rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h; simp only [Prod.mk.injEq] at h
  have ht : t₁ = t₂ :=
    mul_right_cancel₀ (sub_ne_zero.mpr hc) (by linear_combination -a * h.1 + h.2)
  subst ht; exact Prod.ext (add_right_cancel h.1) rfl
example {q : ℕ} [NeZero q] (b : ZMod q) {γ : Type*} (k : ZMod q → PMF γ) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun τ => (PMF.uniformOfFintype (ZMod q)).bind fun σ =>
      k (σ + τ * b)) = (PMF.uniformOfFintype (ZMod q)).bind k := by
  drop_uniform with τ; relabel_uniform (Equiv.addRight (τ * b))
example {q : ℕ} [NeZero q] (c d : ZMod q) {γ : Type*} (f : ZMod q → ZMod q → γ) :
    (((PMF.uniformOfFintype (ZMod q)).map (· + c)).bind fun x =>
        ((PMF.uniformOfFintype (ZMod q)).map (· + d)).map fun y => f x y) =
      (PMF.uniformOfFintype (ZMod q × ZMod q)).map fun p => f (p.1 + c) (p.2 + d) := by
  relabel_uniform (Equiv.refl (ZMod q × ZMod q))
example {q : ℕ} [NeZero q] (c : ZMod q) {γ : Type*} (k₁ k₂ : ZMod q → PMF γ)
    (h : ∀ x, k₁ (x + c) = k₂ x) :
    (PMF.uniformOfFintype (ZMod q)).bind k₁ = (PMF.uniformOfFintype (ZMod q)).bind k₂ := by
  relabel_uniform ← (Equiv.addRight c) with x
  exact h x
example {q : ℕ} [NeZero q] (e : ZMod q × ZMod q ≃ ZMod q × ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b => PMF.pure (e (a, b))) =
      PMF.uniformOfFintype (ZMod q × ZMod q) := by relabel_uniform e
example {q : ℕ} [NeZero q] (e : ZMod q × ZMod q ≃ ZMod q × ZMod q) :
    PMF.uniformOfFintype (ZMod q × ZMod q) =
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b => PMF.pure (e (a, b))) := by relabel_uniform e
example {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) {γ β : Type*} (k : (ZMod q)ˣ → PMF γ)
    (f g : β → β) (a b : β) (h₁ : a = f b) (h₂ : b = g a) :
    (PMF.uniformOfFintype (ZMod q)ˣ).bind (fun x => k (u * x)) =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind k := by
  have _ : a = f b ∧ b = g a := ⟨h₁, h₂⟩
  relabel_uniform (fun x => u * x)
example {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) {γ β : Type*} (k : (ZMod q)ˣ → PMF γ)
    (f g : β → β) (a b : β) (h₁ : a = f b) (h₂ : b = g a) :
    (PMF.uniformOfFintype (ZMod q)ˣ).bind (fun x => k (x * u)) =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind k := by
  have _ : a = f b ∧ b = g a := ⟨h₁, h₂⟩
  relabel_uniform (fun x => x * u)
example (n m : ℕ) (h : n = m) : n = m := by
  fail_if_success relabel_uniform (Equiv.refl Bool)
  fail_if_success relabel_uniform ← (Equiv.refl Bool)
  fail_if_success drop_uniform with x
  fail_if_success drop_uniform ← with x
  exact h
/-- error: relabel_uniform: no matching uniform draw equality for (Equiv.refl Bool) -/
#guard_msgs in
example (n m : ℕ) : n = m := by relabel_uniform ← (Equiv.refl Bool)

-- `drop_uniform ← with x` peels an unused RHS bind when both sides start with `PMF.bind`,
-- preserving `LHS = RHS` orientation on the peeled subgoal
example {q : ℕ} [NeZero q] {γ : Type*} (k : ZMod q → PMF γ) (g : ZMod q → ZMod q → PMF γ)
    (h : ∀ τ, (PMF.uniformOfFintype (ZMod q)).bind k = (PMF.uniformOfFintype (ZMod q)).bind (g τ)) :
    (PMF.uniformOfFintype (ZMod q)).bind k =
      ((PMF.uniformOfFintype (ZMod q)).bind fun τ =>
        (PMF.uniformOfFintype (ZMod q)).bind (g τ)) := by
  drop_uniform ← with τ
  exact h τ

-- Domain-guided elaboration: `_` placeholders, half-open `Equiv`, and unannotated lambdas
example {α β γ : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype γ] [Nonempty γ] (f : (α × β) × γ → α) :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b =>
      (PMF.uniformOfFintype γ).map fun c => f ((a, b), c)) =
      (PMF.uniformOfFintype ((α × β) × γ)).map f := by
  relabel_uniform (Equiv.prodAssoc _ _ _).symm

example {α : Type*} [Fintype α] [Nonempty α] {n : ℕ} :
    ((PMF.uniformOfFintype α).bind fun a =>
      (PMF.uniformOfFintype (Fin n → α)).map fun f => Fin.cons a f) =
      PMF.uniformOfFintype (Fin (n + 1) → α) := by
  relabel_uniform (Fin.consEquiv _)

example {q : ℕ} [NeZero q] (c : ZMod q) {γ : Type*} (f : ZMod q × ZMod q → γ) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).map fun b => f (a + c, b)) =
      (PMF.uniformOfFintype (ZMod q × ZMod q)).map fun p => f (p.1 + c, p.2) := by
  relabel_uniform (Equiv.refl _)

example {q : ℕ} [NeZero q] (i : Fin 2) (v : ZMod q) {γ : Type*} (k : (Fin 2 → ZMod q) → PMF γ) :
    ((PMF.uniformOfFintype (Fin 2 → ZMod q)).bind fun f => k (f + Pi.single i v)) =
      (PMF.uniformOfFintype (Fin 2 → ZMod q)).bind k := by
  relabel_uniform (fun f => f + Pi.single i v)

example {q : ℕ} [NeZero q] (β : ZMod q) {γ : Type*} (k : ZMod q → ZMod q → PMF γ) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b => k (a + b * β) b) =
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b => k a b) := by
  relabel_uniform (fun p => (p.1 + p.2 * β, p.2))

example (p : Bool) {γ : Type*} (k : Bool → PMF γ) :
    ((PMF.uniformOfFintype Bool).bind fun b => k (if !b then !p else p)) =
      (PMF.uniformOfFintype Bool).bind k := by
  relabel_uniform (fun b => if !b then !p else p)

-- Unannotated numerical lambda defaulting to `Nat → Nat` on the untyped fast path falls through
-- to goal-guided elaboration on `ZMod 5`
example {γ : Type} (k : ZMod 5 → PMF γ) :
    ((PMF.uniformOfFintype (ZMod 5)).bind fun x => k (x + 1)) =
      (PMF.uniformOfFintype (ZMod 5)).bind k := by
  relabel_uniform (fun x => x + 1)

-- Outer metavariable safety under unannotated-lambda elaboration
example {q : ℕ} [NeZero q] (c d : ZMod q) :
    ∃ n : ℕ, PMF.uniformOfFintype (ZMod q) =
        (PMF.uniformOfFintype (ZMod q)).map (fun y => -(c + y)) ∧
      (PMF.uniformOfFintype (ZMod q)).map (fun y => c - y + d) =
        PMF.uniformOfFintype (ZMod q) ∧ n = 7 := by
  refine ⟨?n, ?h1, ?h2, ?h3⟩
  case h1 => relabel_uniform (fun y => -(c + y))
  case h2 => relabel_uniform (fun y => c - y + d)
  case h3 => exact rfl

-- `fail_if_success` recovery on invalid anonymous-constructor `Equiv` terms, and
-- valid anonymous-constructor `Equiv` elaboration via `elabWithExpected?`
example {q : ℕ} [NeZero q] (c : ZMod q) {γ : Type*} (k : ZMod q → PMF γ) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun x => k (x + c)) =
      (PMF.uniformOfFintype (ZMod q)).bind k := by
  fail_if_success relabel_uniform ⟨fun x => x⟩
  relabel_uniform ⟨(· + c), (· - c), fun x => add_sub_cancel_right x c,
    fun x => sub_add_cancel x c⟩

end CslibFrontierTests.UniformRelabelTactic
