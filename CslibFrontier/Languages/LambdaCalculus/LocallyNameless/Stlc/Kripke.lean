/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
public import Mathlib.Order.Basic

/-!
# Kripke soundness of simply typed lambda calculus

Simple types are interpreted as persistent propositions over a preorder of worlds. An arrow
holds at a world when its conclusion follows from its premise at every future world. A typing
derivation is valid in every such model.

The two-world countermodel for Peirce's law gives a concrete consequence beyond Boolean
soundness: there is no closed term of type `((p → q) → p) → p` when `p` and `q` are distinct
base types. An everywhere false interpretation also proves that no base type has a closed
inhabitant. The semantics covers the implicational fragment represented by `Stlc.Ty`, presented
here as standard simply typed lambda calculus metatheory.

## Main definitions

* `Ty.kripke`: Kripke interpretation of an implicational simple type over a preorder of worlds.

## Main results

* `Ty.kripke_mono`: a persistent atomic valuation makes every simple type persistent.
* `Typing.kripke_sound`: typing is sound in every persistent Kripke valuation.
* `not_typing_base`: no closed term inhabits a base type.
* `not_typing_peirce`: distinct base types give an uninhabited instance of Peirce's law.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

universe u v w

variable {Base : Type v} {World : Type w} [Preorder World]

namespace Ty

/-- Kripke interpretation of an implicational type over a preorder of worlds. -/
@[expose] def kripke (valuation : Base → World → Prop) : Ty Base → World → Prop
  | .base a, world => valuation a world
  | .arrow a b, world => ∀ future, world ≤ future → kripke valuation a future →
      kripke valuation b future

/-- A persistent valuation makes every simple type persistent. -/
theorem kripke_mono (valuation : Base → World → Prop)
    (persistent : ∀ a, Monotone (valuation a)) (τ : Ty Base) :
    Monotone (kripke valuation τ) := by
  cases τ with
  | base a => exact persistent a
  | arrow a b =>
    intro world future h hτ later hlater
    exact hτ later (h.trans hlater)

end Ty

open Untyped Context Ty

variable {Var : Type u} [HasFresh Var]
  {Γ : Context Var (Ty Base)} {t : Term Var} {τ : Ty Base}

/-- Every typing derivation validates its conclusion wherever its assumptions hold. -/
theorem Typing.kripke_sound (h : Γ ⊢ t ∶ τ) (valuation : Base → World → Prop)
    (persistent : ∀ a, Monotone (valuation a)) (world : World)
    (assumptions : ∀ {x σ}, ⟨x, σ⟩ ∈ Γ → σ.kripke valuation world) :
    τ.kripke valuation world := by
  induction h generalizing world with
  | var _ hm => exact assumptions hm
  | @abs σ Γ t τ L _ ih =>
    intro future hfuture hσ
    obtain ⟨x, hx⟩ := fresh_exists L
    apply ih x hx future
    intro y ρ hm
    rcases List.mem_cons.mp hm with heq | hm
    · cases heq
      exact hσ
    · exact Ty.kripke_mono valuation persistent ρ hfuture (assumptions hm)
  | app _ _ ih₁ ih₂ => exact ih₁ world assumptions world le_rfl (ih₂ world assumptions)

/-- A base type has no closed inhabitant in the pure simply typed calculus. -/
theorem not_typing_base (a : Base) (t : Term Var) : ¬ Typing [] t (.base a) := by
  intro h
  exact h.kripke_sound (World := ℕ) (fun _ _ => False) (fun _ _ _ _ hf => hf) 0
    (by simp)

/-- Peirce's law at two distinct base types has no closed lambda-term inhabitant. -/
theorem not_typing_peirce {p q : Base} (different : p ≠ q) (t : Term Var) :
    ¬ Typing [] t (((.base p ⤳ .base q) ⤳ .base p) ⤳ .base p) := by
  intro h
  let valuation : Base → Bool → Prop := fun a world => a = p ∧ world = true
  have persistent : ∀ a, Monotone (valuation a) := fun a world future hle ⟨ha, hw⟩ =>
    ⟨ha, by subst hw; revert hle; cases future <;> decide⟩
  have valid := h.kripke_sound valuation persistent false (by simp)
  have premise : ((.base p ⤳ .base q) ⤳ .base p).kripke valuation false := by
    intro future _ hf
    cases future with
    | false =>
      have bad := hf true (by decide) ⟨rfl, rfl⟩
      exact False.elim (different bad.1.symm)
    | true => exact ⟨rfl, rfl⟩
  exact Bool.false_ne_true (valid false le_rfl premise).2

end Cslib.LambdaCalculus.LocallyNameless.Stlc
