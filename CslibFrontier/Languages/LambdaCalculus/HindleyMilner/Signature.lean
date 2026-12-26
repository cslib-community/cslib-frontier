/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Scheme

/-!
# Shared type signatures

A stored signature has a distinguished result and one ordered pair per arrow.
Leaves are unknowns. A caller may interpret them arbitrarily but must supply
one type per vertex, preserving sharing throughout that call. Only the typing
relation is used to describe the interface between successive solvers.

## Main results

* `Signature.admits_iff` characterizes all choices at the root using one generic
  valuation. Neither the representation nor instantiation requires listing a
  type as a tree.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

/-- A table of ordered arrow descriptors. An absent descriptor denotes a variable. -/
abbrev Arrows (n : ℕ) := Fin n → Option (Fin n × Fin n)

/-- A solver result with a designated output. The same descriptor can be used
in both argument positions of any number of later arrows. -/
structure Signature where
  /-- Physical row count. -/
  size : ℕ
  /-- Index of the principal type. -/
  root : Fin size
  /-- Indices of the domain and codomain, or a leaf. -/
  edges : Arrows size

variable {Base : Type u} {X : Type v} {n : ℕ}

/-- The local equations of a table. -/
@[expose] def Arrows.Holds (edges : Arrows n) (τ : Fin n → Mono Base X) : Prop :=
  ∀ i j k, edges i = some (j, k) → τ i = .arrow (τ j) (τ k)

/-- A generic valuation interprets every leaf by its own variable. -/
@[expose] def Arrows.Generic (edges : Arrows n) (τ : Fin n → Mono Base (Fin n)) : Prop :=
  edges.Holds τ ∧ ∀ i, edges i = none → τ i = unknown i

theorem Arrows.Holds.subst {edges : Arrows n} {τ : Fin n → Mono Base X}
    (h : edges.Holds τ) {Y : Type*} (σ : X → Mono Base Y) :
    edges.Holds (fun i => (τ i).subst σ) :=
  fun i j k eq => congrArg (Ty.subst σ) (h i j k eq)

theorem Arrows.Generic.factor {edges : Arrows n} {τ : Fin n → Mono Base (Fin n)}
    {σ : Fin n → Mono Base X} (h : edges.Generic τ) (valid : edges.Holds σ) (i : Fin n) :
    (τ i).subst σ = σ i := by
  induction size : (τ i).arrowDepth using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    cases eq : edges i with
    | none =>
      rw [h.2 i eq]
      rfl
    | some pair =>
      obtain ⟨j, k⟩ := pair
      rw [h.1 i j k eq, Ty.arrowDepth] at size
      rw [h.1 i j k eq, valid i j k eq]
      exact congrArg₂ Ty.arrow (ih _ (by omega) j rfl) (ih _ (by omega) k rfl)

namespace Signature

/-- Existence of an assignment with the specified type at the root. -/
@[expose] def Admits (s : Signature) (a : Mono Base X) : Prop :=
  ∃ τ, s.edges.Holds τ ∧ τ s.root = a

theorem admits_iff {s : Signature} {τ : Fin s.size → Mono Base (Fin s.size)}
    (h : s.edges.Generic τ) {a : Mono Base X} :
    s.Admits a ↔ ∃ σ : Fin s.size → Mono Base X, (τ s.root).subst σ = a := by
  constructor
  · rintro ⟨σ, valid, rfl⟩
    exact ⟨σ, h.factor valid _⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨_, h.1.subst σ, rfl⟩

end Signature

end Cslib.LambdaCalculus.HindleyMilner
