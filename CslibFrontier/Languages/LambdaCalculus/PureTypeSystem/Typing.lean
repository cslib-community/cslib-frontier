/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Reduction

/-!
# Typing judgments for pure type systems

A specification consists of arbitrary sort axioms and dependent-product formation rules. The
judgment uses explicit context extension and weakening, so every derivable judgment has a
well-formed context. Context entries are stored before the variables they introduce; `Lookup`
therefore shifts a declaration once for each intervening binder.

The abstraction rule displays the domain and codomain sorting premises and the product rule.
Application does not repeat the sortedness premise for the function's product type; correctness
of types recovers it. Beta conversion acts on terms and types, including annotations.

## Main results

* `Typing.wellFormed`: every derivation certifies its context.
* `Typing.of_lookup`: lookup in a well-formed context gives a variable derivation.

The definitions specialize [Barendregt1991], Definitions 3.1–3.2, to sort constants, using
de Bruijn indices in place of named variables.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

/-- The sort axioms and dependent-product rules of a pure type system. -/
structure Specification (S : Type u) where
  /-- A sort inhabits another sort. -/
  axioms : S → S → Prop
  /-- The sorts of a domain, codomain and resulting dependent product. -/
  rule : S → S → S → Prop

variable {S : Type u}

/-- A pure type system with functional sort axioms and product formation rules. -/
structure Specification.Functional (P : Specification S) : Prop where
  /-- Each sort has at most one axiom target. -/
  axiom_unique : ∀ {s t t'}, P.axioms s t → P.axioms s t' → t = t'
  /-- Each pair of domain and codomain sorts has at most one product sort. -/
  rule_unique : ∀ {s₁ s₂ s₃ s₃'}, P.rule s₁ s₂ s₃ → P.rule s₁ s₂ s₃' → s₃ = s₃'

/-- Lookup of a variable's type in a de Bruijn context, with the required shifts. -/
inductive Lookup : List (Term S) → Nat → Term S → Prop
  /-- The newest declaration is shifted into the extended context. -/
  | here {Γ : List (Term S)} {A : Term S} : Lookup (A :: Γ) 0 (A.rename Nat.succ)
  /-- Passing a declaration shifts the previously found type. -/
  | there {Γ : List (Term S)} {A B : Term S} {n : Nat} :
      Lookup Γ n B → Lookup (A :: Γ) (n + 1) (B.rename Nat.succ)

/-- Derivability in the pure type system specified by `P`. -/
inductive Typing (P : Specification S) : List (Term S) → Term S → Term S → Prop
  /-- Sort axioms begin in the empty context. -/
  | sort {s t : S} : P.axioms s t → Typing P [] (.sort s) (.sort t)
  /-- Introduce the newest variable, whose declaration must be a type. -/
  | var {Γ : List (Term S)} {A : Term S} {s : S} :
      Typing P Γ A (.sort s) → Typing P (A :: Γ) (.bvar 0) (A.rename Nat.succ)
  /-- Extend a context by a well-sorted declaration. -/
  | weaken {Γ : List (Term S)} {t A B : Term S} {s : S} :
      Typing P Γ t A → Typing P Γ B (.sort s) →
      Typing P (B :: Γ) (t.rename Nat.succ) (A.rename Nat.succ)
  /-- Form a dependent product using a rule of the specification. -/
  | pi {Γ : List (Term S)} {A B : Term S} {s₁ s₂ s₃ : S} :
      Typing P Γ A (.sort s₁) → Typing P (A :: Γ) B (.sort s₂) →
      P.rule s₁ s₂ s₃ → Typing P Γ (.pi A B) (.sort s₃)
  /-- Form an abstraction at a well-sorted dependent-product type. -/
  | lam {Γ : List (Term S)} {A B t : Term S} {s₁ s₂ s₃ : S} :
      Typing P Γ A (.sort s₁) → Typing P (A :: Γ) B (.sort s₂) →
      P.rule s₁ s₂ s₃ → Typing P (A :: Γ) t B →
      Typing P Γ (.lam A t) (.pi A B)
  /-- Apply a function, substituting its argument in the dependent result type. -/
  | app {Γ : List (Term S)} {f a A B : Term S} :
      Typing P Γ f (.pi A B) → Typing P Γ a A →
      Typing P Γ (.app f a) (B.instantiate a)
  /-- Change a type along beta conversion; the target type must itself be sorted. -/
  | conv {Γ : List (Term S)} {t A B : Term S} {s : S} :
      Typing P Γ t A → Typing P Γ B (.sort s) → Conv A B → Typing P Γ t B

/-- A context formed by successively adjoining derivably sorted types. -/
inductive WellFormed (P : Specification S) : List (Term S) → Prop
  /-- The empty context is well formed. -/
  | nil : WellFormed P []
  /-- Extend a well-formed context by a sorted declaration. -/
  | cons {Γ : List (Term S)} {A : Term S} {s : S} :
      WellFormed P Γ → Typing P Γ A (.sort s) → WellFormed P (A :: Γ)

variable {P : Specification S} {Γ Δ : List (Term S)} {t A B : Term S}

/-- Every derivable judgment has a well-formed context. -/
theorem Typing.wellFormed (h : Typing P Γ t A) : WellFormed P Γ := by
  induction h with
  | sort _ => exact .nil
  | var h ih => exact .cons ih h
  | weaken _ h _ ih => exact .cons ih h
  | pi _ _ _ ih _ => exact ih
  | lam _ _ _ _ ih _ _ => exact ih
  | app _ _ ih _ => exact ih
  | conv _ _ _ ih _ => exact ih

/-- Sort axioms are admissible in every well-formed context. -/
theorem WellFormed.sort (hΓ : WellFormed P Γ) {s t : S} (h : P.axioms s t) :
    Typing P Γ (.sort s) (.sort t) := by
  induction hΓ with
  | nil => exact .sort h
  | cons _ hA ih => exact .weaken ih hA

/-- Variable lookup is sound in every well-formed context. -/
theorem Typing.of_lookup (hΓ : WellFormed P Γ) {n : Nat} (h : Lookup Γ n A) :
    Typing P Γ (.bvar n) A := by
  revert hΓ
  induction h with
  | here =>
      intro hΓ
      cases hΓ with
      | cons _ hA => exact .var hA
  | there h ih =>
      intro hΓ
      cases hΓ with
      | cons hΓ hA => exact .weaken (ih hΓ) hA

/-- Lookup assigns a unique declaration type to each context position. -/
theorem Lookup.functional {n : Nat} (hA : Lookup Γ n A) (hB : Lookup Γ n B) : A = B := by
  induction hA generalizing B with
  | here => cases hB; rfl
  | there _ ih =>
      cases hB with
      | there hB => exact congrArg (Term.rename Nat.succ) (ih hB)

end Cslib.LambdaCalculus.PureTypeSystem
