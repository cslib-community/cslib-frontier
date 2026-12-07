/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Typing

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Substitution

/-!
# Generation and correctness of types

Generation removes trailing weakening and conversion rules and exposes the premises appropriate
to a term's outer constructor. These inversion facts apply to every specification, without a
functionality or normalization assumption.

## Main results

* `Typing.generation`: a syntax-directed description of any derivation.
* `Typing.abstraction`: the bundled abstraction rule takes a typed product as a premise.
* `Typing.type_correct`: a derived type is either a sort or is itself well sorted.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

variable {S : Type u}

/-- The constructor-specific premises and final type conversion of a typing derivation. -/
inductive Generation (P : Specification S) (Γ : List (Term S)) : Term S → Term S → Prop
  /-- A sort is assigned the target of a sort axiom, up to conversion. -/
  | sort {s t : S} {C : Term S} :
      P.axioms s t → Conv C (.sort t) → Generation P Γ (.sort s) C
  /-- A variable has its context declaration type, up to conversion. -/
  | bvar {n : Nat} {A C : Term S} :
      Lookup Γ n A → Conv C A → Generation P Γ (.bvar n) C
  /-- Application supplies a function at a product type and an argument at its domain. -/
  | app {f a A B C : Term S} :
      Typing P Γ f (.pi A B) → Typing P Γ a A → Conv C (B.instantiate a) →
      Generation P Γ (.app f a) C
  /-- An abstraction has a product type with its written annotation as domain. -/
  | lam {A B t C : Term S} {s₁ s₂ s₃ : S} :
      Typing P Γ A (.sort s₁) → Typing P (A :: Γ) B (.sort s₂) →
      P.rule s₁ s₂ s₃ → Typing P (A :: Γ) t B → Conv C (.pi A B) →
      Generation P Γ (.lam A t) C
  /-- A product arises from domain and codomain sorts allowed by the specification. -/
  | pi {A B C : Term S} {s₁ s₂ s₃ : S} :
      Typing P Γ A (.sort s₁) → Typing P (A :: Γ) B (.sort s₂) →
      P.rule s₁ s₂ s₃ → Conv C (.sort s₃) → Generation P Γ (.pi A B) C

variable {P : Specification S} {Γ : List (Term S)} {t A C : Term S}

private theorem Generation.weaken (h : Generation P Γ t C) {D : Term S} {s : S}
    (hD : Typing P Γ D (.sort s)) :
    Generation P (D :: Γ) (t.rename Nat.succ) (C.rename Nat.succ) := by
  cases h with
  | sort ha hc => exact .sort ha (hc.rename Nat.succ)
  | bvar hl hc => exact .bvar (.there hl) (hc.rename Nat.succ)
  | app hf ha hc =>
      have hc' := hc.rename Nat.succ
      rw [Term.rename_instantiate] at hc'
      exact .app (hf.weaken hD) (ha.weaken hD) hc'
  | lam hA hB hr ht hc =>
      exact .lam (hA.weaken hD) (hB.weakenUnder hD) hr
        (ht.weakenUnder hD) (hc.rename Nat.succ)
  | pi hA hB hr hc =>
      exact .pi (hA.weaken hD) (hB.weakenUnder hD) hr (hc.rename Nat.succ)

private theorem Generation.convert (h : Generation P Γ t C) {C' : Term S}
    (hc : Conv C C') : Generation P Γ t C' := by
  cases h with
  | sort ha ht => exact .sort ha (.trans _ _ _ (.symm _ _ hc) ht)
  | bvar hl ht => exact .bvar hl (.trans _ _ _ (.symm _ _ hc) ht)
  | app hf ha ht => exact .app hf ha (.trans _ _ _ (.symm _ _ hc) ht)
  | lam hA hB hr ht hC => exact .lam hA hB hr ht (.trans _ _ _ (.symm _ _ hc) hC)
  | pi hA hB hr ht => exact .pi hA hB hr (.trans _ _ _ (.symm _ _ hc) ht)

/-- Every derivation exposes its constructor-specific premises, modulo a final type conversion. -/
theorem Typing.generation (h : Typing P Γ t C) : Generation P Γ t C := by
  induction h with
  | sort ha => exact .sort ha (.refl _)
  | var _ _ => exact .bvar .here (.refl _)
  | weaken _ hD ih _ => exact ih.weaken hD
  | pi hA hB hr _ _ => exact .pi hA hB hr (.refl _)
  | lam hA hB hr ht _ _ _ => exact .lam hA hB hr ht (.refl _)
  | app hf ha _ _ => exact .app hf ha (.refl _)
  | conv _ _ hc ih _ => exact ih.convert hc

/-- The customary abstraction rule, with the product-formation premises bundled as a derivation. -/
theorem Typing.abstraction {B : Term S} {s : S}
    (hAB : Typing P Γ (.pi A B) (.sort s)) (ht : Typing P (A :: Γ) t B) :
    Typing P Γ (.lam A t) (.pi A B) := by
  cases hAB.generation with
  | pi hA hB hr _ => exact .lam hA hB hr ht

/-- A derived type is a sort constant or is itself assigned a sort. -/
theorem Typing.type_correct (h : Typing P Γ t A) :
    (∃ s, A = .sort s) ∨ ∃ s, Typing P Γ A (.sort s) := by
  induction h with
  | sort _ => exact .inl ⟨_, rfl⟩
  | var h _ => exact .inr ⟨_, h.weaken h⟩
  | weaken _ hD ih _ =>
      rcases ih with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact .inl ⟨s, congrArg (Term.rename Nat.succ) hs⟩
      · exact .inr ⟨s, hs.weaken hD⟩
  | pi _ _ _ _ _ => exact .inl ⟨_, rfl⟩
  | lam hA hB hr _ _ _ _ => exact .inr ⟨_, .pi hA hB hr⟩
  | app _ ha ihf _ =>
      rcases ihf with ⟨s, hs⟩ | ⟨s, hs⟩
      · cases hs
      · cases hs.generation with
        | pi _ hB _ _ => exact .inr ⟨_, hB.instantiate ha⟩
  | conv _ hB _ _ _ => exact .inr ⟨_, hB⟩

end Cslib.LambdaCalculus.PureTypeSystem
