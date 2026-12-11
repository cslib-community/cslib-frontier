/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Typing

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Generation
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion

/-!
# Uniqueness of types in functional pure type systems

Functionality makes the target of a sort axiom and the result of a product rule unique once
their inputs are fixed. For such specifications, any two types of the same annotated term in
the same context are beta convertible. The argument uses generation, confluence-based product
injectivity, and induction on the term, rather than a normalization assumption.

## Main results

* `Typing.unique`: uniqueness of types modulo beta conversion for functional specifications.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

variable {S : Type u}

variable {P : Specification S} {Γ : List (Term S)} {t A B : Term S}

/-- In a functional pure type system, all types of a fixed term are beta convertible. -/
theorem Typing.unique (hP : P.Functional) (hA : Typing P Γ t A) (hB : Typing P Γ t B) :
    Conv A B := by
  induction t generalizing Γ A B with
  | sort s =>
      cases hA.generation with
      | sort ha hc =>
          cases hB.generation with
          | sort ha' hc' =>
              have heq := hP.axiom_unique ha ha'
              cases heq
              exact .trans _ _ _ hc (.symm _ _ hc')
  | bvar n =>
      cases hA.generation with
      | bvar hl hc =>
          cases hB.generation with
          | bvar hl' hc' =>
              have heq := hl.functional hl'
              cases heq
              exact .trans _ _ _ hc (.symm _ _ hc')
  | app f a ihf _ =>
      cases hA.generation with
      | app hf _ hc =>
          cases hB.generation with
          | app hf' _ hc' =>
              have hcodomain := (conv_pi_iff.mp (ihf hf hf')).2
              have hresult := hcodomain.subst (fun | 0 => a | n + 1 => .bvar n)
              exact .trans _ _ _ hc (.trans _ _ _ hresult (.symm _ _ hc'))
  | lam D t _ iht =>
      cases hA.generation with
      | lam _ _ _ ht hc =>
          cases hB.generation with
          | lam _ _ _ ht' hc' =>
              have hproduct := Conv.pi (.refl D) (iht ht ht')
              exact .trans _ _ _ hc (.trans _ _ _ hproduct (.symm _ _ hc'))
  | pi D T ihD ihT =>
      cases hA.generation with
      | pi hD hT hr hc =>
          cases hB.generation with
          | pi hD' hT' hr' hc' =>
              have hdomain := conv_sort_iff.mp (ihD hD hD')
              have hcodomain := conv_sort_iff.mp (ihT hT hT')
              cases hdomain
              cases hcodomain
              have hresult := hP.rule_unique hr hr'
              cases hresult
              exact .trans _ _ _ hc (.symm _ _ hc')

end Cslib.LambdaCalculus.PureTypeSystem
