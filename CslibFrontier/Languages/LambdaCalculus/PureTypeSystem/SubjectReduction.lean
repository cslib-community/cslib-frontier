/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Typing
public import Cslib.Foundations.Relation.Defs

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Generation
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Substitution

/-!
# Subject reduction and canonical forms for pure type systems

Full beta reduction preserves typing for every specification. Reduction is allowed inside type
annotations and beneath dependent binders. The proof uses typed substitution, correctness of
types, conversion of context declarations, and product injectivity; neither functionality nor
normalization is assumed.

In addition, every closed beta-normal inhabitant of a dependent product is an annotated
abstraction. Closedness is essential: a variable of product type is a normal form in a nonempty
context. This classifies an existing normal form without assuming or asserting normalization.

## Main results

* `Typing.subject_reduction`: every single beta step preserves the assigned type.
* `Typing.subject_reduction_star`: every finite beta-reduction sequence preserves the type.
* `Typing.canonical_lambda`: closed normal inhabitants of dependent products are abstractions.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

variable {S : Type u} {P : Specification S}
variable {Γ : List (Term S)} {t t' A B : Term S}

/-- Full beta reduction preserves typing in every pure type system. -/
theorem Typing.subject_reduction (h : Typing P Γ t A) (hstep : Beta t t') :
    Typing P Γ t' A := by
  induction h generalizing t' with
  | sort _ => cases hstep
  | var _ _ => cases hstep
  | weaken _ hD ih _ =>
      obtain ⟨u, hu, rfl⟩ := hstep.rename_inv
      exact (ih hu).weaken hD
  | pi hA hB hr ihA ihB =>
      cases hstep with
      | piDomain hstep =>
          have hA' := ihA hstep
          exact .pi hA' (hB.convertContext hA' (.rel _ _ hstep)) hr
      | piBody hstep => exact .pi hA (ihB hstep) hr
  | lam hA hB hr ht ihA _ iht =>
      cases hstep with
      | lamDomain hstep =>
          have hA' := ihA hstep
          have hB' := hB.convertContext hA' (.rel _ _ hstep)
          have ht' := ht.convertContext hA' (.rel _ _ hstep)
          exact .conv (.lam hA' hB' hr ht') (.pi hA hB hr)
            (Conv.pi (.symm _ _ (.rel _ _ hstep)) (.refl _))
      | lamBody hstep => exact .lam hA hB hr (iht hstep)
  | @app Γ f a D B hf ha ihf iha =>
      have hresult : ∃ s, Typing P Γ (B.instantiate a) (.sort s) := by
        rcases hf.type_correct with ⟨s, hs⟩ | ⟨s, hs⟩
        · cases hs
        · cases hs.generation with
          | pi _ hB _ _ => exact ⟨_, hB.instantiate ha⟩
      obtain ⟨s, hresult⟩ := hresult
      cases hstep with
      | appLeft hstep => exact .app (ihf hstep) ha
      | @appRight _ _ a' hstep =>
          exact .conv (.app hf (iha hstep)) hresult
            (Conv.instantiate (.refl B) (.symm _ _ (.rel _ _ hstep)))
      | beta E b a =>
          cases hf.generation with
          | lam hE _ _ hb hc =>
              have hd := conv_pi_iff.mp hc
              exact .conv (hb.instantiate (.conv ha hE hd.1)) hresult
                (Conv.instantiate (.symm _ _ hd.2) (.refl a))
  | conv _ hB hc ih _ => exact .conv (ih hstep) hB hc

/-- Finite beta-reduction sequences preserve the original assigned type. -/
theorem Typing.subject_reduction_star (h : Typing P Γ t A) (hred : Red t t') :
    Typing P Γ t' A := by
  induction hred with
  | refl => exact h
  | tail _ hstep ih => exact ih.subject_reduction hstep

/-- A closed beta-normal term at a dependent-product type must be an annotated abstraction. -/
theorem Typing.canonical_lambda (h : Typing P [] t (.pi A B))
    (hn : Relation.Normal Beta t) : ∃ D b, t = .lam D b := by
  induction t generalizing A B with
  | sort s =>
      cases h.generation with
      | sort _ hc => exact False.elim (not_conv_sort_pi _ A B (.symm _ _ hc))
  | bvar n =>
      cases h.generation with
      | bvar hl _ => cases hl
  | app f a ihf _ =>
      cases h.generation with
      | app hf _ _ =>
          have hnf : Relation.Normal Beta f := fun ⟨f', hstep⟩ => hn ⟨.app f' a, .appLeft hstep⟩
          obtain ⟨D, b, rfl⟩ := ihf hf hnf
          exact False.elim (hn ⟨_, .beta D b a⟩)
  | lam D b _ _ => exact ⟨D, b, rfl⟩
  | pi D E _ _ =>
      cases h.generation with
      | pi _ _ _ hc => exact False.elim (not_conv_sort_pi _ A B (.symm _ _ hc))

end Cslib.LambdaCalculus.PureTypeSystem
