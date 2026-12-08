/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Typing

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Generation
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Substitution
import Cslib.Foundations.Relation.Preserves

/-!
# Subject reduction for pure type systems

Full beta reduction preserves typing for every specification. Reduction is allowed inside type
annotations and beneath dependent binders. The proof uses typed substitution, correctness of
types, conversion of context declarations, and product injectivity; neither functionality nor
normalization is assumed.

## Main results

* `Typing.subject_reduction`: every single beta step preserves the assigned type.
* `Typing.subject_reduction_star`: every finite beta-reduction sequence preserves the type.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

variable {S : Type u} {P : Specification S}
variable {Γ : List (Term S)} {t t' A : Term S}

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
          have hc : Conv (B.instantiate a') (B.instantiate a) := by
            apply Conv.subst_congr B
            intro n
            cases n with
            | zero => exact .symm _ _ (.rel _ _ hstep)
            | succ _ => exact .refl _
          exact .conv (.app hf (iha hstep)) hresult hc
      | beta E b a =>
          cases hf.generation with
          | lam hE _ _ hb hc =>
              have hd := conv_pi_iff.mp hc
              have hab := Typing.conv ha hE hd.1
              have hbody := hb.instantiate hab
              have hcodomain := Conv.subst (Relation.EqvGen.symm _ _ hd.2)
                (fun | 0 => a | n + 1 => .bvar n)
              exact .conv hbody hresult hcodomain
  | conv _ hB hc ih _ => exact .conv (ih hstep) hB hc

/-- Finite beta-reduction sequences preserve the original assigned type. -/
theorem Typing.subject_reduction_star (h : Typing P Γ t A) (hred : Red t t') :
    Typing P Γ t' A :=
  (Relation.preserves_reflTransGen_iff.mpr
    (show Relation.Preserves Beta (fun u => Typing P Γ u A) from
      fun _ _ hstep ht => ht.subject_reduction hstep)) hred h

end Cslib.LambdaCalculus.PureTypeSystem
