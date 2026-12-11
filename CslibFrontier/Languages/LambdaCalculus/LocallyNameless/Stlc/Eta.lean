/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Safety
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBetaEta
import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Strengthening

/-!
# Subject reduction for extensional simply typed lambda calculus

Full eta reduction preserves simple types. In the root eta case, strengthening removes the
fresh argument from the typing context. Combined with upstream beta preservation, this proves
subject reduction for the full beta-eta calculus, including reduction below abstractions.

## Main results

* `FullEta.preservation`: eta contraction preserves the type in every context.
* `FullBetaEta.preservation`: full beta-eta contraction preserves typing.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped Untyped.Term Context

universe u v

variable {Var : Type u} {Base : Type v} [HasFresh Var]

/-- Eta contraction preserves the type of a term, including below binders. -/
theorem FullEta.preservation : PreservesTyping (Var := Var) Untyped.Term.FullEta Base := by
  classical
  intro Γ τ t t' step h
  induction step generalizing Γ τ with
  | base he =>
    cases he with
    | @eta m lc =>
      cases h with
      | @abs σ Γ _ τ L hs =>
        rename_i m
        obtain ⟨x, hx⟩ := fresh_exists (L ∪ m.fv)
        have ht : Typing (⟨x, σ⟩ :: Γ) (m.app (fvar x)) τ := by
          simpa only [open', openRec_app, openRec_bvar, ite_true, open_lc _ _ m lc]
            using hs x (show x ∉ L by grind)
        cases ht with
        | app hm hv =>
          cases hv with
          | var ok mem =>
            have same := List.NodupKeys.eq_of_mk_mem (a := x) (b := σ) ok (by simp) mem
            cases same
            exact hm.strengthen (by grind)
  | appL _ _ ih =>
    cases h with
    | app hf ha => exact .app hf (ih ha)
  | appR _ _ ih =>
    cases h with
    | app hf ha => exact .app (ih hf) ha
  | abs L _ ih =>
    cases h with
    | abs K hs =>
      apply Typing.abs (L ∪ K)
      intro x hx
      exact ih x (by grind) (hs x (by grind))

/-- Every step of the full beta-eta calculus preserves simple typing. -/
theorem FullBetaEta.preservation : PreservesTyping (Var := Var) Untyped.Term.FullBetaEta Base := by
  classical
  intro Γ τ t t' step h
  rcases step with step | step
  · exact FullBeta.preservation step h
  · exact FullEta.preservation step h

end Cslib.LambdaCalculus.LocallyNameless.Stlc
